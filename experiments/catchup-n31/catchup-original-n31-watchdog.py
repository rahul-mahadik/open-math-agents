"""One explicitly launched N=31 search; monitor resources and kill only its C child.

Default/check mode never launches a process or allocates the search table.
Full-memory-pressure stop: cgroup PSI full.avg10 >= 5% for three successive
5-second observations (at least 15 seconds, including the first interval).
If PSI files are unavailable, use three successive observations of either
host MemAvailable < 2 GiB or new cgroup high/max memory events as a conservative
pressure proxy; record this reduced observability explicitly.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import time

GIB = 1024 ** 3
TABLE_BYTES = 8 * GIB
CG = Path('/sys/fs/cgroup')
BASE = Path('/workspace/scratch/catchup-original-n31-v1')
SOURCE = BASE.with_suffix('.c')
SOURCE_SHA256 = 'c8cbdf31306a5aa994a3e6f79053f06b187051bbc439aa9dce64a3c3a1e8dce8'
BINARY_SHA256 = '0d76048166b701366d6c6c75b12f559e4fe84b44c9f04a14b45bbbcb4fd301bf'
STOP_REQUESTED = None


def pairs(path):
    return {a: int(b) for a, b in (line.split() for line in path.read_text().splitlines())}


def pressure():
    path = CG / 'memory.pressure'
    if not path.exists():
        path = Path('/proc/pressure/memory')
    if not path.exists():
        return {'available': False, 'fallback': 'low_MemAvailable_or_new_high_max_events'}
    out = {}
    for line in path.read_text().splitlines():
        kind, *values = line.split()
        out[kind] = {k: float(v) for k, v in (item.split('=') for item in values)}
    out['available'] = True
    return out


def snapshot():
    stats = pairs(CG / 'memory.stat')
    meminfo = {}
    for line in Path('/proc/meminfo').read_text().splitlines():
        key, value = line.split(':', 1)
        meminfo[key] = int(value.split()[0]) * 1024
    max_text = (CG / 'memory.max').read_text().strip()
    if not max_text.isdigit():
        raise RuntimeError('A finite cgroup memory limit is required for this gate')
    return {
        'utc': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),
        'cgroup_max': int(max_text),
        'cgroup_current': int((CG / 'memory.current').read_text()),
        'anon': stats['anon'], 'kernel': stats['kernel'], 'file': stats['file'],
        'mem_available': meminfo['MemAvailable'],
        'events': pairs(CG / 'memory.events'), 'psi': pressure(),
    }


def gate(s):
    cgroup_headroom = s['cgroup_max'] - s['anon'] - s['kernel'] - TABLE_BYTES
    host_headroom = s['mem_available'] - TABLE_BYTES
    return {'passed': cgroup_headroom >= 3 * GIB and host_headroom >= 3 * GIB,
            'table_bytes': TABLE_BYTES, 'required_extra_bytes': 3 * GIB,
            'cgroup_extra_bytes': cgroup_headroom, 'host_extra_bytes': host_headroom}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def request_stop(signum, _frame):
    global STOP_REQUESTED
    STOP_REQUESTED = f'watchdog_received_signal_{signum}'


def stop_child(child):
    if child.poll() is None:
        child.terminate()
        try:
            child.wait(timeout=5)
        except subprocess.TimeoutExpired:
            child.kill()
            child.wait(timeout=5)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--launch', action='store_true')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.launch and args.check:
        parser.error('Choose check or launch')
    initial = snapshot()
    initial['stage'] = 'initial_gate'
    initial['gate'] = gate(initial)
    initial['source_sha256'] = digest(SOURCE)
    initial['binary_sha256'] = digest(BASE)
    initial['hashes_match'] = (initial['source_sha256'] == SOURCE_SHA256 and
                               initial['binary_sha256'] == BINARY_SHA256)
    print(json.dumps(initial), flush=True)
    if not args.launch:
        return 0 if initial['gate']['passed'] and initial['hashes_match'] else 2
    if not initial['gate']['passed'] or not initial['hashes_match']:
        return 2

    lock_path = Path(str(BASE) + '.launch.lock')
    lock_fd = os.open(lock_path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    os.write(lock_fd, str(os.getpid()).encode())
    os.close(lock_fd)
    # Retain the lock after completion to prevent an accidental second N=31 run.
    for sig in (signal.SIGINT, signal.SIGTERM):
        signal.signal(sig, request_stop)

    child = None
    start = time.monotonic()
    consecutive_full_pressure = 0
    previous_events = initial['events']
    abort_reason = None
    result = None
    with Path(str(BASE) + '.resources.jsonl').open('x') as resources, \
            Path(str(BASE) + '.jsonl').open('x') as output, \
            Path(str(BASE) + '.stderr.txt').open('x') as errors:
        def record(item):
            resources.write(json.dumps(item) + '\n')
            resources.flush()
            print(json.dumps(item), flush=True)
        record(initial)
        try:
            child = subprocess.Popen([str(BASE), '31', '0', '0'],
                                     stdout=output, stderr=errors, start_new_session=True)
            record({'stage': 'child_started', 'pid': child.pid,
                    'source_writer_pid_untouched': 71023})
            while True:
                time.sleep(5)
                s = snapshot()
                elapsed = time.monotonic() - start
                s.update(stage='watch', elapsed_seconds=round(elapsed, 3), child_pid=child.pid)
                full_pressure = s['psi'].get('full', {}).get('avg10', 0.0)
                pressure_sample = full_pressure >= 5
                if not s['psi']['available']:
                    pressure_sample = s['mem_available'] < 2 * GIB or any(
                        s['events'].get(k, 0) > previous_events.get(k, 0) for k in ('high', 'max'))
                consecutive_full_pressure = consecutive_full_pressure + 1 if pressure_sample else 0
                previous_events = s['events']
                s['consecutive_full_pressure_samples'] = consecutive_full_pressure
                result = child.poll()
                s['child_returncode'] = result
                record(s)
                if result is not None:
                    break
                if STOP_REQUESTED:
                    abort_reason = STOP_REQUESTED
                elif elapsed >= 600:
                    abort_reason = 'wall_time_600_seconds'
                elif s['anon'] + s['kernel'] > 13 * GIB:
                    abort_reason = 'cgroup_anon_plus_kernel_exceeded_13_GiB'
                elif any(s['events'].get(k, 0) > initial['events'].get(k, 0)
                         for k in ('oom', 'oom_kill', 'oom_group_kill')):
                    abort_reason = 'cgroup_oom_counter_increased'
                elif consecutive_full_pressure >= 3:
                    abort_reason = 'full_memory_pressure_or_conservative_proxy_for_three_samples'
                if abort_reason:
                    stop_child(child)
                    result = child.returncode
                    break
        finally:
            if child is not None and child.poll() is None:
                stop_child(child)
            record({'stage': 'finished', 'abort_reason': abort_reason,
                    'child_returncode': result,
                    'elapsed_seconds': round(time.monotonic() - start, 3)})
    return 0 if result == 0 and abort_reason is None else 3


if __name__ == '__main__':
    raise SystemExit(main())
