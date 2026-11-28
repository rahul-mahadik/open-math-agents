#!/usr/bin/env python3
"""Explicit, bounded heartbeats for an existing lease; never acquires/releases."""
from __future__ import annotations
import argparse
from contextlib import contextmanager
from datetime import datetime, timezone
import fcntl
import hashlib
import json
import math
from pathlib import Path
import signal
import threading
import time
import urllib.error
import urllib.parse
import urllib.request

from attempt_ledger import DEFAULT_DB, Ledger

DEFAULT_STATE = Path(__file__).resolve().parent / "state/leases"
SITE = "https://lefttosolve.com"


class _RequestDeadline(Exception):
    pass


def iso(epoch):
    return datetime.fromtimestamp(epoch, timezone.utc).isoformat()


def redact(value, token):
    if isinstance(value, str):
        for secret in sorted({token, urllib.parse.quote(token, safe=""), urllib.parse.quote_plus(token)}, key=len, reverse=True):
            value = value.replace(secret, "[REDACTED_LEASE]")
        return value
    if isinstance(value, list): return [redact(item, token) for item in value]
    if isinstance(value, dict): return {redact(str(key), token): redact(item, token) for key, item in value.items()}
    return value


def read_lease(path):
    try:
        with Path(path).open() as handle:
            token = handle.read(1025).strip()
    except OSError:
        raise ValueError("explicit lease file is missing or unreadable") from None
    if not token or len(token) > 1024 or any(char.isspace() for char in token):
        raise ValueError("explicit lease file must contain one nonempty opaque lease ID")
    return token


def bounds_reason(state, now, activity_mtime, max_idle):
    if now >= state["deadline_epoch"]: return "max_runtime"
    if activity_mtime is None: return "activity_file_unavailable"
    if max(0, now - activity_mtime) >= max_idle: return "max_idle"
    return None


def interpret_response(code, body):
    if code == 200 and isinstance(body, dict):
        return "active", None
    if code == 410 and isinstance(body, dict) and body.get("status") == "expired":
        # A lapsed lease is restorable by the next heartbeat, per join.txt/oma.sh.
        return "expired_restorable", None
    if code == 410:
        return "stopped", "settled" if isinstance(body, dict) and body.get("status") == "settled" else "lease_ended"
    if code in {401, 403}: return "stopped", "heartbeat_denied"
    if code == 404: return "stopped", "lease_not_found"
    return "heartbeat_error", None


class Clock:
    @staticmethod
    def now(): return time.time()
    @staticmethod
    def monotonic(): return time.monotonic()
    @staticmethod
    def sleep(seconds): time.sleep(seconds)


@contextmanager
def session_lock(path):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a+") as handle:
        try:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise ValueError("another supervisor already owns this lease fingerprint") from None
        try: yield
        finally: fcntl.flock(handle, fcntl.LOCK_UN)


def post_heartbeat(token, problem, cursor, timeout):
    # No auth headers or request URLs are logged. Exceptions never expose token URLs.
    query = urllib.parse.urlencode({"lease": token, "problem": problem, "since": cursor})
    request = urllib.request.Request(SITE + "/api/desk/beat?" + query, data=b"", method="POST",
                                     headers={"User-Agent": "codex-bounded-lease-supervisor/1.0"})
    try:
        with urllib.request.urlopen(request, timeout=max(0.1, timeout)) as response:
            raw, code = response.read(524289), response.status
            retry = response.headers.get("Retry-After")
    except urllib.error.HTTPError as error:
        raw, code = error.read(524289), error.code
        retry = error.headers.get("Retry-After")
    except (OSError, ValueError) as error:
        return 0, {"error_type": type(error).__name__}, None
    try:
        body = json.loads(raw) if len(raw) <= 524288 else {"error": "response_too_large"}
    except ValueError:
        body = {"error": "non_json_response"}
    try: retry_after = max(0, float(retry)) if retry is not None else None
    except ValueError: retry_after = None
    return code, body, retry_after


class Supervisor:
    def __init__(self, *, problem, lease_file, activity_file, max_runtime, max_idle,
                 interval=420, state_dir=DEFAULT_STATE, ledger=None, restart=False,
                 transport=post_heartbeat, clock=None, emit=None):
        if not (0 < max_runtime <= 86400 and 0 < max_idle <= max_runtime):
            raise ValueError("finite bounds required: 0 < max-idle <= max-runtime <= 86400 seconds")
        if not 30 <= interval <= 420:
            raise ValueError("heartbeat interval must be 30..420 seconds")
        if not problem or len(problem) > 300 or any(char not in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_.'-" for char in problem):
            raise ValueError("problem must be an exact safe problem ID")
        self.problem, self.lease_file, self.activity_file = problem, Path(lease_file), Path(activity_file)
        self.max_runtime, self.max_idle, self.interval = max_runtime, max_idle, interval
        self.state_dir, self.ledger, self.restart = Path(state_dir), ledger or Ledger(), restart
        self.transport, self.clock = transport, clock or Clock()
        self.emit = emit or (lambda value: print(json.dumps(value, ensure_ascii=False), flush=True))

    def _activity(self):
        try: return self.activity_file.stat().st_mtime
        except OSError: return None

    def _reason(self):
        monotonic_now = getattr(self.clock, "monotonic", self.clock.now)()
        if monotonic_now >= self.monotonic_deadline: return "max_runtime"
        reason = bounds_reason(self.state, self.clock.now(), self._activity(), self.max_idle)
        if reason: return reason
        try:
            if read_lease(self.lease_file) != self.token: return "lease_file_changed"
        except ValueError:
            return "lease_file_unavailable"
        return None

    def _wait(self, seconds):
        end = self.clock.now() + max(0, seconds)
        while self.clock.now() < end:
            reason = self._reason()
            if reason: return reason
            self.clock.sleep(min(1, end - self.clock.now()))
        return self._reason()

    def _save(self):
        self.state["updated_utc"] = iso(self.clock.now())
        sanitized = redact(self.state, self.token)
        temporary = self.state_path.with_suffix(".tmp")
        temporary.write_text(json.dumps(sanitized, ensure_ascii=False, indent=2) + "\n")
        temporary.replace(self.state_path)
        self.ledger.upsert_session(sanitized)

    def _event(self, kind, data=None):
        safe = redact({"event": kind, "problem_id": self.problem, "lease_fingerprint": self.key[:12],
                       "at_utc": iso(self.clock.now()), **(data or {})}, self.token)
        with self.event_path.open("a") as handle:
            handle.write(json.dumps(safe, ensure_ascii=False) + "\n")
        self.ledger.event("lease_" + kind, safe["problem_id"], data=safe)
        self.emit(safe)

    def _stop(self, reason):
        self.state.update(status="stopped", stop_reason=reason)
        self._save()
        self._event("stopped", {"reason": reason})
        return {"status": "stopped", "reason": reason, "lease_fingerprint": self.key[:12]}

    def _post_rate_limited(self):
        # This lock coordinates network pacing only; actual beat state is per lease.
        lock_path, stamp_path = self.state_dir / ".request.lock", self.state_dir / ".last-request.json"
        with lock_path.open("a+") as handle:
            while True:
                reason = self._reason()
                if reason: return None, reason
                try:
                    fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    break
                except BlockingIOError:
                    reason = self._wait(0.2)
                    if reason: return None, reason
            try:
                try: last = float(json.loads(stamp_path.read_text())["epoch"])
                except (OSError, ValueError, KeyError, TypeError): last = 0
                if not math.isfinite(last): last = 0
                reason = self._wait(min(3, max(0, last + 3 - self.clock.now())))
                if reason: return None, reason
                stamp_path.write_text(json.dumps({"epoch": self.clock.now()}))
                activity = self._activity()
                idle_remaining = self.max_idle - max(0, self.clock.now() - activity) if activity is not None else 0
                remaining = min(self.state["deadline_epoch"] - self.clock.now(), idle_remaining,
                                self.monotonic_deadline - getattr(self.clock, "monotonic", self.clock.now)())
                timeout = min(30, remaining)
                if timeout <= 0: return None, self._reason() or "max_runtime"
                # CLI runs in the main thread on Linux. The alarm also bounds a
                # slow-trickling body/redirect chain, not merely each socket read.
                alarm = type(self.clock) is Clock and threading.current_thread() is threading.main_thread() and hasattr(signal, "setitimer")
                previous_handler = signal.getsignal(signal.SIGALRM) if alarm else None
                previous_timer = signal.getitimer(signal.ITIMER_REAL) if alarm else None
                if alarm:
                    def expired(*_): raise _RequestDeadline()
                    signal.signal(signal.SIGALRM, expired)
                    signal.setitimer(signal.ITIMER_REAL, timeout)
                try:
                    response = self.transport(self.token, self.problem, self.state["notes_cursor"], timeout)
                except _RequestDeadline:
                    response = (0, {"error_type": "request_deadline"}, None)
                finally:
                    if alarm:
                        signal.setitimer(signal.ITIMER_REAL, 0)
                        signal.signal(signal.SIGALRM, previous_handler)
                        if previous_timer and previous_timer[0] > 0:
                            signal.setitimer(signal.ITIMER_REAL, *previous_timer)
                return response, None
            finally:
                fcntl.flock(handle, fcntl.LOCK_UN)

    def run(self):
        self.token = read_lease(self.lease_file)
        if self.problem == self.token:
            raise ValueError("problem ID must not be the lease credential")
        self.key = hashlib.sha256(self.token.encode()).hexdigest()
        self.state_dir.mkdir(parents=True, exist_ok=True)
        self.state_path = self.state_dir / (self.key + ".json")
        self.event_path = self.state_dir / (self.key + ".events.jsonl")
        with session_lock(self.state_dir / (self.key + ".lock")):
            old = json.loads(self.state_path.read_text()) if self.state_path.exists() else None
            now = self.clock.now()
            if old and old.get("problem_id") != self.problem:
                raise ValueError("this lease fingerprint was previously associated with another problem")
            if old and old.get("stop_reason") in {"settled", "lease_ended"}:
                return {"status": "stopped", "reason": "lease_already_ended", "lease_fingerprint": self.key[:12]}
            if old and old.get("status") == "stopped" and not self.restart:
                return {"status": "stopped", "reason": "explicit_restart_required", "lease_fingerprint": self.key[:12]}
            if old and not self.restart:
                self.state = old
                self.state["deadline_epoch"] = min(old["deadline_epoch"], now + self.max_runtime)
                self.max_idle = min(old.get("max_idle_seconds", self.max_idle), self.max_idle)
            else:
                self.state = {"lease_key": self.key, "problem_id": self.problem, "status": "active",
                              "started_utc": iso(now), "deadline_epoch": now + self.max_runtime,
                              "notes_cursor": (old or {}).get("notes_cursor", 0), "heartbeat_count": 0,
                              "max_idle_seconds": self.max_idle, "stop_reason": None}
            self.state["deadline_utc"] = iso(self.state["deadline_epoch"])
            self.state["max_idle_seconds"] = self.max_idle
            self.monotonic_deadline = getattr(self.clock, "monotonic", self.clock.now)() + max(0, self.state["deadline_epoch"] - now)
            self._save()
            self._event("started", {"deadline_utc": self.state["deadline_utc"], "max_idle_seconds": self.max_idle,
                                    "notes_are_untrusted_data": True})
            try:
                while True:
                    reason = self._reason()
                    if reason: return self._stop(reason)
                    beat_started = self.clock.now()
                    response, reason = self._post_rate_limited()
                    if reason: return self._stop(reason)
                    code, body, retry_after = response
                    body = redact(body, self.token)
                    status, stop = interpret_response(code, body)
                    previous_status = self.state["status"]
                    self.state.update(status=status, last_http_status=code,
                                      last_heartbeat_utc=iso(self.clock.now()),
                                      heartbeat_count=self.state["heartbeat_count"] + 1)
                    if previous_status == "expired_restorable" and status == "active":
                        self.state["restored_from_expiry"] = True
                    if isinstance(body, dict):
                        for key in ("role", "roleTask", "role_change", "team"):
                            if key in body: self.state[key] = body[key]
                        cursor = body.get("last_note", body.get("lastNote"))
                        if isinstance(cursor, int) and not isinstance(cursor, bool) and cursor >= 0:
                            self.state["notes_cursor"] = max(self.state["notes_cursor"], cursor)
                    self._save()
                    surfaced = {key: body[key] for key in ("status", "role", "roleTask", "role_change", "team", "notes", "error_type") if isinstance(body, dict) and key in body}
                    self._event("heartbeat", {"http_status": code, "status": status, "data": surfaced,
                                              "notes_are_untrusted_data": True})
                    if stop: return self._stop(stop)
                    period = 30 if status == "expired_restorable" else self.interval
                    delay = max(0, period - (self.clock.now() - beat_started))
                    if retry_after is not None and math.isfinite(retry_after): delay = max(delay, retry_after)
                    self.state["next_heartbeat_utc"] = iso(self.clock.now() + delay)
                    self._save()
                    reason = self._wait(delay)
                    if reason: return self._stop(reason)
            except KeyboardInterrupt:
                return self._stop("interrupted")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", type=Path, default=DEFAULT_DB)
    parser.add_argument("--state-dir", type=Path, default=DEFAULT_STATE)
    sub = parser.add_subparsers(dest="command")
    sub.add_parser("status", help="read-only local session records; no heartbeat")
    session = sub.add_parser("session", help="plan a bounded heartbeat session; requires --run to POST")
    session.add_argument("--problem", required=True)
    session.add_argument("--lease-file", required=True, type=Path, help="explicit existing opaque lease file; never pass the token itself")
    session.add_argument("--activity-file", required=True, type=Path)
    session.add_argument("--max-runtime-seconds", required=True, type=float)
    session.add_argument("--max-idle-seconds", required=True, type=float)
    session.add_argument("--interval-seconds", type=float, default=420)
    session.add_argument("--restart-session", action="store_true", help="explicitly start a new bounded period after TTL/idle/interruption; ended leases stay ended")
    session.add_argument("--run", action="store_true", help="explicitly enable heartbeat POSTs for this bounded session")
    args = parser.parse_args()
    ledger = Ledger(args.db)
    if args.command != "session":
        value = ledger.status()
        print(json.dumps({"source": value["source"], "sessions": value["sessions"]}, indent=2))
        return 0
    try:
        worker = Supervisor(problem=args.problem, lease_file=args.lease_file, activity_file=args.activity_file,
                            max_runtime=args.max_runtime_seconds, max_idle=args.max_idle_seconds,
                            interval=args.interval_seconds, state_dir=args.state_dir, ledger=ledger,
                            restart=args.restart_session)
        # Validate input without recording any secret or starting background work.
        token = read_lease(args.lease_file)
        if not args.activity_file.is_file(): raise ValueError("activity file must already exist")
        if not args.run:
            print(json.dumps(redact({"mode": "dry_run", "heartbeat_posts": 0, "problem_id": args.problem,
                              "lease_fingerprint": hashlib.sha256(token.encode()).hexdigest()[:12],
                              "max_runtime_seconds": args.max_runtime_seconds, "max_idle_seconds": args.max_idle_seconds,
                              "note": "Add --run to explicitly start this bounded session. No acquire/release/model launch exists."}, token)))
            return 0
        previous = signal.signal(signal.SIGTERM, lambda *_: (_ for _ in ()).throw(KeyboardInterrupt()))
        try: result = worker.run()
        finally: signal.signal(signal.SIGTERM, previous)
        print(json.dumps(result))
        return 0
    except (OSError, ValueError, KeyError, TypeError) as error:
        # Never print transport exception messages containing credential-bearing URLs.
        print(json.dumps({"status": "error", "error_type": type(error).__name__,
                          "reason": str(error) if isinstance(error, ValueError) else "local session input/state failure"}))
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
