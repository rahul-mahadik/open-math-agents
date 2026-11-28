#!/usr/bin/env python3
"""Run the upstream proof checker, or audit named standalone helper lemmas.

Helper audits do not establish that a source proves a Left to Solve target.
Only the unmodified upstream checker can report its full submission verdict.
"""

from __future__ import annotations

import argparse
import collections
import contextlib
import datetime as dt
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REPORT_RE = re.compile(
    r"'([^\n]+?)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
    re.DOTALL,
)


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")


def run_logged(command: list[str], *, cwd: Path, env: dict[str, str],
               timeout: int, log: Path) -> tuple[int, bool]:
    """Terminate the whole process group on timeout, including checker children."""
    with log.open("wb") as output:
        process = subprocess.Popen(
            command, cwd=cwd, env=env, stdout=output, stderr=subprocess.STDOUT,
            start_new_session=True,
        )
        try:
            return process.wait(timeout=timeout), False
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGTERM)
            try:
                process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
            return 124, True


def assert_pin(repo: Path, fc: Path) -> str:
    catalog = json.loads((repo / "data/catalog.json").read_text())
    want = catalog["meta"]["upstreamCommit"]
    result = subprocess.run(
        ["git", "-C", str(fc), "rev-parse", "HEAD"],
        text=True, capture_output=True, check=False,
    )
    have = result.stdout.strip() if result.returncode == 0 else "unavailable"
    if have != want:
        raise ValueError(f"upstream pin mismatch: expected {want}, found {have}")
    return want


@contextlib.contextmanager
def checker_lock(fc: Path, deadline: float):
    """Coordinate wrappers sharing a checkout, including across runs directories.

    Direct calls to lake or tools/check.sh do not participate in this lock.
    """
    lock_dir = Path(__file__).resolve().parent / ".locks"
    lock_dir.mkdir(parents=True, exist_ok=True)
    key = hashlib.sha256(str(fc).encode()).hexdigest()[:24]
    with (lock_dir / f"fc-{key}.lock").open("a+") as lock:
        while True:
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except BlockingIOError:
                if time.monotonic() >= deadline:
                    raise ValueError("job timeout while waiting for the checkout checker lock")
                time.sleep(min(0.2, max(0, deadline - time.monotonic())))
        try:
            yield
        finally:
            fcntl.flock(lock, fcntl.LOCK_UN)


def audit_reports(log: str, declarations: list[str]) -> dict[str, list[str]]:
    matches = list(REPORT_RE.finditer(log))
    found = collections.Counter(match.group(1) for match in matches)
    expected = collections.Counter(declarations)
    if found != expected:
        missing = list((expected - found).elements())
        extra = list((found - expected).elements())
        raise ValueError(f"axiom report mismatch; missing={missing}, extra={extra}")
    reports = {}
    for match in matches:
        axioms = {x.strip() for x in (match.group(2) or "").split(",") if x.strip()}
        forbidden = axioms - ALLOWED_AXIOMS
        if forbidden:
            raise ValueError(
                f"{match.group(1)} uses forbidden axioms: {', '.join(sorted(forbidden))}"
            )
        reports[match.group(1)] = sorted(axioms)
    return reports


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path("/workspace/open-math-agents"))
    parser.add_argument("--fc", type=Path, help="pinned formal-conjectures checkout")
    parser.add_argument("--runs-root", type=Path, default=Path(__file__).resolve().parent / "runs")
    parser.add_argument("--timeout", type=int, default=1800,
                        help="whole job timeout in seconds, 1..1800 (default: 1800)")
    subparsers = parser.add_subparsers(dest="mode", required=True)
    proof = subparsers.add_parser("proof", help="run the actual upstream submission checker")
    proof.add_argument("file", type=Path, help="Lean file inside --repo, relative to --repo or absolute")
    helper = subparsers.add_parser("helper", help="audit named helper declarations, not a full target")
    helper.add_argument("file", type=Path, help="standalone Lean source; relative to current directory")
    helper.add_argument("--declaration", "-d", action="append", required=True,
                        help="fully-qualified theorem or lemma name; repeat for every declaration to audit")
    args = parser.parse_args(argv)
    if not 1 <= args.timeout <= 1800:
        parser.error("--timeout must be between 1 and 1800 seconds")
    if args.mode == "helper":
        if len(set(args.declaration)) != len(args.declaration):
            parser.error("--declaration values must be unique")
        if any(not re.fullmatch(r"[\w'.«»]+", name) for name in args.declaration):
            parser.error("declaration names must be qualified Lean identifiers, without whitespace or commands")

    repo = args.repo.expanduser().resolve()
    fc = (args.fc or repo / ".oma/formal-conjectures").expanduser().resolve()
    source = args.file.expanduser()
    if args.mode == "proof" and not source.is_absolute():
        source = repo / source
    source = source.resolve()
    if not source.is_file() or source.suffix != ".lean":
        parser.error(f"not a Lean source file: {source}")
    if args.mode == "proof" and not source.is_relative_to(repo):
        parser.error("proof source must be inside --repo (symlinks are resolved)")

    runs_root = args.runs_root.expanduser().resolve()
    runs_root.mkdir(parents=True, exist_ok=True)
    prefix = dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%SZ-") + args.mode + "-"
    job = Path(tempfile.mkdtemp(prefix=prefix, dir=runs_root))
    shutil.copyfile(source, job / "source.lean")
    original_hash = digest(job / "source.lean")
    metadata = {"mode": args.mode, "source": str(source), "source_sha256": original_hash,
                "repository": str(repo), "formal_conjectures": str(fc),
                "timeout_seconds": args.timeout,
                "started_utc": dt.datetime.now(dt.timezone.utc).isoformat()}
    write_json(job / "job.json", metadata)
    verdict_path = job / "verdict.json"
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan/bin"
    if elan_bin.is_dir():
        env["PATH"] = str(elan_bin) + os.pathsep + env.get("PATH", "")
    env["OMA_FC"] = str(fc)
    started = time.monotonic()
    deadline = started + args.timeout

    def remaining_time() -> int:
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise ValueError("job timeout before starting the compiler/checker")
        return max(1, int(remaining + 0.999))

    result_code = 2
    try:
        with checker_lock(fc, deadline):
            metadata["upstream_commit"] = assert_pin(repo, fc)
            if args.mode == "proof":
                checker = repo / "tools/check.sh"
                if not checker.is_file():
                    raise ValueError(f"upstream checker missing: {checker}")
                command = ["bash", str(checker), source.relative_to(repo).as_posix(), str(verdict_path)]
                rc, timed_out = run_logged(command, cwd=repo, env=env,
                                           timeout=remaining_time(), log=job / "checker.log")
                if timed_out:
                    raise ValueError(f"upstream checker exceeded wrapper timeout ({args.timeout}s)")
                if not verdict_path.exists():
                    raise ValueError(f"upstream checker exited {rc} without a verdict")
                verdict = json.loads(verdict_path.read_text())
                if not isinstance(verdict, dict) or verdict.get("verdict") not in {"accepted", "rejected", "fault"}:
                    raise ValueError("upstream checker returned an invalid verdict")
                if digest(source) != original_hash:
                    raise ValueError("proof source changed while checking; rerun against a stable file")
                metadata["checker_exit_code"] = rc
                if rc != 0 and verdict["verdict"] == "accepted":
                    raise ValueError(f"upstream checker claimed acceptance but exited {rc}")
                result_code = 0 if verdict["verdict"] == "accepted" else (2 if verdict["verdict"] == "fault" else 1)
                # Do not rewrite the upstream verdict: preserve its exact target/lint audit.
            else:
                audit = job / "helper_audit.lean"
                source_text = (job / "source.lean").read_text()
                audit.write_text(source_text + "\n" + "\n".join(
                    f"#print axioms {name}" for name in args.declaration) + "\n")
                rc, timed_out = run_logged(["lake", "env", "lean", str(audit)], cwd=fc, env=env,
                                           timeout=remaining_time(), log=job / "lean.log")
                if timed_out:
                    raise ValueError(f"helper compiler exceeded {args.timeout}s")
                if rc:
                    raise ValueError(f"helper does not compile (Lean exit {rc}); see lean.log")
                reports = audit_reports((job / "lean.log").read_text(errors="replace"), args.declaration)
                verdict = {"verdict": "helpers_verified", "reason": "named helper declarations compile with allowed axioms",
                           "axioms": reports,
                           "scope": "Supporting lemmas only; no Left to Solve target or upstream submission acceptance was checked."}
                write_json(verdict_path, verdict)
                result_code = 0
    except (OSError, ValueError, KeyError, json.JSONDecodeError) as error:
        if verdict_path.exists():
            shutil.copyfile(verdict_path, job / "upstream-verdict.json")
        verdict = {"verdict": "fault", "reason": str(error)}
        write_json(verdict_path, verdict)
        result_code = 2
    metadata["duration_seconds"] = round(time.monotonic() - started, 3)
    metadata["finished_utc"] = dt.datetime.now(dt.timezone.utc).isoformat()
    write_json(job / "job.json", metadata)
    print(json.dumps({"run": str(job), **verdict}, ensure_ascii=False))
    return result_code


if __name__ == "__main__":
    sys.exit(main())
