#!/usr/bin/env python3
"""Inspect/prewarm the pinned Lean environment; status-only unless --run."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request

from check_proof import checker_lock, run_logged, write_json

EXPECTED_FC_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.33.1"
EXPECTED_MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
DEFAULT_CACHE_ENDPOINT = "https://lakecache.blob.core.windows.net/mathlib4-master"
FULL_SOURCE_TARGETS = ["Mathlib", "FormalConjecturesUtil", "FormalConjecturesForMathlib"]


def remaining(deadline, cap):
    if deadline is None:
        return cap
    value = deadline - time.monotonic()
    if value <= 0:
        raise ValueError("prewarm deadline expired during readiness checks")
    return min(cap, value)


def git_head(path, deadline=None):
    result = subprocess.run(["git", "-C", str(path), "rev-parse", "HEAD"],
                            capture_output=True, text=True, timeout=remaining(deadline, 10))
    return result.stdout.strip() if result.returncode == 0 else None


def active_writers(fc, proc_root=Path("/proc")):
    """Best-effort detection of direct Lean/Lake jobs outside our advisory lock."""
    found = []
    fc_text = str(fc.resolve())
    for proc in proc_root.iterdir():
        if not proc.name.isdigit() or int(proc.name) == os.getpid():
            continue
        try:
            args = (proc / "cmdline").read_bytes().split(b"\0")
            args = [arg.decode(errors="replace") for arg in args if arg]
            if not args or Path(args[0]).name not in {"lake", "lean", "leanc", "leanmake", "leanchecker"}:
                continue
            cwd = str((proc / "cwd").resolve())
            touches_fc = cwd == fc_text or cwd.startswith(fc_text + os.sep) or any(fc_text in arg for arg in args[1:])
            if touches_fc:
                # Do not log full command lines, which might contain user inputs.
                found.append({"pid": int(proc.name), "program": Path(args[0]).name})
        except (OSError, PermissionError, ValueError):
            continue
    return sorted(found, key=lambda row: row["pid"])


def installed_lean_version(binary, deadline=None):
    result = subprocess.run([str(binary), "--version"], capture_output=True, text=True,
                            timeout=remaining(deadline, 10))
    return result.stdout.strip() if result.returncode == 0 else None


def inspect_environment(repo, fc, elan_home, deadline=None):
    blockers = []
    catalog = json.loads((repo / "data/catalog.json").read_text())
    catalog_pin = catalog.get("meta", {}).get("upstreamCommit")
    actual = git_head(fc, deadline)
    if catalog_pin != EXPECTED_FC_COMMIT:
        blockers.append("catalog upstream commit differs from this kit's original pinned commit")
    if actual != EXPECTED_FC_COMMIT:
        blockers.append("formal-conjectures checkout is not at the original pinned commit")
    toolchain_path = fc / "lean-toolchain"
    toolchain = toolchain_path.read_text().strip() if toolchain_path.is_file() else None
    if toolchain != EXPECTED_TOOLCHAIN:
        blockers.append("lean-toolchain differs from the required pinned version")
    toolchain_dir = elan_home / "toolchains" / EXPECTED_TOOLCHAIN.replace("/", "--").replace(":", "---") / "bin"
    installed = {name: (toolchain_dir / name).is_file() and os.access(toolchain_dir / name, os.X_OK)
                 for name in ("lean", "lake", "leantar")}
    lean_version = installed_lean_version(toolchain_dir / "lean", deadline) if installed["lean"] else None
    if lean_version and not re.match(r"^Lean \(version 4\.33\.1(?:,|\))", lean_version):
        blockers.append("installed raw Lean binary reports a different version")
    if installed["lean"] and not lean_version:
        blockers.append("installed raw Lean binary did not report its version")
    if not all(installed.values()):
        blockers.append("pinned lean/lake/leantar binaries are not installed; no installer will run")
    manifest_path = fc / "lake-manifest.json"
    dependencies = []
    if not manifest_path.is_file():
        blockers.append("lake-manifest.json is missing; dependencies will not be resolved automatically")
    else:
        manifest = json.loads(manifest_path.read_text())
        packages_dir = fc / manifest.get("packagesDir", ".lake/packages")
        for package in manifest.get("packages", []):
            path = packages_dir / package["name"]
            have = git_head(path, deadline) if path.is_dir() else None
            want = package.get("rev")
            ready = bool(want and have == want)
            dependencies.append({"name": package["name"], "required_commit": want,
                                 "actual_commit": have, "ready": ready})
            if not ready:
                blockers.append(f"dependency {package['name']} missing or not at its manifest commit")
        mathlib = next((p for p in dependencies if p["name"] == "mathlib"), None)
        if mathlib is None or mathlib["required_commit"] != EXPECTED_MATHLIB_COMMIT:
            blockers.append("Mathlib manifest commit differs from the original pinned version")
    writers = active_writers(fc)
    return {"required_upstream_commit": EXPECTED_FC_COMMIT, "catalog_upstream_commit": catalog_pin,
            "actual_upstream_commit": actual, "required_toolchain": EXPECTED_TOOLCHAIN,
            "actual_toolchain": toolchain, "toolchain_bin": str(toolchain_dir),
            "installed_binaries": installed, "lean_version": lean_version, "dependencies": dependencies,
            "active_writers": writers, "blockers": blockers,
            "cache": {"status": "not_probed", "reason": "status mode makes no network requests"}}


def probe_cache(url, *, artifact=False, deadline=None):
    parsed = urllib.parse.urlsplit(url)
    if parsed.scheme != "https" or parsed.username or parsed.password or parsed.query or parsed.fragment:
        raise ValueError("cache probe must be an unsigned HTTPS URL without credentials/query/fragment")
    host = parsed.hostname or ""
    if host != "lakecache.blob.core.windows.net":
        raise ValueError("cache probe must use the documented lakecache.blob.core.windows.net host")
    report = {"host": host, "probe_kind": "artifact" if artifact else "endpoint"}
    try:
        request = urllib.request.Request(url, method="HEAD", headers={"User-Agent": "codex-lean-prewarm/1.0"})
        with urllib.request.urlopen(request, timeout=remaining(deadline, 15)) as response:
            report.update(http_status=response.status,
                          status="verified" if artifact and 200 <= response.status < 300 else "endpoint_reachable")
    except urllib.error.HTTPError as error:
        report.update(http_status=error.code, status="artifact_unavailable" if artifact else "endpoint_artifacts_unverified")
    except (urllib.error.URLError, OSError) as error:
        reason = str(error.reason) if isinstance(error, urllib.error.URLError) else type(error).__name__
        report.update(http_status=None, status="connection_blocked", error=reason)
    return report


def choose_command(report, args):
    if report["blockers"]:
        return None, "environment_not_ready"
    if report["active_writers"]:
        return None, "active_lean_lake_writers"
    lake = str(Path(report["toolchain_bin"]) / "lake")
    if args.source_build:
        return [lake, "build", *args.source_build], "explicit_targeted_source_build"
    if args.full_source_build:
        return [lake, "build", *FULL_SOURCE_TARGETS], "explicit_full_shared_source_build"
    if report["cache"].get("status") == "verified":
        return [lake, "exe", "cache", "get"], "verified_cache_artifact"
    return None, "cache_artifacts_not_verified; supply an actual --cache-artifact-url or explicitly choose source build"


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path("/workspace/open-math-agents"))
    parser.add_argument("--fc", type=Path)
    parser.add_argument("--elan-home", type=Path, default=Path(os.environ.get("ELAN_HOME", str(Path.home() / ".elan"))))
    parser.add_argument("--run", action="store_true", help="explicitly execute one bounded prewarm action")
    parser.add_argument("--probe-cache", action="store_true", help="read-only endpoint probe, even in status mode")
    parser.add_argument("--cache-artifact-url", help="known unsigned HTTPS artifact URL on the documented Mathlib cache host")
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--source-build", action="append", default=[], metavar="MODULE", help="explicit source-build target; repeatable")
    source.add_argument("--full-source-build", action="store_true", help="explicitly build Mathlib and shared FC libraries from source")
    parser.add_argument("--timeout", type=int, default=1800, help="total job bound, 1..7200 seconds")
    parser.add_argument("--runs-root", type=Path, default=Path(__file__).resolve().parent / "runs")
    args = parser.parse_args(argv)
    if not 1 <= args.timeout <= 7200:
        parser.error("--timeout must be in 1..7200 seconds")
    if any(not re.fullmatch(r"[\w.«»]+", module) or module.startswith(".") for module in args.source_build):
        parser.error("source-build targets must be Lean module identifiers")
    repo = args.repo.expanduser().resolve()
    fc = (args.fc or repo / ".oma/formal-conjectures").expanduser().resolve()
    start = time.monotonic()
    deadline = start + args.timeout if args.run else None
    try:
        report = inspect_environment(repo, fc, args.elan_home.expanduser().resolve(), deadline)
    except (OSError, ValueError, KeyError, subprocess.TimeoutExpired) as error:
        print(json.dumps({"status": "blocked", "reason": str(error)}))
        return 2
    report.update(mode="run" if args.run else "status", observed_at_utc=datetime.now(timezone.utc).isoformat())
    if args.probe_cache or args.cache_artifact_url or args.run:
        # A busy shared checkout is diagnosed without even beginning prewarm.
        if not args.run or (not report["blockers"] and not report["active_writers"]):
            try:
                report["cache"] = probe_cache(args.cache_artifact_url or DEFAULT_CACHE_ENDPOINT,
                                               artifact=bool(args.cache_artifact_url), deadline=deadline)
            except ValueError as error:
                parser.error(str(error))
    command, reason = choose_command(report, args)
    report.update(planned_command=command, plan_reason=reason)
    if not args.run:
        report["status"] = "status_only"
        print(json.dumps(report, indent=2))
        return 0
    args.runs_root = args.runs_root.expanduser().resolve()
    args.runs_root.mkdir(parents=True, exist_ok=True)
    job = Path(tempfile.mkdtemp(prefix=datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ-prewarm-"), dir=args.runs_root))
    report["run_directory"] = str(job)
    if command is None:
        report["status"] = "blocked"
        write_json(job / "prewarm.json", report)
        print(json.dumps(report, indent=2))
        return 2
    env = os.environ.copy()
    env["PATH"] = report["toolchain_bin"] + os.pathsep + env.get("PATH", "")
    try:
        with checker_lock(fc, deadline):
            # Recheck after waiting on the shared lock; direct jobs do not honor it.
            fresh = inspect_environment(repo, fc, args.elan_home.expanduser().resolve(), deadline)
            if fresh["blockers"] or fresh["active_writers"]:
                report.update(status="blocked", blockers=fresh["blockers"], active_writers=fresh["active_writers"],
                              plan_reason="checkout_changed_or_external_writers_after_lock")
            else:
                remaining = int(deadline - time.monotonic())
                if remaining <= 0:
                    raise ValueError("job deadline expired before prewarm")
                rc, timed_out = run_logged(command, cwd=fc, env=env, timeout=remaining, log=job / "build.log")
                report.update(status="completed" if rc == 0 else "failed", exit_code=rc, timed_out=timed_out)
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        report.update(status="blocked", error=str(error))
    report["duration_seconds"] = round(time.monotonic() - start, 3)
    write_json(job / "prewarm.json", report)
    print(json.dumps(report, indent=2))
    return 0 if report["status"] == "completed" else 2


if __name__ == "__main__":
    raise SystemExit(main())
