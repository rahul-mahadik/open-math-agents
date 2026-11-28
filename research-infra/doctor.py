#!/usr/bin/env python3
"""Read-only Lean/GitHub/cache diagnostics. Never installs or changes access."""
import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import shutil
import subprocess
import urllib.error
import urllib.request


def command(args, cwd=None):
    try:
        result = subprocess.run(args, cwd=cwd, capture_output=True, text=True, timeout=20)
        return result.returncode, result.stdout.strip()
    except (OSError, subprocess.TimeoutExpired):
        return None, ""


def inspect(repo, fc, network):
    usage = shutil.disk_usage(repo if repo.exists() else repo.parent)
    data = {"observed_at_utc": datetime.now(timezone.utc).isoformat(),
            "cpu_logical": os.cpu_count(),
            "disk_free_gib": round(usage.free / 2**30, 1),
            "disk_total_gib": round(usage.total / 2**30, 1)}
    meminfo = Path("/proc/meminfo")
    if meminfo.exists():
        total_kib = int(next(line.split()[1] for line in meminfo.read_text().splitlines() if line.startswith("MemTotal:")))
        data["memory_gib"] = round(total_kib / 2**20, 1)
    catalog = repo / "data/catalog.json"
    pin = json.loads(catalog.read_text())["meta"]["upstreamCommit"] if catalog.exists() else None
    _, have = command(["git", "rev-parse", "HEAD"], fc) if fc.exists() else (None, "")
    data["formal_conjectures"] = {"path": str(fc), "required_commit": pin, "actual_commit": have or None,
                                  "pin_matches": bool(pin and have == pin)}
    toolchain_file = fc / "lean-toolchain"
    toolchain = toolchain_file.read_text().strip() if toolchain_file.exists() else None
    elan_home = Path(os.environ.get("ELAN_HOME", str(Path.home() / ".elan")))
    lean = elan_home / "toolchains" / toolchain.replace("/", "--").replace(":", "---") / "bin/lean" if toolchain else None
    # Invoke an already-installed binary directly, so elan cannot download it.
    lean_rc, version = command([str(lean), "--version"]) if lean and lean.is_file() else (None, "")
    data["lean"] = {"required_toolchain": toolchain, "installed_binary": str(lean) if lean and lean.is_file() else None,
                    "version": version if lean_rc == 0 else None}
    data["github"] = {"checked": False}
    data["mathlib_cache"] = {"checked": False, "host": "lakecache.blob.core.windows.net"}
    if network:
        rc, login = command(["gh", "api", "user", "--jq", ".login"])
        github = {"checked": True, "authenticated_login": login if rc == 0 else None}
        if rc == 0:
            fork = login + "/open-math-agents"
            frc, output = command(["gh", "api", "repos/" + fork, "--jq", "{full_name,fork,permissions}"])
            github["expected_fork"] = fork
            github["fork_access"] = json.loads(output) if frc == 0 else "missing_or_not_accessible"
        data["github"] = github
        cache = {"checked": True, "host": "lakecache.blob.core.windows.net"}
        try:
            request = urllib.request.Request("https://lakecache.blob.core.windows.net/mathlib4-master", method="HEAD")
            with urllib.request.urlopen(request, timeout=15) as response:
                cache["http_status"] = response.status
        except urllib.error.HTTPError as error:
            cache["http_status"] = error.code
            cache["error"] = "HTTP response; check whether host root denies listing before concluding artifact downloads fail"
        except (urllib.error.URLError, OSError) as error:
            cache["http_status"] = None
            cache["error"] = str(error.reason) if isinstance(error, urllib.error.URLError) else type(error).__name__
        data["mathlib_cache"] = cache
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path("/workspace/open-math-agents"))
    parser.add_argument("--fc", type=Path)
    parser.add_argument("--skip-network", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = inspect(args.repo.resolve(), (args.fc or args.repo / ".oma/formal-conjectures").resolve(), not args.skip_network)
    text = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
