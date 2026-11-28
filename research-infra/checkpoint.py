#!/usr/bin/env python3
"""Read-only checkpoint status, or prepare a guarded capture recipe. Never archives."""
from __future__ import annotations
import argparse
from datetime import datetime, timezone
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import shlex
import shutil
import stat
import sys

from bootstrap import inspect_environment

GIB = 2**30


def sha_file(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""): digest.update(block)
    return digest.hexdigest()


def serialized(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n").encode()


def inside(path, root):
    return path == root or path.is_relative_to(root)


def inventory(roots):
    """Metadata inventory, including hidden trees; never follows directory symlinks."""
    entries, errors, external, seen = [], [], [], set()
    payload, allocated = 0, 0
    paths = [Path(root).resolve() for root in roots]
    def visit(path, label):
        nonlocal payload, allocated
        try:
            info = path.lstat()
            entry = {"path": label, "size": info.st_size, "mode": info.st_mode,
                     "mtime_ns": info.st_mtime_ns, "ctime_ns": info.st_ctime_ns}
            if stat.S_ISLNK(info.st_mode):
                entry["link"] = os.readlink(path)
                resolved = path.resolve()
                if not any(inside(resolved, root) for root in paths): external.append(label)
            elif stat.S_ISREG(info.st_mode):
                identity = (info.st_dev, info.st_ino)
                if identity not in seen:
                    payload += info.st_size
                    allocated += info.st_blocks * 512
                    seen.add(identity)
            elif not stat.S_ISDIR(info.st_mode):
                errors.append(label + ": unsupported special file")
            entries.append(entry)
            if stat.S_ISDIR(info.st_mode):
                for child in sorted(path.iterdir()): visit(child, label + "/" + child.name)
        except (OSError, RuntimeError) as error:
            errors.append(label + ": " + type(error).__name__)
    for root in paths: visit(root, root.name)
    digest = hashlib.sha256(serialized(entries)).hexdigest()
    return {"entries": entries, "inventory_sha256": digest, "payload_bytes": payload,
            "allocated_bytes": allocated, "entry_count": len(entries), "errors": errors,
            "external_symlinks": external}


def resource_bound(tree, free, reserve, max_archive_bytes=None):
    # Conservative for this metadata inventory, including PAX headers and JSON.
    manifest_bytes = len(serialized(tree["entries"]))
    headers = sum(4096 + len(row["path"].encode()) + len(row.get("link", "").encode()) for row in tree["entries"])
    # Tests may supply a summarized synthetic tree without individual entries.
    headers = max(headers, 4096 * tree["entry_count"])
    tar_bytes = tree["payload_bytes"] + headers + manifest_bytes + 1024**2
    archive_bound = math.ceil(tar_bytes * 1.01) + 1024**2
    if max_archive_bytes is not None and (not isinstance(max_archive_bytes, int) or isinstance(max_archive_bytes, bool) or max_archive_bytes <= 0):
        raise ValueError("explicit archive cap must be a positive integer byte count")
    budget = archive_bound if max_archive_bytes is None else max_archive_bytes
    return {"free_bytes": free, "reserve_bytes": reserve, "tar_bound_bytes": tar_bytes,
            "compressed_worst_case_budget_bytes": archive_bound,
            "archive_budget_mode": "conservative" if max_archive_bytes is None else "explicit_compressed_cap",
            "archive_cap_bytes": max_archive_bytes, "archive_budget_bytes": budget,
            "required_free_bytes": budget + reserve,
            "headroom_after_bound_bytes": free - archive_bound - reserve,
            "headroom_after_budget_bytes": free - budget - reserve,
            "space_ok": free >= budget + reserve,
            "compression_fit_unknown": max_archive_bytes is not None and max_archive_bytes < archive_bound,
            "cap_enforcement": "RLIMIT_FSIZE bytes in compressor child" if max_archive_bytes is not None else None,
            "compression_ratio_assumed": False}


def existing_parent(path):
    path = Path(path)
    while not path.exists(): path = path.parent
    return path


def inspect(repo, fc, elan, download_cache, output, reserve=2 * GIB, max_archive_bytes=None):
    roots = [fc.resolve(), elan.resolve()]
    if download_cache and download_cache.exists(): roots.append(download_cache.resolve())
    environment = inspect_environment(repo.resolve(), fc.resolve(), elan.resolve())
    tree = inventory(roots)
    blockers = list(environment["blockers"])
    if environment["active_writers"]: blockers.append("active Lean/Lake writers; estimates are not a consistent checkpoint")
    if len({root.name for root in roots}) != len(roots): blockers.append("source root basenames collide in archive")
    if tree["errors"]: blockers.append("source inventory changed or contains unreadable/special entries")
    if tree["external_symlinks"]: blockers.append("external source symlinks would leave dependencies outside the checkpoint")
    if any(inside(output.resolve(), root) for root in roots): blockers.append("archive destination must be outside all source roots")
    if output.exists() or output.with_name(output.name + ".partial").exists(): blockers.append("archive or partial destination already exists")
    programs = {name: shutil.which(name) for name in ("tar", "zstd", "flock", "sha256sum")}
    if not all(programs.values()): blockers.append("tar, zstd, flock and sha256sum must already be installed")
    bound = resource_bound(tree, shutil.disk_usage(existing_parent(output.parent)).free, reserve, max_archive_bytes)
    if not bound["space_ok"]:
        blockers.append("insufficient space for " + ("conservative archive bound" if max_archive_bytes is None else "explicit archive cap") + " plus reserve")
    hashes = {name: sha_file(fc / name) for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json") if (fc / name).is_file()}
    report = {"observed_at_utc": datetime.now(timezone.utc).isoformat(), "mode": "status_only",
              "ready": not blockers, "blockers": blockers, "active_writers": environment["active_writers"],
              "roots": [str(root) for root in roots], "output": str(output.resolve()),
              "upstream_commit": environment["actual_upstream_commit"], "toolchain": environment["actual_toolchain"],
              "dependencies": environment["dependencies"], "pinned_file_sha256": hashes,
              "platform": {"system": platform.system(), "machine": platform.machine()},
              "programs": programs, "resources": bound,
              "inventory": {key: value for key, value in tree.items() if key != "entries"}}
    return report, tree


def compression_command(program, partial, max_archive_bytes=None):
    command = [program, "-T2", "-3", "--no-progress", "-o", str(partial)]
    if max_archive_bytes is None: return command
    if not isinstance(max_archive_bytes, int) or isinstance(max_archive_bytes, bool) or max_archive_bytes <= 0:
        raise ValueError("explicit archive cap must be a positive integer byte count")
    # RLIMIT_FSIZE uses bytes, unlike shell ulimit's implementation-dependent units.
    # Only the exec'ed compressor child is restricted; the parent and source tree
    # are untouched. Disable cores so a limit failure cannot create another file.
    code = ("import os,resource,signal,sys; cap=int(sys.argv[1]); "
            "resource.setrlimit(resource.RLIMIT_FSIZE,(cap,cap)); "
            "resource.setrlimit(resource.RLIMIT_CORE,(0,0)); "
            "signal.signal(signal.SIGXFSZ,signal.SIG_DFL); "
            "os.execv(sys.argv[2],sys.argv[2:])")
    return [sys.executable, "-c", code, str(max_archive_bytes), *command]


def verify_plan(path, before=False):
    plan = json.loads(path.read_text())
    if sha_file(Path(__file__)) != plan["checkpoint_tool_sha256"]:
        raise ValueError("checkpoint tool changed after plan preparation")
    manifest = path.parent / "SOURCE-MANIFEST.json"
    if sha_file(manifest) != plan["source_manifest_sha256"]:
        raise ValueError("prepared source manifest changed")
    repo, fc, elan = (Path(plan[name]) for name in ("repository", "fc", "elan"))
    current = inspect_environment(repo, fc, elan)
    if current["blockers"] or current["active_writers"]:
        raise ValueError("source pins changed or Lean/Lake writers are active")
    tree = inventory([Path(root) for root in plan["roots"]])
    if tree["errors"] or tree["external_symlinks"] or tree["inventory_sha256"] != plan["inventory"]["inventory_sha256"]:
        raise ValueError("source inventory changed; partial archive must not be finalized")
    for name, expected in plan["pinned_file_sha256"].items():
        if sha_file(fc / name) != expected: raise ValueError("pinned source metadata changed")
    if before:
        free = shutil.disk_usage(existing_parent(Path(plan["output"]).parent)).free
        if free < plan["resources"]["required_free_bytes"]: raise ValueError("free space fell below prepared archive bound")
    return plan


def prepare(report, tree, directory, repo, fc, elan):
    if not report["ready"]: raise ValueError("checkpoint is blocked; no capture plan prepared")
    directory = directory.resolve()
    if directory.exists(): raise ValueError("choose a new empty plan directory")
    if any(inside(directory, Path(root)) for root in report["roots"]): raise ValueError("plan directory must be outside source roots")
    directory.mkdir(parents=True)
    manifest = directory / "SOURCE-MANIFEST.json"
    manifest.write_bytes(serialized(tree["entries"]))
    plan = {**report, "mode": "prepared_not_captured", "repository": str(repo.resolve()),
            "fc": str(fc.resolve()), "elan": str(elan.resolve()),
            "source_manifest_sha256": sha_file(manifest), "checkpoint_tool_sha256": sha_file(Path(__file__))}
    metadata = directory / "CHECKPOINT.json"
    metadata.write_text(json.dumps(plan, ensure_ascii=False, indent=2) + "\n")
    (directory / "CHECKPOINT.json.sha256").write_text(sha_file(metadata) + "  CHECKPOINT.json\n")
    output = Path(report["output"])
    partial = output.with_name(output.name + ".partial")
    command = [report["programs"]["tar"], "--format=pax", "--create", "--file=-"]
    for root in report["roots"]:
        source = Path(root)
        command += ["-C", str(source.parent), "--add-file=" + source.name]
    command += ["-C", str(directory), "--add-file=CHECKPOINT.json", "--add-file=SOURCE-MANIFEST.json"]
    compress = compression_command(report["programs"]["zstd"], partial, report["resources"].get("archive_cap_bytes"))
    checker = [sys.executable, str(Path(__file__).resolve()), "--verify-plan", str(metadata)]
    lock_key = hashlib.sha256(str(fc.resolve()).encode()).hexdigest()[:24]
    locks = Path(__file__).resolve().parent / ".locks"
    lock_path = locks / ("fc-" + lock_key + ".lock")
    finalize = [sys.executable, "-c", "import os,sys; os.link(sys.argv[1],sys.argv[2]); os.unlink(sys.argv[1])", str(partial), str(output)]
    lines = ["#!/usr/bin/env bash", "set -euo pipefail", "# Prepared recipe only; execute after the source warm is quiescent.",
             shlex.join(["mkdir", "-p", str(locks), str(output.parent)]), "exec 9>" + shlex.quote(str(lock_path)),
             shlex.join([report["programs"]["flock"], "-n", "9"]),
             "test ! -e " + shlex.quote(str(output)), "test ! -e " + shlex.quote(str(partial)),
             shlex.join(checker + ["--before-capture"]), shlex.join(command) + " | " + shlex.join(compress),
             shlex.join(checker), shlex.join(finalize),
             shlex.join([report["programs"]["sha256sum"], "--", str(output)]) + " > " + shlex.quote(str(output) + ".sha256"),
             "# A failed run leaves only .partial, never a completed checkpoint. Inspect before removing it."]
    recipe = directory / "capture.sh"
    recipe.write_text("\n".join(lines) + "\n")
    return {"prepared": str(directory), "capture_started": False, "recipe": str(recipe), "metadata_sha256": sha_file(metadata)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path("/workspace/open-math-agents"))
    parser.add_argument("--fc", type=Path)
    parser.add_argument("--elan-home", type=Path, default=Path(os.environ.get("ELAN_HOME", str(Path.home() / ".elan"))))
    parser.add_argument("--download-cache", type=Path, default=Path.home() / ".cache/mathlib")
    parser.add_argument("--output", type=Path, default=Path("/workspace/checkpoints/lean-cache.tar.zst"))
    parser.add_argument("--reserve-gib", type=float, default=2)
    parser.add_argument("--max-archive-gib", type=float, help="optional hard compressed-output cap; cap+reserve must fit, success below the cap is not guaranteed")
    parser.add_argument("--prepare-dir", type=Path, help="explicitly write metadata and guarded recipe only; never executes it")
    parser.add_argument("--verify-plan", type=Path)
    parser.add_argument("--before-capture", action="store_true", help="also recheck prepared free-space bound")
    args = parser.parse_args()
    try:
        if args.verify_plan:
            plan = verify_plan(args.verify_plan.resolve(), args.before_capture)
            print(json.dumps({"verified": True, "upstream_commit": plan["upstream_commit"], "capture_started": False}))
            return 0
        if not math.isfinite(args.reserve_gib) or args.reserve_gib < 1: raise ValueError("reserve must be finite and at least 1 GiB")
        cap = None
        if args.max_archive_gib is not None:
            if not math.isfinite(args.max_archive_gib) or args.max_archive_gib <= 0:
                raise ValueError("max archive size must be finite and positive")
            cap = int(args.max_archive_gib * GIB)
            if cap <= 0: raise ValueError("max archive size must be at least one byte")
        fc = (args.fc or args.repo / ".oma/formal-conjectures").resolve()
        report, tree = inspect(args.repo, fc, args.elan_home, args.download_cache, args.output, int(args.reserve_gib * GIB), cap)
        if args.prepare_dir: report["prepared_plan"] = prepare(report, tree, args.prepare_dir, args.repo, fc, args.elan_home)
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return 0 if report["ready"] else 2
    except (OSError, ValueError, KeyError) as error:
        print(json.dumps({"ready": False, "error_type": type(error).__name__, "reason": str(error), "capture_started": False}))
        return 2


if __name__ == "__main__": raise SystemExit(main())
