#!/usr/bin/env python3
"""Package curated public workbench sources; default is a read-only plan.

Run only after the publisher has finished changing the four source directories.
The cache checkpoint, live state, binaries and credentials are never included.
No Git, network, Lean, Lake, build or checkpoint commands are run here.
"""

from __future__ import annotations

import argparse
from collections import Counter
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import stat
import sys
import tempfile
import zipfile


SOURCE_DIRS = ("research-infra", "checked_helpers", "research_notes", "experiments")
MANIFEST = "research-infra/source-manifest.json"
ZIP_PREFIX = "lean-workbench/"
EXCLUDED_COMPONENTS = frozenset({
    "state", "runs", "snapshots", ".locks", "__pycache__", ".git",
    ".pytest_cache", ".mypy_cache", ".venv", "venv", "node_modules",
    ".oma", ".elan", ".lake", ".cache", "checkpoints", "build", "dist", "target",
})
SOURCE_SUFFIXES = frozenset({
    ".py", ".lean", ".txt", ".md", ".rst", ".json", ".jsonl", ".ndjson",
    ".c", ".h", ".cpp", ".cc", ".hpp", ".rs", ".sh", ".bash",
    ".toml", ".yaml", ".yml", ".csv", ".tsv", ".sql", ".html", ".css",
    ".js", ".ts", ".tsx", ".jsx", ".xml", ".ini", ".cfg",
})
SOURCE_NAMES = frozenset({
    ".gitignore", ".gitattributes", "readme", "license", "copying", "makefile",
    "lean-toolchain",
})
SECRET_NAMES = frozenset({
    "credentials", "credentials.json", "secrets", "secrets.json",
    "id_rsa", "id_ed25519", "id_ecdsa", "id_dsa", ".netrc", ".npmrc",
})
CHUNK = 1024 * 1024


class PackageError(RuntimeError):
    pass


def safe_name(name: str) -> None:
    path = PurePosixPath(name)
    if (path.is_absolute() or ".." in path.parts or "\\" in name
            or any(ord(char) < 32 or ord(char) == 127 for char in name)):
        raise PackageError(f"Unsafe source path: {name!r}")


def exclusion(name: str, *, is_dir: bool) -> str | None:
    parts = PurePosixPath(name).parts
    lowered = [part.casefold() for part in parts]
    if any(part in EXCLUDED_COMPONENTS for part in lowered):
        return "excluded directory"
    basename = lowered[-1]
    if basename.startswith(".env") or basename in SECRET_NAMES:
        return "credential filename"
    if Path(basename).suffix in {".pem", ".key", ".p12", ".pfx"}:
        return "credential extension"
    if name == MANIFEST:
        return "regenerated manifest"
    if not is_dir and basename not in SOURCE_NAMES and Path(basename).suffix not in SOURCE_SUFFIXES:
        return "non-source extension"
    return None


def fingerprint(info: os.stat_result) -> tuple[int, ...]:
    return (info.st_dev, info.st_ino, info.st_mode, info.st_size,
            info.st_mtime_ns, info.st_ctime_ns)


def collect(root: Path) -> tuple[dict[str, tuple[int, ...]], dict[str, int]]:
    records: dict[str, tuple[int, ...]] = {}
    skipped: Counter[str] = Counter()

    def walk(directory: Path) -> None:
        with os.scandir(directory) as entries:
            ordered = sorted(entries, key=lambda item: item.name)
        for entry in ordered:
            path = Path(entry.path)
            relative = path.relative_to(root).as_posix()
            safe_name(relative)
            info = entry.stat(follow_symlinks=False)
            reason = exclusion(relative, is_dir=stat.S_ISDIR(info.st_mode))
            if reason:
                skipped[reason] += 1
                continue
            if stat.S_ISLNK(info.st_mode):
                raise PackageError(f"Refusing source symlink: {relative}")
            if stat.S_ISDIR(info.st_mode):
                walk(path)
            elif stat.S_ISREG(info.st_mode):
                records[relative] = fingerprint(info)
            else:
                raise PackageError(f"Refusing non-regular source: {relative}")

    for name in SOURCE_DIRS:
        path = root / name
        if not path.is_dir() or path.is_symlink():
            raise PackageError(f"Missing or symlinked source directory: {name}")
        walk(path)
    return dict(sorted(records.items())), dict(sorted(skipped.items()))


@contextmanager
def source_file(root: Path, name: str, expected: tuple[int, ...]):
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    descriptor = os.open(root / name, flags)
    try:
        with os.fdopen(descriptor, "rb") as handle:
            descriptor = -1
            if fingerprint(os.fstat(handle.fileno())) != expected:
                raise PackageError(f"Source changed before read: {name}")
            yield handle
            if (fingerprint(os.fstat(handle.fileno())) != expected
                    or fingerprint((root / name).lstat()) != expected):
                raise PackageError(f"Source changed during read: {name}")
    finally:
        if descriptor >= 0:
            os.close(descriptor)


def hash_stream(handle) -> str:
    digest = hashlib.sha256()
    while chunk := handle.read(CHUNK):
        digest.update(chunk)
    return digest.hexdigest()


def hashes(root: Path, records: dict[str, tuple[int, ...]]) -> dict[str, str]:
    result = {}
    for name, expected in records.items():
        with source_file(root, name, expected) as handle:
            digest = hashlib.sha256()
            while chunk := handle.read(CHUNK):
                if b"\x00" in chunk:
                    raise PackageError(f"Binary/NUL content in source file: {name}")
                digest.update(chunk)
            result[name] = digest.hexdigest()
    return result


def json_bytes(value) -> bytes:
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode("utf-8")


def zip_info(name: str, executable: bool = False) -> zipfile.ZipInfo:
    info = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
    info.create_system = 3
    info.external_attr = (stat.S_IFREG | (0o755 if executable else 0o644)) << 16
    info.compress_type = zipfile.ZIP_DEFLATED
    return info


def create_zip(destination: Path, root: Path, records: dict[str, tuple[int, ...]],
               manifest: dict[str, str], manifest_bytes: bytes) -> None:
    with zipfile.ZipFile(destination, "w", compression=zipfile.ZIP_DEFLATED,
                         compresslevel=6, allowZip64=True) as archive:
        for name in sorted((*records, MANIFEST)):
            if name == MANIFEST:
                archive.writestr(zip_info(ZIP_PREFIX + name), manifest_bytes)
                continue
            expected = records[name]
            digest = hashlib.sha256()
            with source_file(root, name, expected) as source:
                with archive.open(zip_info(ZIP_PREFIX + name, bool(expected[2] & 0o111)), "w",
                                  force_zip64=True) as target:
                    while chunk := source.read(CHUNK):
                        digest.update(chunk)
                        target.write(chunk)
            if digest.hexdigest() != manifest[name]:
                raise PackageError(f"Source content changed while packaging: {name}")
    with destination.open("rb") as handle:
        os.fsync(handle.fileno())


def validate_zip(path: Path, manifest: dict[str, str], manifest_bytes: bytes) -> None:
    expected = {ZIP_PREFIX + name: digest for name, digest in manifest.items()}
    expected[ZIP_PREFIX + MANIFEST] = hashlib.sha256(manifest_bytes).hexdigest()
    with zipfile.ZipFile(path) as archive:
        names = archive.namelist()
        if len(names) != len(set(names)) or set(names) != set(expected):
            raise PackageError("Archive membership differs from sanitized manifest")
        bad_member = archive.testzip()
        if bad_member is not None:
            raise PackageError(f"Archive CRC failed: {bad_member}")
        for name in names:
            safe_name(name)
            with archive.open(name) as handle:
                actual = hash_stream(handle)
            if actual != expected[name]:
                raise PackageError(f"Archive member SHA256 failed: {name}")
        if json.loads(archive.read(ZIP_PREFIX + MANIFEST)) != manifest:
            raise PackageError("Archive manifest content differs from source hashes")


def same_inventory(root: Path, expected: dict[str, tuple[int, ...]]) -> None:
    current, _ = collect(root)
    if current != expected:
        changed = sorted(set(current) ^ set(expected))
        changed.extend(name for name in expected.keys() & current.keys()
                       if expected[name] != current[name])
        raise PackageError(f"Source tree changed; finish publishing and retry: {changed[:8]}")


def stage_bytes(parent: Path, prefix: str, payload: bytes) -> Path:
    descriptor, name = tempfile.mkstemp(prefix=prefix, dir=parent)
    path = Path(name)
    try:
        with os.fdopen(descriptor, "wb") as handle:
            handle.write(payload)
            handle.flush()
            os.fsync(handle.fileno())
        os.chmod(path, 0o644)
        return path
    except BaseException:
        path.unlink(missing_ok=True)
        raise


def fsync_directory(path: Path) -> None:
    descriptor = os.open(path, os.O_RDONLY | getattr(os, "O_DIRECTORY", 0))
    try:
        os.fsync(descriptor)
    finally:
        os.close(descriptor)


def package(root: Path, output: Path, *, run: bool) -> dict:
    records, skipped = collect(root)
    if not records:
        raise PackageError("No source files selected")
    # Resolve the parent separately so a symlinked destination itself is still
    # refused; this also prevents ../ or parent symlinks bypassing containment.
    output = output.expanduser().absolute()
    output = output.parent.resolve(strict=True) / output.name
    safe_name(output.name)
    if output.suffix.casefold() != ".zip":
        raise PackageError("Archive output must have a .zip suffix")
    if any(output.is_relative_to(root / part) for part in SOURCE_DIRS):
        raise PackageError("Archive output must be outside the packaged source directories")
    for destination in (output, output.with_name(output.name + ".sha256")):
        if destination.is_symlink() or (destination.exists() and not destination.is_file()):
            raise PackageError("Refusing symlinked or non-regular archive/checksum output")
    manifest_path = root / MANIFEST
    if manifest_path.is_symlink():
        raise PackageError("Refusing symlinked source manifest")
    result = {
        "mode": "package" if run else "read_only_plan",
        "root": str(root), "output": str(output), "manifest": str(manifest_path),
        "zip_prefix": ZIP_PREFIX,
        "source_files": len(records), "archive_members": len(records) + 1,
        "source_bytes": sum(record[3] for record in records.values()),
        "fixture_files": sum("fixtures" in PurePosixPath(name).parts for name in records),
        "excluded": skipped,
        "manifest_self_hash": False,
        "cache_checkpoint_included": False,
    }
    if not run:
        result["next"] = "Run with --run only after all source publications are complete."
        return result
    if not output.parent.is_dir():
        raise PackageError("Archive parent directory must already exist")
    manifest = hashes(root, records)
    manifest_bytes = json_bytes(manifest)
    same_inventory(root, records)
    staged: list[Path] = []
    descriptor, temporary_name = tempfile.mkstemp(prefix=output.name + ".partial-", dir=output.parent)
    os.close(descriptor)
    archive_path = Path(temporary_name)
    staged.append(archive_path)
    try:
        create_zip(archive_path, root, records, manifest, manifest_bytes)
        validate_zip(archive_path, manifest, manifest_bytes)
        with archive_path.open("rb") as handle:
            archive_hash = hash_stream(handle)
        manifest_temp = stage_bytes(manifest_path.parent, ".source-manifest-", manifest_bytes)
        staged.append(manifest_temp)
        checksum_path = output.with_name(output.name + ".sha256")
        checksum_temp = stage_bytes(output.parent, ".archive-sha256-",
                                    f"{archive_hash}  {output.name}\n".encode("utf-8"))
        staged.append(checksum_temp)
        same_inventory(root, records)
        # Each publication is atomic. The ZIP embeds its own validated manifest;
        # an interrupted multi-file publication must be rerun before committing.
        os.chmod(archive_path, 0o644)
        os.replace(manifest_temp, manifest_path)
        os.replace(archive_path, output)
        os.replace(checksum_temp, checksum_path)
        fsync_directory(manifest_path.parent)
        fsync_directory(output.parent)
        result.update({
            "archive_bytes": output.stat().st_size,
            "archive_sha256": archive_hash,
            "manifest_sha256": hashlib.sha256(manifest_bytes).hexdigest(),
            "checksum_file": str(checksum_path),
            "zip_testzip": "passed", "every_member_sha256": "passed",
            "source_inventory_unchanged": True,
        })
        return result
    finally:
        for path in staged:
            path.unlink(missing_ok=True)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path("/workspace/lean-workbench-public"))
    parser.add_argument("--output", type=Path, default=Path("/workspace/math-attack-infra-kit.zip"))
    parser.add_argument("--run", action="store_true", help="Publish validated manifest, ZIP and checksum")
    arguments = parser.parse_args()
    try:
        root = arguments.root.resolve(strict=True)
        if not root.is_dir():
            raise PackageError("Source root is not a directory")
        result = package(root, arguments.output, run=arguments.run)
    except (OSError, ValueError, PackageError, zipfile.BadZipFile) as error:
        print(json.dumps({"error": str(error), "completed": False,
                          "publication_may_be_partial": arguments.run}), file=sys.stderr)
        return 2
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
