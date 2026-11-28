"""Checkpoint planning guards only: no test creates an archive or starts builds."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from checkpoint import GIB, inspect, inventory, prepare, resource_bound, sha_file, verify_plan


class CheckpointTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent)
        self.root = Path(self.temp.name)
        self.repo = self.root / "repo"; self.repo.mkdir()
        self.fc = self.root / "formal-conjectures"; self.fc.mkdir()
        self.elan = self.root / ".elan"; self.elan.mkdir()
        for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            (self.fc / name).write_text(name + " exact pinned contents\n")
        self.cache = self.root / "download-cache"; self.cache.mkdir()
        self.output = self.root / "checkpoints/cache.tar.zst"
        self.environment = {"blockers": [], "active_writers": [], "actual_upstream_commit": "pinned-commit",
                            "actual_toolchain": "pinned-toolchain", "dependencies": []}
        self.probe = patch("checkpoint.inspect_environment", return_value=self.environment).start()
        patch("checkpoint.shutil.which", side_effect=lambda name: "/usr/bin/" + name).start()
    def tearDown(self):
        patch.stopall(); self.temp.cleanup()
    def report(self):
        return inspect(self.repo, self.fc, self.elan, self.cache, self.output)
    def prepared(self):
        report, tree = self.report()
        folder = self.root / "prepared plan"
        prepare(report, tree, folder, self.repo, self.fc, self.elan)
        return folder

    def test_inventory_preserves_hidden_dependency_builds_and_hardlinks(self):
        library = self.fc / ".lake/packages/mathlib/.lake/build/lib/lean"
        library.mkdir(parents=True)
        (library / "Example.olean").write_bytes(b"lean")
        (self.elan / "lean").write_bytes(b"binary")
        (self.elan / "lake").hardlink_to(self.elan / "lean")
        tree = inventory([self.fc, self.elan])
        self.assertIn("formal-conjectures/.lake/packages/mathlib/.lake/build/lib/lean/Example.olean", [row["path"] for row in tree["entries"]])
        expected = sum((self.fc / name).stat().st_size for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")) + 4 + 6
        self.assertEqual(tree["payload_bytes"], expected)

    def test_active_writers_refuse_preparation_without_any_archive(self):
        self.environment["active_writers"] = [{"pid": 71023, "program": "lake"}]
        report, tree = self.report()
        self.assertFalse(report["ready"])
        folder = self.root / "blocked-plan"
        with self.assertRaisesRegex(ValueError, "blocked"):
            prepare(report, tree, folder, self.repo, self.fc, self.elan)
        self.assertFalse(folder.exists())
        self.assertFalse(self.output.exists())

    def test_conservative_space_budget_never_assumes_compression(self):
        tree = {"payload_bytes": 20 * GIB, "entry_count": 100, "entries": []}
        value = resource_bound(tree, 16 * GIB, 2 * GIB)
        self.assertFalse(value["space_ok"])
        self.assertFalse(value["compression_ratio_assumed"])
        self.assertGreater(value["required_free_bytes"], 22 * GIB)

    def test_prepared_metadata_and_recipe_are_guarded_but_not_executed(self):
        folder = self.prepared()
        plan = json.loads((folder / "CHECKPOINT.json").read_text())
        self.assertEqual(plan["source_manifest_sha256"], sha_file(folder / "SOURCE-MANIFEST.json"))
        self.assertEqual(plan["pinned_file_sha256"]["lake-manifest.json"], sha_file(self.fc / "lake-manifest.json"))
        recipe = (folder / "capture.sh").read_text()
        self.assertIn("set -euo pipefail", recipe)
        self.assertLess(recipe.index("--before-capture"), recipe.index("--create"))
        self.assertLess(recipe.rindex("--verify-plan"), recipe.index("os.link"))
        self.assertIn("--add-file=formal-conjectures", recipe)
        self.assertIn("--add-file=.elan", recipe)
        self.assertFalse(self.output.exists())

    def test_changed_inventory_prevents_finalizing_partial_archive(self):
        folder = self.prepared()
        verify_plan(folder / "CHECKPOINT.json")
        (self.fc / "new-build-output.olean").write_text("changed after archive began")
        with self.assertRaisesRegex(ValueError, "inventory changed"):
            verify_plan(folder / "CHECKPOINT.json")

    def test_output_inside_source_is_blocked(self):
        self.output = self.fc / "recursive-cache.tar.zst"
        report, _ = self.report()
        self.assertFalse(report["ready"])
        self.assertTrue(any("outside" in reason for reason in report["blockers"]))

    def test_external_dependency_symlink_blocks_incomplete_checkpoint(self):
        outside = self.root / "external-mathlib"; outside.mkdir()
        packages = self.fc / ".lake/packages"; packages.mkdir(parents=True)
        (packages / "mathlib").symlink_to(outside, target_is_directory=True)
        report, _ = self.report()
        self.assertFalse(report["ready"])
        self.assertTrue(report["inventory"]["external_symlinks"])


if __name__ == "__main__": unittest.main()
