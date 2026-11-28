#!/usr/bin/env python3
"""Small behavioral tests for checker job isolation and failed-audit handling."""

import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest


ROOT = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("check_proof", ROOT / "check_proof.py")
checker = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(checker)


class AuditParserTests(unittest.TestCase):
    def test_axiomless_and_primed_names(self):
        self.assertEqual(
            checker.audit_reports("'Foo.good\'' does not depend on any axioms\n", ["Foo.good'"]),
            {"Foo.good'": []},
        )

    def test_reject_sorry_and_missing_or_duplicate_report(self):
        with self.assertRaisesRegex(ValueError, "forbidden axioms: sorryAx"):
            checker.audit_reports("'bad' depends on axioms: [sorryAx]\n", ["bad"])
        with self.assertRaisesRegex(ValueError, "report mismatch"):
            checker.audit_reports("", ["good"])
        with self.assertRaisesRegex(ValueError, "report mismatch"):
            checker.audit_reports("'good' does not depend on any axioms\n" * 2, ["good"])


class CommandTests(unittest.TestCase):
    def test_checkout_lock_wait_obeys_timeout(self):
        with tempfile.TemporaryDirectory(prefix="checker-test-", dir=ROOT) as tmp:
            folder = Path(tmp)
            source = folder / "good.lean"
            source.write_text("theorem good : True := by trivial\n")
            fc = folder / "fake-fc"
            with checker.checker_lock(fc, time.monotonic() + 5):
                started = time.monotonic()
                result = subprocess.run(
                    [sys.executable, str(ROOT / "check_proof.py"), "--fc", str(fc),
                     "--timeout", "1", "--runs-root", str(folder / "runs"),
                     "helper", str(source), "-d", "good"],
                    capture_output=True, text=True, check=False, timeout=4,
                )
                elapsed = time.monotonic() - started
            self.assertEqual(result.returncode, 2)
            self.assertIn("checkout checker lock", json.loads(result.stdout)["reason"])
            self.assertLess(elapsed, 3)

    def test_pin_mismatch_never_runs_checker(self):
        with tempfile.TemporaryDirectory(prefix="checker-test-", dir=ROOT) as tmp:
            folder = Path(tmp)
            repo = folder / "repo"
            (repo / "proofs").mkdir(parents=True)
            (repo / "data").mkdir()
            (repo / "tools").mkdir()
            (repo / "proofs/target.lean").write_text("theorem target : True := by trivial\n")
            (repo / "data/catalog.json").write_text(json.dumps({"meta": {"upstreamCommit": "0" * 40}}))
            (repo / "tools/check.sh").write_text("#!/bin/sh\ntouch checker-was-run\nexit 1\n")
            result = subprocess.run(
                [sys.executable, str(ROOT / "check_proof.py"), "--repo", str(repo),
                 "--fc", "/workspace/open-math-agents/.oma/formal-conjectures",
                 "--runs-root", str(folder / "runs"), "proof", "proofs/target.lean"],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(result.returncode, 2, result.stderr)
            data = json.loads(result.stdout)
            self.assertEqual(data["verdict"], "fault")
            self.assertIn("pin mismatch", data["reason"])
            self.assertFalse((repo / "checker-was-run").exists())
            self.assertTrue((Path(data["run"]) / "source.lean").is_file())

    def test_helper_rejects_sorry(self):
        with tempfile.TemporaryDirectory(prefix="checker-test-", dir=ROOT) as tmp:
            folder = Path(tmp)
            source = folder / "bad.lean"
            source.write_text("theorem intentionally_bad : False := by sorry\n")
            result = subprocess.run(
                [sys.executable, str(ROOT / "check_proof.py"), "--runs-root", str(folder / "runs"),
                 "helper", str(source), "-d", "intentionally_bad"],
                capture_output=True, text=True, check=False,
            )
            self.assertNotEqual(result.returncode, 0)
            data = json.loads(result.stdout)
            self.assertIn("sorryAx", data["reason"])
            self.assertNotEqual(data["verdict"], "helpers_verified")


if __name__ == "__main__":
    unittest.main()
