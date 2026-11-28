import contextlib
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import urllib.error

import bootstrap


class BootstrapTests(unittest.TestCase):
    def ready(self, **updates):
        return {"blockers": [], "active_writers": [], "toolchain_bin": "/installed/pinned/bin",
                "cache": {"status": "not_probed"}, **updates}

    def invoke(self, args, report, fresh=None, cache=None):
        output = io.StringIO()
        reports = [report, fresh or report]
        with patch("bootstrap.inspect_environment", side_effect=reports), \
             patch("bootstrap.probe_cache", return_value=cache or {"status": "connection_blocked", "error": "Tunnel connection failed: 403 Forbidden"}) as probe, \
             patch("bootstrap.checker_lock", return_value=contextlib.nullcontext()), \
             patch("bootstrap.run_logged", return_value=(0, False)) as runner, \
             contextlib.redirect_stdout(output):
            rc = bootstrap.main(args)
        return rc, json.loads(output.getvalue()), probe, runner

    def test_status_does_not_probe_or_build_even_with_source_plan(self):
        rc, report, probe, runner = self.invoke(["--source-build", "Mathlib"], self.ready())
        self.assertEqual(rc, 0)
        self.assertEqual(report["status"], "status_only")
        probe.assert_not_called(); runner.assert_not_called()

    def test_busy_checkout_blocks_run_before_network_or_build(self):
        with tempfile.TemporaryDirectory(dir=Path(__file__).parent) as folder:
            rc, report, probe, runner = self.invoke(
                ["--run", "--source-build", "Mathlib", "--runs-root", folder],
                self.ready(active_writers=[{"pid": 123, "program": "lake"}]))
            self.assertEqual(rc, 2)
            self.assertEqual(report["status"], "blocked")
            probe.assert_not_called(); runner.assert_not_called()

    def test_no_implicit_source_fallback_after_proxy_denial(self):
        with tempfile.TemporaryDirectory(dir=Path(__file__).parent) as folder:
            rc, report, probe, runner = self.invoke(["--run", "--runs-root", folder], self.ready())
            self.assertEqual(rc, 2)
            self.assertEqual(report["cache"]["status"], "connection_blocked")
            self.assertIn("cache_artifacts_not_verified", report["plan_reason"])
            self.assertEqual(probe.call_count, 1)
            runner.assert_not_called()

    def test_explicit_source_fallback_uses_raw_pinned_lake_once(self):
        with tempfile.TemporaryDirectory(dir=Path(__file__).parent) as folder:
            with patch.dict(os.environ, {"TEST_PRIVATE_SECRET": "do-not-log-me"}):
                rc, report, probe, runner = self.invoke(
                    ["--run", "--source-build", "Mathlib", "--source-build", "FormalConjecturesUtil", "--runs-root", folder], self.ready())
            self.assertEqual(rc, 0)
            self.assertEqual(runner.call_count, 1)
            self.assertEqual(runner.call_args.args[0], ["/installed/pinned/bin/lake", "build", "Mathlib", "FormalConjecturesUtil"])
            self.assertNotIn("do-not-log-me", json.dumps(report))
            self.assertTrue((Path(report["run_directory"]) / "prewarm.json").is_file())

    def test_new_external_writer_after_lock_prevents_build(self):
        with tempfile.TemporaryDirectory(dir=Path(__file__).parent) as folder:
            rc, report, _, runner = self.invoke(["--run", "--source-build", "Mathlib", "--runs-root", folder],
                                              self.ready(), self.ready(active_writers=[{"pid": 5, "program": "lean"}]))
            self.assertEqual(rc, 2)
            self.assertEqual(report["plan_reason"], "checkout_changed_or_external_writers_after_lock")
            runner.assert_not_called()

    def test_verified_artifact_enables_one_unmodified_cache_command(self):
        with tempfile.TemporaryDirectory(dir=Path(__file__).parent) as folder:
            rc, report, probe, runner = self.invoke(
                ["--run", "--cache-artifact-url", bootstrap.DEFAULT_CACHE_ENDPOINT + "/known.ltar", "--runs-root", folder],
                self.ready(), cache={"status": "verified", "http_status": 200})
            self.assertEqual(rc, 0)
            self.assertEqual(runner.call_count, 1)
            self.assertEqual(runner.call_args.args[0], ["/installed/pinned/bin/lake", "exe", "cache", "get"])
            self.assertTrue(probe.call_args.kwargs["artifact"])

    def test_probe_preserves_proxy_denial_and_never_retries(self):
        with patch("bootstrap.urllib.request.urlopen", side_effect=urllib.error.URLError("Tunnel connection failed: 403 Forbidden")) as fetch:
            report = bootstrap.probe_cache(bootstrap.DEFAULT_CACHE_ENDPOINT)
        self.assertEqual(report["status"], "connection_blocked")
        self.assertEqual(fetch.call_count, 1)
        with self.assertRaises(ValueError):
            bootstrap.probe_cache(bootstrap.DEFAULT_CACHE_ENDPOINT + "?token=hidden", artifact=True)

    def test_endpoint_denial_is_not_proof_artifact_is_missing(self):
        error = urllib.error.HTTPError(bootstrap.DEFAULT_CACHE_ENDPOINT, 403, "Forbidden", {}, None)
        with patch("bootstrap.urllib.request.urlopen", side_effect=error):
            report = bootstrap.probe_cache(bootstrap.DEFAULT_CACHE_ENDPOINT)
        self.assertEqual(report["status"], "endpoint_artifacts_unverified")
        args = type("Args", (), {"source_build": [], "full_source_build": False})()
        self.assertIsNone(bootstrap.choose_command(self.ready(cache=report), args)[0])

    def test_readiness_rejects_original_pin_mismatch_without_installing(self):
        with tempfile.TemporaryDirectory(dir=Path(__file__).parent) as folder:
            root = Path(folder); repo = root / "repo"; fc = root / "fc"; elan = root / "elan"
            (repo / "data").mkdir(parents=True); fc.mkdir()
            (repo / "data/catalog.json").write_text(json.dumps({"meta": {"upstreamCommit": "wrong"}}))
            (fc / "lean-toolchain").write_text(bootstrap.EXPECTED_TOOLCHAIN)
            (fc / "lake-manifest.json").write_text(json.dumps({"packages": []}))
            with patch("bootstrap.git_head", return_value=bootstrap.EXPECTED_FC_COMMIT), \
                 patch("bootstrap.active_writers", return_value=[]), \
                 patch("bootstrap.installed_lean_version") as version:
                report = bootstrap.inspect_environment(repo, fc, elan)
            self.assertTrue(any("catalog upstream" in message for message in report["blockers"]))
            self.assertTrue(any("not installed" in message for message in report["blockers"]))
            version.assert_not_called()

    def test_writer_detection_does_not_log_command_arguments(self):
        with tempfile.TemporaryDirectory(dir=Path(__file__).parent) as folder:
            root = Path(folder); fc = root / "fc"; fc.mkdir(); proc = root / "proc"; proc.mkdir()
            pid = proc / "12345"; pid.mkdir()
            (pid / "cmdline").write_bytes(b"/pinned/bin/lake\0build\0private-value\0")
            (pid / "cwd").symlink_to(fc, target_is_directory=True)
            found = bootstrap.active_writers(fc, proc)
            self.assertEqual(found, [{"pid": 12345, "program": "lake"}])
            self.assertNotIn("private-value", json.dumps(found))


if __name__ == "__main__": unittest.main()
