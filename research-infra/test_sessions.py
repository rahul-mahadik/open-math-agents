"""Bounded-session safety and durable journal tests; no live HTTP."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import tempfile
import time
import unittest
from unittest.mock import patch
import urllib.error

from attempt_ledger import Ledger
from lease_supervisor import Supervisor, bounds_reason, interpret_response, main, post_heartbeat, session_lock, redact


class FakeClock:
    def __init__(self, value=100): self.value = value
    def now(self): return self.value
    def monotonic(self): return self.value
    def sleep(self, value): self.value += value


class SessionTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent)
        self.root = Path(self.tmp.name)
        self.ledger = Ledger(self.root / "ledger.sqlite3")
        self.activity = self.root / "activity.txt"
        self.activity.write_text("working")
        os.utime(self.activity, (100, 100))
        self.emitted = []

    def tearDown(self): self.tmp.cleanup()

    def make(self, token="private-lease-one", **options):
        source = self.root / ("lease-" + str(len(list(self.root.glob("lease-*.txt")))) + ".txt")
        source.write_text(token)
        config = dict(problem="P", lease_file=source, activity_file=self.activity,
                      max_runtime=120, max_idle=120, interval=30,
                      state_dir=self.root / "sessions", ledger=self.ledger,
                      clock=FakeClock(), emit=self.emitted.append)
        config.update(options)
        return Supervisor(**config)

    def test_settled_stops_after_one_post(self):
        calls = []
        worker = self.make(transport=lambda *args: (calls.append(args) or (410, {"status": "settled"}, None)))
        result = worker.run()
        self.assertEqual(result["reason"], "settled")
        self.assertEqual(len(calls), 1)
        self.assertEqual(worker.clock.now(), 100)

    def test_expiry_is_restorable_and_notes_cursor_persists(self):
        responses = [(410, {"status": "expired", "last_note": 5}, None),
                     (200, {"role": "lead", "last_note": 7, "notes": [{"note": "checked lemma"}]}, None),
                     (410, {"status": "settled"}, None)]
        cursors = []
        def transport(token, problem, cursor, timeout):
            cursors.append(cursor)
            return responses.pop(0)
        worker = self.make(transport=transport)
        self.assertEqual(worker.run()["reason"], "settled")
        self.assertEqual(cursors, [0, 5, 7])
        self.assertTrue(worker.state["restored_from_expiry"])
        self.assertTrue(any(event.get("data", {}).get("notes") for event in self.emitted))

    def test_runtime_and_idle_bounds_stop_without_extra_post(self):
        for runtime, idle, expected in [(60, 60, "max_runtime"), (120, 20, "max_idle")]:
            with self.subTest(expected=expected):
                calls = []
                worker = self.make(token="bound-" + expected, max_runtime=runtime, max_idle=idle,
                                   interval=420, transport=lambda *args: (calls.append(args) or (200, {}, None)))
                self.assertEqual(worker.run()["reason"], expected)
                self.assertEqual(len(calls), 1)

    def test_lease_file_removed_or_changed_stops(self):
        worker = self.make()
        def changed(*args):
            worker.lease_file.write_text("a-new-private-lease")
            return 200, {}, None
        worker.transport = changed
        self.assertEqual(worker.run()["reason"], "lease_file_changed")

    def test_same_lease_restart_does_not_revive_settled_lease(self):
        worker = self.make(transport=lambda *args: (410, {"status": "settled"}, None))
        worker.run()
        worker.restart = True
        worker.transport = lambda *args: self.fail("ended lease was posted")
        self.assertEqual(worker.run()["reason"], "lease_already_ended")

    def test_ttl_requires_explicit_restart(self):
        worker = self.make(max_runtime=30, max_idle=30, transport=lambda *args: (200, {}, None))
        self.assertEqual(worker.run()["reason"], "max_runtime")
        worker.transport = lambda *args: self.fail("TTL was silently reset")
        self.assertEqual(worker.run()["reason"], "explicit_restart_required")

    def test_resume_active_session_cannot_extend_original_ttl(self):
        worker = self.make(transport=lambda *args: self.fail("expired active state posted a beat"))
        token = worker.lease_file.read_text()
        import hashlib
        key = hashlib.sha256(token.encode()).hexdigest()
        worker.state_dir.mkdir()
        (worker.state_dir / (key + ".json")).write_text(json.dumps({
            "lease_key": key, "problem_id": "P", "status": "active", "deadline_epoch": 99,
            "max_idle_seconds": 120, "heartbeat_count": 1, "notes_cursor": 0}))
        self.assertEqual(worker.run()["reason"], "max_runtime")

    def test_duplicate_lease_session_is_rejected(self):
        worker = self.make(transport=lambda *args: self.fail("duplicate lease posted a beat"))
        import hashlib
        key = hashlib.sha256(worker.lease_file.read_bytes()).hexdigest()
        with session_lock(worker.state_dir / (key + ".lock")):
            with self.assertRaisesRegex(ValueError, "another supervisor"):
                worker.run()

    def test_concurrent_leases_keep_separate_states_and_redact_credentials(self):
        from lease_supervisor import Clock
        os.utime(self.activity, None)
        tokens = ["sensitive-lease-alpha", "sensitive-lease-beta"]
        workers = []
        for index, token in enumerate(tokens):
            worker = self.make(token=token, problem="P" + str(index), clock=Clock(), transport=lambda *args: (410, {"status": "settled", "notes": [{"note": args[0]}]}, None))
            workers.append(worker)
        with ThreadPoolExecutor(max_workers=2) as pool:
            result = list(pool.map(lambda worker: worker.run(), workers))
        self.assertTrue(all(value["reason"] == "settled" for value in result))
        status = self.ledger.status()
        self.assertEqual(len(status["sessions"]), 2)
        self.assertEqual({row["problem_id"] for row in status["sessions"]}, {"P0", "P1"})
        logs = json.dumps(self.emitted) + json.dumps(status)
        for path in (self.root / "sessions").glob("*.json*"):
            logs += path.read_text()
        for token in tokens: self.assertNotIn(token, logs)

    def test_transport_errors_never_log_credential_url(self):
        token = "secret-never-log"
        with patch("lease_supervisor.urllib.request.urlopen", side_effect=urllib.error.URLError("https://example/?lease=" + token)):
            response = post_heartbeat(token, "P", 0, 1)
        self.assertNotIn(token, json.dumps(response))
        self.assertEqual(response[0], 0)

    def test_encoded_credentials_and_denied_heartbeats(self):
        token = "private+lease/with=encoding"
        import urllib.parse
        body = {"note": "lease=" + urllib.parse.quote_plus(token)}
        self.assertNotIn(urllib.parse.quote_plus(token), json.dumps(redact(body, token)))
        self.assertEqual(interpret_response(403, {})[1], "heartbeat_denied")
        self.assertEqual(interpret_response(404, {})[1], "lease_not_found")

    def test_dry_run_posts_nothing_and_creates_no_state(self):
        lease = self.root / "explicit-lease.txt"; lease.write_text("not-a-real-lease")
        args = ["lease_supervisor.py", "--db", str(self.ledger.path), "--state-dir", str(self.root / "sessions"),
                "session", "--problem", "P", "--lease-file", str(lease), "--activity-file", str(self.activity),
                "--max-runtime-seconds", "60", "--max-idle-seconds", "30"]
        output = io.StringIO()
        with patch("sys.argv", args), patch("lease_supervisor.urllib.request.urlopen", side_effect=AssertionError("network")), redirect_stdout(output):
            self.assertEqual(main(), 0)
        self.assertFalse(self.ledger.path.exists())
        self.assertFalse((self.root / "sessions").exists())
        self.assertNotIn("not-a-real-lease", output.getvalue())

    def test_real_clock_hard_request_deadline_interrupts_slow_transport(self):
        from lease_supervisor import Clock
        os.utime(self.activity, None)
        worker = self.make(clock=Clock(), max_runtime=0.3, max_idle=0.3,
                           transport=lambda *args: (time.sleep(3) or (200, {}, None)))
        started = time.monotonic()
        self.assertEqual(worker.run()["reason"], "max_runtime")
        self.assertLess(time.monotonic() - started, 1.5)


class LedgerTests(unittest.TestCase):
    def test_read_only_missing_status_and_durable_update_history(self):
        with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as folder:
            path = Path(folder) / "state/attempts.sqlite3"
            ledger = Ledger(path)
            self.assertFalse(ledger.status()["database_exists"])
            self.assertFalse(path.parent.exists())
            identity = ledger.record_attempt("P", "started", "first")
            start = ledger.status()["attempts"][0]["started_utc"]
            ledger.record_attempt("P", "submitted", "second", identity)
            ledger.record_artifact("https://github.com/example/pull/1", "P", "verdict_unknown", "known PR")
            data = Ledger(path).status()
            self.assertEqual(data["attempts"][0]["started_utc"], start)
            self.assertEqual(data["attempts"][0]["status"], "submitted")
            self.assertEqual(data["artifacts"][0]["status"], "verdict_unknown")
            self.assertEqual(len(data["events"]), 3)


if __name__ == "__main__": unittest.main()
