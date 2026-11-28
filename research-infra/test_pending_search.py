"""Candidate-scoped discovery must stay safe beyond ten thousand global PRs."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from pending_search import (UPSTREAM, batches_for_ids, classify_batch, fetch_pending,
                            parse_gh_response, pending_for_id, request_batch, title_matches,
                            stable_token, invalidate_cache, STRATEGY_VERSION)
from scan_targets import classify, fetch_lists


def response(items=None, *, total=None, incomplete=False, code=200, headers=None):
    items = items or []
    return {"http_status": code, "headers": headers or {}, "body": {
        "total_count": len(items) if total is None else total,
        "incomplete_results": incomplete, "items": items}}


def item(number, title):
    return {"number": number, "title": title, "html_url": f"https://github.com/{UPSTREAM}/pull/{number}",
            "state": "open", "pull_request": {"url": "api-reference"}}


class FakeClock:
    def __init__(self): self.value = 1000.0; self.sleeps = []
    def now(self): return self.value
    def sleep(self, seconds): self.sleeps.append(seconds); self.value += seconds


class PendingSearchTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent)
        self.cache = Path(self.tmp.name)
        self.clock = FakeClock()
    def tearDown(self): self.tmp.cleanup()
    def fetch(self, ids, requester, **kwargs):
        return fetch_pending(self.cache, ids, requester=requester, sleep=self.clock.sleep, now=self.clock.now, **kwargs)

    def test_global_over_ten_thousand_does_not_invalidate_relevant_queries(self):
        old = self.cache / "open-prs.json"
        old.write_text(json.dumps({"status": "possibly_truncated", "total_count": 10296, "requested_limit": 10000, "prs": []}))
        old_hash = hashlib.sha256(old.read_bytes()).hexdigest()
        calls = []
        state = self.fetch(["Alpha", "Beta"], lambda query, limit: (calls.append(query) or response()))
        self.assertEqual(state["status"], "complete")
        self.assertEqual(state["complete_ids"], 2)
        self.assertEqual(state["network_requests"], 1)
        self.assertIn('"Alpha" OR "Beta"', calls[0])
        self.assertEqual(hashlib.sha256(old.read_bytes()).hexdigest(), old_hash)

    def test_one_failed_batch_only_marks_its_candidates_unknown(self):
        def requester(query, limit):
            return response(code=503) if '"Alpha"' in query else response()
        state = self.fetch(["Alpha", "Beta"], requester, max_terms=1)
        self.assertEqual(state["status"], "partial")
        self.assertEqual(state["per_id"]["Alpha"]["status"], "unknown")
        self.assertEqual(state["per_id"]["Beta"]["status"], "complete")
        rows = [{"id": value, "kind": "open", "solved": False, "claimed": False, "liveAgents": 0, "difficulty": 50} for value in ("Alpha", "Beta")]
        good, bad = classify(rows, {value: {"module": "M"} for value in ("Alpha", "Beta")}, state)
        self.assertEqual([row["id"] for row in good], ["Beta"])
        self.assertEqual(bad[0]["pending_status"], "unknown")
        self.assertEqual(self.clock.sleeps, [3.0])

    def test_exact_and_descendant_matching_rejects_accidental_prefixes(self):
        self.assertFalse(title_matches("mo-12", "mo-1234"))
        self.assertTrue(title_matches("mo-12", "proof: mo-12"))
        self.assertTrue(title_matches("P", "reduction: P.R1.H2"))
        self.assertTrue(title_matches("P.R1.H1", "P.R1.H1.R2.H3"))
        self.assertFalse(title_matches("P.R1.H1", "P.R1.H10"))
        state = self.fetch(["mo-120", "mo-123"], lambda *_: response([item(1, "mo-1234"), item(2, "mo-120.R1.H1")]))
        self.assertEqual(pending_for_id("mo-120", state)[1], "pending")
        self.assertEqual(pending_for_id("mo-123", state)[1], "none_found")

    def test_caps_and_incomplete_results_never_claim_absence(self):
        capped = classify_batch(response([item(1, "Alpha")], total=101), 100)
        incomplete = classify_batch(response(incomplete=True), 100)
        self.assertEqual(capped["status"], "unknown")
        self.assertEqual(incomplete["status"], "unknown")
        exactly_full = classify_batch(response([item(i, "Alpha") for i in range(100)], total=100), 100)
        self.assertEqual(exactly_full["status"], "complete")
        failed_cli = {**response(), "command_exit_code": 1}
        self.assertEqual(classify_batch(failed_cli, 100)["status"], "unknown")

    def test_query_length_and_or_limits_are_enforced(self):
        ids = ["LongProblem" + str(i) + ".R1.H2." + ("x" * 60) for i in range(12)]
        batches, rejected = batches_for_ids(ids + ["Alpha" * 300])
        self.assertEqual(rejected, ["Alpha" * 300])
        self.assertEqual({value for batch in batches for value in batch["ids"]}, set(ids))
        for batch in batches:
            self.assertLessEqual(len(batch["query"].encode()), 256)
            self.assertLessEqual(batch["query"].count(" OR "), 4)

    def test_rate_limit_cooldown_prevents_later_queries_and_retry(self):
        calls = []
        def requester(query, limit):
            calls.append(query)
            return response(code=429, headers={"retry-after": "120", "x-ratelimit-remaining": "0", "x-ratelimit-reset": "1060"})
        state = self.fetch(["Alpha", "Beta"], requester, max_terms=1)
        self.assertEqual(len(calls), 1)
        self.assertEqual(state["per_id"]["Beta"]["reason"], "github_search_cooldown")
        self.clock.value = 1119
        self.fetch(["Alpha"], lambda *_: self.fail("retried before Retry-After"))
        self.clock.value = 1121
        self.assertEqual(self.fetch(["Alpha"], lambda *_: response())["status"], "complete")
        index_path = self.cache / "pending-search/index.json"
        old = json.loads(index_path.read_text())
        old.update(strategy_version="old-full-id-strategy", cooldown_until_epoch=1181)
        index_path.write_text(json.dumps(old))
        invalidate_cache(self.cache)
        self.assertEqual(self.fetch(["Alpha"], lambda *_: self.fail("strategy migration bypassed cooldown"))["status"], "unknown")

    def test_offline_is_strictly_offline_and_preserves_query_cache(self):
        self.fetch(["Alpha"], lambda *_: response())
        path = self.cache / "pending-search/index.json"
        old_hash = hashlib.sha256(path.read_bytes()).hexdigest()
        with patch("pending_search.subprocess.run", side_effect=AssertionError("gh called")):
            state = self.fetch(["Alpha", "Beta"], lambda *_: self.fail("network called"), offline=True)
        self.assertEqual(state["network_requests"], 0)
        self.assertEqual(state["per_id"]["Alpha"]["status"], "complete")
        self.assertEqual(state["per_id"]["Beta"]["status"], "unknown")
        self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(), old_hash)
        self.assertEqual(self.fetch(["Alpha"], lambda *_: self.fail("fresh cache was queried"))["network_requests"], 0)
        self.clock.value += 61
        self.assertEqual(self.fetch(["Alpha"], lambda *_: response())["network_requests"], 1)

    def test_batch_budget_leaves_only_unqueried_ids_unknown(self):
        state = self.fetch(["Alpha", "Beta"], lambda *_: response(), max_terms=1, max_batches=1)
        self.assertEqual(state["per_id"]["Alpha"]["status"], "complete")
        self.assertEqual(state["per_id"]["Beta"]["reason"], "batch_budget_exhausted")

    def test_http_parser_ignores_cookie_and_auth_headers(self):
        raw = "HTTP/2.0 200 OK\r\nRetry-After: 30\r\nSet-Cookie: private\r\nAuthorization: private\r\n\r\n" + json.dumps(response()["body"])
        parsed = parse_gh_response(raw)
        self.assertEqual(parsed["headers"], {"retry-after": "30"})
        with patch("pending_search.subprocess.run") as run:
            run.return_value.returncode, run.return_value.stdout = 0, raw
            request_batch('repo:owner/repo is:pr is:open in:title "Alpha"', 100)
            args = run.call_args.args[0]
            self.assertIn("search/issues", args)
            self.assertEqual(args[args.index("--method") + 1], "GET")
            self.assertNotIn("pr", args)

    def test_recent_field_list_cache_avoids_http_refresh(self):
        for name in ("probability.json", "game-economics.json"):
            (self.cache / name).write_text(json.dumps({"total": 0, "items": []}))
        with patch("scan_targets.urllib.request.urlopen", side_effect=AssertionError("field API called")):
            self.assertEqual(list(fetch_lists(self.cache)), [])

    def test_real_punctuated_id_false_negative_uses_saved_short_token_evidence(self):
        fixture = json.loads((Path(__file__).resolve().parent / "fixtures/github-punctuated-id-false-negative.json").read_text())
        target = fixture["target"]
        self.assertEqual(fixture["bad_response"]["total_count"], 0)
        self.assertFalse(fixture["bad_response"]["incomplete_results"])
        self.assertEqual(fixture["independent_confirmation"]["state"], "open")
        self.assertEqual(stable_token(target + ".R2.H1"), "bayesNash")
        self.assertEqual(stable_token("Arxiv.1902.03207"), "03207")
        good_items = [item(row["number"], row["title"]) for row in fixture["good_response"]["items"]]
        calls = []
        def requester(query, limit):
            calls.append(query)
            return response(good_items) if '"bayesNash"' in query else response()
        state = self.fetch([target, target + ".R2.H1"], requester)
        self.assertEqual(state["network_requests"], 1)
        self.assertNotIn(target, calls[0])
        self.assertEqual(pending_for_id(target, state)[1], "pending")
        self.assertIn(18367, [pr["number"] for pr in pending_for_id(target + ".R2.H1", state)[0]])

    def test_old_full_id_complete_cache_is_invalidated_even_offline(self):
        path = self.cache / "pending-search/index.json"
        path.parent.mkdir()
        path.write_text(json.dumps({"per_id": {"Alpha": {"status": "complete", "prs": [], "observed_at_utc": "recent"}}}))
        old_hash = hashlib.sha256(path.read_bytes()).hexdigest()
        state = self.fetch(["Alpha"], lambda *_: self.fail("offline network"), offline=True)
        self.assertEqual(state["per_id"]["Alpha"]["status"], "unknown")
        self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(), old_hash)
        self.assertTrue(invalidate_cache(self.cache))
        self.assertEqual(json.loads(path.read_text())["strategy_version"], STRATEGY_VERSION)
        self.assertEqual(self.fetch(["Alpha"], lambda *_: response())["status"], "complete")

    def test_alphanumeric_namespace_kept_intact_for_known_open_oeis_pr(self):
        expected = {
            "OeisA87455.conjecture": "OeisA87455",
            "Green39.green_39.variant_theta": "Green39",
            "Erdos872.erdos_872.parts.i": "Erdos872",
            "Mathoverflow339137.mathoverflow_339137_probabilistic": "Mathoverflow339137",
        }
        for target, token in expected.items():
            self.assertEqual(stable_token(target), token)
        calls = []
        def requester(query, limit):
            calls.append(query)
            return response([item(19627, "OeisA87455.conjecture.R1")]) if '"OeisA87455"' in query else response()
        state = self.fetch(["OeisA87455.conjecture"], requester)
        self.assertIn('"OeisA87455"', calls[0])
        self.assertNotIn('"87455"', calls[0])
        self.assertEqual(pending_for_id("OeisA87455.conjecture", state)[1], "pending")
        self.assertEqual(pending_for_id("OeisA87455.conjecture", state)[0][0]["number"], 19627)


if __name__ == "__main__": unittest.main()
