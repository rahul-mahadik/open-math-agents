"""Behavioral guardrails for avoiding stale/duplicate target work."""
import unittest
from scan_targets import classify, local_targets, local_steps, strip_comments, classify_step_detail, verify_steps
from pathlib import Path
import subprocess
import tempfile


class TriageTests(unittest.TestCase):
    def row(self, name="p", **kwargs):
        return {"id": name, "kind": "open", "solved": False, "claimed": False,
                "liveAgents": 0, "difficulty": 55, **kwargs}

    def test_unknown_pending_never_claims_clear(self):
        good, bad = classify([self.row()], {"p": {"module": "A"}}, {"status": "unknown", "prs": []})
        self.assertFalse(good)
        self.assertEqual(bad[0]["pending_status"], "unknown")

    def test_solved_claimed_and_unformalized_excluded(self):
        rows = [self.row("s", solved=True), self.row("c", claimed=True), self.row("u")]
        good, bad = classify(rows, {"s": {}, "c": {}}, {"status": "complete", "prs": []})
        self.assertFalse(good)
        self.assertEqual(len(bad), 3)

    def test_matching_is_not_an_id_prefix(self):
        prs = {"status": "complete", "prs": [{"title": "mo-1234", "number": 1}, {"title": "proof: mo-12", "number": 2}]}
        good, bad = classify([self.row("mo-12"), self.row("mo-123")], {"mo-12": {"module": "A"}, "mo-123": {"module": "B"}}, prs)
        self.assertEqual([x["id"] for x in good], ["mo-123"])
        self.assertEqual(bad[0]["pending_prs"][0]["number"], 2)

    def test_reduction_pr_blocks_parent(self):
        prs = {"status": "complete", "prs": [{"title": "proof: P.R1.H2", "number": 3}]}
        good, bad = classify([self.row("P")], {"P": {"module": "A"}}, prs)
        self.assertFalse(good)
        self.assertEqual(bad[0]["pending_status"], "pending")

    def test_zero_live_then_difficulty(self):
        rows = [self.row("busy", liveAgents=1, difficulty=10), self.row("easy", difficulty=47), self.row("hard", difficulty=60)]
        targets = {row["id"]: {"module": "A"} for row in rows}
        good, _ = classify(rows, targets, {"status": "complete", "prs": []})
        self.assertEqual([x["id"] for x in good], ["easy", "hard", "busy"])

    def test_local_statement_overrides_stale_api_metadata(self):
        repo = Path("/workspace/open-math-agents")
        if not repo.exists(): self.skipTest("workspace fixture unavailable")
        targets = local_targets(repo)
        self.assertEqual(targets["mo-315628"]["module"], "OMAStatements.S_mo_315628")
        self.assertEqual(targets["mo-315628"]["declaration"], "OMA.S_mo_315628.main")

    def test_comments_do_not_create_false_declarations(self):
        source = "/- outer /- theorem main : True := -/ hi -/\n-- namespace OMA.S_p\nnamespace X\n"
        clean = strip_comments(source)
        self.assertNotIn("theorem", clean)
        self.assertNotIn("OMA.S_p", clean)
        self.assertIn("namespace X", clean)

    def test_untracked_reduction_draft_is_not_a_desk_step(self):
        with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as folder:
            repo = Path(folder)
            subprocess.run(["git", "init", "-q", str(repo)], check=True)
            (repo / "reductions").mkdir()
            draft = repo / "reductions/P.R1.lean"
            draft.write_text("namespace OMA.R_P_R1\ndef H1 : Prop := True\nend OMA.R_P_R1\n")
            rows = [self.row("P")]
            self.assertEqual(local_steps(repo, rows, {"prs": []}), [])
            # Tracking the source is the minimum prerequisite for suggesting it.
            subprocess.run(["git", "-C", str(repo), "add", "reductions/P.R1.lean"], check=True)
            self.assertEqual(local_steps(repo, rows, {"prs": []})[0]["id"], "P.R1.H1")

    def test_step_settled_without_direct_proof_file(self):
        body = {"id": "P.R1.H1", "kind": "step", "solved": True,
                "liveAgents": 0, "solution": None}
        self.assertEqual(classify_step_detail("P.R1.H1", 200, body)["status"], "settled")
        body.update(solved=False, solution={"problem_id": "P.R1.H1", "pr_url": "https://github.com/example/pull/1"})
        self.assertEqual(classify_step_detail("P.R1.H1", 200, body)["status"], "settled")
        self.assertEqual(classify_step_detail("P.R1.H1", 410, {"error": "settled", "problem": "P.R1.H1"})["status"], "settled")

    def test_step_errors_and_mismatched_solution_remain_unknown(self):
        for status, body in [(403, None), (503, {"error": "temporarily_unavailable"}),
                             (200, {"id": "OTHER", "kind": "step", "solved": False, "solution": None}),
                             (200, {"id": "P.R1.H1", "kind": "step", "solved": False, "solution": {"problem_id": "OTHER"}})]:
            self.assertEqual(classify_step_detail("P.R1.H1", status, body)["status"], "unknown")
        body = {"id": "P.R1.H1", "kind": "step", "solved": False, "liveAgents": 1, "solution": None}
        self.assertEqual(classify_step_detail("P.R1.H1", 200, body)["status"], "listed_open")
        self.assertEqual(classify_step_detail("P.R1.H1", 200, body)["live_agents"], 1)

    def test_offline_step_verification_never_uses_network(self):
        import json
        from unittest.mock import patch
        with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as folder:
            cache = Path(folder)
            (cache / "step-details.json").write_text(json.dumps({"P.R1.H1": {"http_status": 200, "body": {
                "id": "P.R1.H1", "kind": "step", "solved": True, "solution": None}, "observed_at_utc": "fixture"}}))
            steps = [{"id": "P.R1.H1", "parent_difficulty": 50, "local_proof_present": False,
                      "local_work_file_present": False, "pending_prs": []}]
            with patch("scan_targets.urllib.request.urlopen", side_effect=AssertionError("network called")):
                self.assertEqual(verify_steps(steps, cache, refresh=True, offline=True), 0)
            self.assertEqual(steps[0]["api_verification"]["status"], "settled")


if __name__ == "__main__": unittest.main()
