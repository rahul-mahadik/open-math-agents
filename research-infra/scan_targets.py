#!/usr/bin/env python3
"""Read-only, gently paced Left to Solve target triage."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import gzip
import json
from pathlib import Path
import re
import subprocess
import sys
import time
import urllib.parse
import urllib.error
import urllib.request
from pending_search import fetch_pending, pending_for_id

FIELDS = ("Probability", "Game Theory & Economics")
UPSTREAM = "GuillaumeBAUD-coder/open-math-agents"
SAFE_ID = re.compile(r"^[A-Za-z0-9_.'-]+$")


def read_json(path):
    return json.loads(Path(path).read_text())


def write_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")


def strip_comments(code):
    """Remove Lean nested block/line comments, retaining newlines."""
    out, pos, depth, string = [], 0, 0, False
    while pos < len(code):
        if depth:
            if code.startswith("/-", pos):
                depth += 1; pos += 2
            elif code.startswith("-/", pos):
                depth -= 1; pos += 2
            else:
                out.append("\n" if code[pos] == "\n" else " "); pos += 1
        elif string:
            out.append(code[pos])
            if code[pos] == "\\" and pos + 1 < len(code):
                pos += 1; out.append(code[pos])
            elif code[pos] == '"':
                string = False
            pos += 1
        elif code.startswith("/-", pos):
            depth = 1; pos += 2
        elif code.startswith("--", pos):
            end = code.find("\n", pos)
            pos = len(code) if end < 0 else end
        else:
            string = code[pos] == '"'
            out.append(code[pos]); pos += 1
    return "".join(out)


def local_targets(repo):
    """Mirror tools/lint.py precedence; statements metadata can lag files."""
    data = repo / "data"
    catalog = read_json(data / "catalog.json")
    targets = {p["id"]: {"origin": "catalog", "module": p.get("module"),
                            "declaration": p.get("decl"), "lean": p.get("lean"),
                            "file": p.get("file")} for p in catalog["problems"]
               if p.get("module") and p.get("decl") and p.get("lean")}
    extra = set()
    if (data / "extra.json").exists():
        extra.update(x["id"] for x in read_json(data / "extra.json")["problems"])
    if (data / "extra2.json").exists():
        extra.update(x[0] for x in read_json(data / "extra2.json")["rows"])
    if (data / "extra3.json.gz").exists():
        with gzip.open(data / "extra3.json.gz", "rt") as handle:
            extra.update("mo-" + str(x[0]) for x in json.load(handle)["rows"])
    # Read it, but do not mistake an empty/stale map for an absent statement.
    statements_metadata = read_json(data / "statements.json") if (data / "statements.json").exists() else {}
    accepted_statement_files = tracked_files(repo, "statements")
    for problem_id in extra:
        if not SAFE_ID.fullmatch(problem_id) or problem_id in targets:
            continue
        source = repo / "statements" / (problem_id + ".lean")
        if not source.is_file() or str(source.relative_to(repo)) not in accepted_statement_files:
            continue
        code = strip_comments(source.read_text())
        suffix = "S_" + re.sub(r"[^A-Za-z0-9]", "_", problem_id)
        namespace = "OMA." + suffix
        if not re.search(r"\bnamespace\s+" + re.escape(namespace) + r"\b", code):
            continue
        declaration = re.search(r"\btheorem\s+main\s*(:[\s\S]*?)\s*:=", code)
        if not declaration:
            continue
        targets[problem_id] = {"origin": "merged_statement", "module": "OMAStatements." + suffix,
                               "declaration": namespace + ".main", "lean": "theorem main " + declaration[1],
                               "file": str(source.relative_to(repo)),
                               "metadata_entry_present": problem_id in statements_metadata}
    tracked = tracked_files(repo, "proofs")
    for problem_id, target in targets.items():
        relative = "proofs/" + problem_id + ".lean"
        present = (repo / relative).is_file()
        target["local_proof_present"] = present and relative in tracked
        target["local_work_file_present"] = present and relative not in tracked
    return targets


def tracked_files(repo, directory):
    result = subprocess.run(["git", "-C", str(repo), "ls-files", "-z", "--", directory],
                            capture_output=True, timeout=10)
    if result.returncode:
        raise ValueError("cannot distinguish tracked source from local drafts without git ls-files")
    return set(result.stdout.decode().split("\0"))


def local_steps(repo, rows, prs):
    """Find exact merged reduction hypotheses, without inventing live status."""
    roots = {row["id"]: row for row in rows if row.get("kind") == "open" and row.get("solved") is False}
    steps = []
    tracked = tracked_files(repo, "proofs")
    accepted_reduction_files = tracked_files(repo, "reductions")
    pattern = re.compile(r"^def\s+H([1-4])\s*:\s*Prop\s*:=\s*(.*?)(?=^\s*(?:def|theorem|lemma|end|namespace|open|section|variable|@\[)\b|\Z)", re.S | re.M)
    for path in sorted((repo / "reductions").glob("*.lean")):
        if str(path.relative_to(repo)) not in accepted_reduction_files:
            continue
        root = next((key for key in roots if path.stem.startswith(key + ".R")), None)
        if root is None:
            continue
        namespace = "OMA.R_" + re.sub(r"[^A-Za-z0-9]", "_", path.stem)
        code = strip_comments(path.read_text())
        if not re.search(r"\bnamespace\s+" + re.escape(namespace) + r"\b", code):
            continue
        for match in pattern.finditer(code):
            problem_id = path.stem + ".H" + match[1]
            pending, pending_status, pending_query = pending_for_id(problem_id, prs)
            relative = "proofs/" + problem_id + ".lean"
            file_present = (repo / relative).is_file()
            proof_present = file_present and relative in tracked
            steps.append({"id": problem_id, "parent": root, "parent_difficulty": roots[root].get("difficulty"),
                          "fields": roots[root].get("fields"), "file": str(path.relative_to(repo)),
                          "module": "OMAReductions.R_" + re.sub(r"[^A-Za-z0-9]", "_", path.stem),
                          "declaration": namespace + ".H" + match[1], "hypothesis": match[2].strip(),
                          "local_proof_present": proof_present, "pending_prs": pending,
                          "pending_status": pending_status, "pending_query": pending_query,
                          "local_work_file_present": file_present and relative not in tracked,
                          "needs_desk_check": True, "live_status": "unknown"})
    return steps


def classify_step_detail(problem_id, http_status, body):
    """Interpret only fields actually returned by app/api/problems/[id]/route.ts."""
    result = {"status": "unknown", "http_status": http_status}
    if not isinstance(body, dict):
        return result
    if http_status == 410 and body.get("error") == "settled" and body.get("problem") == problem_id:
        return {**result, "status": "settled", "reason": "api_settled"}
    if http_status == 404 and body.get("error") in {"not_found", "unknown_problem"}:
        return {**result, "status": "not_listed", "reason": body["error"]}
    if http_status != 200 or body.get("id") != problem_id or body.get("kind") != "step":
        return result
    solution = body.get("solution")
    solution_matches = isinstance(solution, dict) and solution.get("problem_id") == problem_id
    if body.get("solved") is True or solution_matches:
        result.update(status="settled", reason="api_solved" if body.get("solved") is True else "solution_of_record",
                      solution=solution if solution_matches else None)
    elif body.get("solved") is False and "solution" in body and solution is None:
        # This is the cached public API's report, not a guarantee the desk will lease it.
        result.update(status="listed_open", reason="api_reports_unsolved_no_solution")
    live = body.get("liveAgents")
    if isinstance(live, int) and not isinstance(live, bool) and live >= 0:
        result["live_agents"] = live
    return result


def verify_steps(steps, cache, *, refresh=False, max_checks=10, offline=False, requested_ids=None):
    """Cache bounded read-only detail GETs; failed checks remain unknown."""
    path = cache / "step-details.json"
    details = read_json(path) if path.exists() else {}
    requested = set(requested_ids or [])
    candidates = [step for step in steps if not step["local_proof_present"]
                  and not step["local_work_file_present"] and not step["pending_prs"]
                  and step.get("pending_status") != "unknown"
                  and (not requested or step["id"] in requested)]
    candidates.sort(key=lambda step: (step.get("parent_difficulty", 101), step["id"]))
    checked = 0
    if refresh and not offline:
        next_request = time.monotonic() + 3.0
        for step in candidates[:max_checks]:
            delay = next_request - time.monotonic()
            if delay > 0:
                time.sleep(delay)
            problem_id = step["id"]
            url = "https://lefttosolve.com/api/problems/" + urllib.parse.quote(problem_id, safe="")
            entry = {"observed_at_utc": datetime.now(timezone.utc).isoformat(), "url": url}
            try:
                request = urllib.request.Request(url, headers={"User-Agent": "codex-readonly-target-triage/1.0"})
                with urllib.request.urlopen(request, timeout=30) as response:
                    entry.update(http_status=response.status, body=json.load(response))
            except urllib.error.HTTPError as error:
                try:
                    body = json.loads(error.read())
                except (ValueError, OSError):
                    body = None
                entry.update(http_status=error.code, body=body, error="HTTPError")
            except (OSError, ValueError) as error:
                entry.update(http_status=None, body=None, error=type(error).__name__)
            next_request = time.monotonic() + 3.0
            details[problem_id] = entry
            checked += 1
            write_json(path, details)
    for step in steps:
        entry = details.get(step["id"])
        if entry:
            step["api_verification"] = {**classify_step_detail(step["id"], entry.get("http_status"), entry.get("body")),
                                        "observed_at_utc": entry.get("observed_at_utc"),
                                        "error": entry.get("error")}
            if "live_agents" in step["api_verification"]:
                step["live_status"] = step["api_verification"]["live_agents"]
        else:
            step["api_verification"] = {"status": "unknown", "reason": "not_checked"}
    return checked


def fetch_lists(cache, offline=False, reuse_cache=False, max_cache_age=300):
    rows = []
    next_request = 0.0
    for field in FIELDS:
        slug = "probability" if field == FIELDS[0] else "game-economics"
        path = cache / (slug + ".json")
        recent = path.exists() and 0 <= time.time() - path.stat().st_mtime <= max_cache_age
        if offline or reuse_cache or recent:
            pages = read_json(path)
        else:
            pages, offset = [], 0
            while True:
                delay = next_request - time.monotonic()
                if delay > 0:
                    time.sleep(delay)
                query = urllib.parse.urlencode({"field": field, "kind": "open", "sort": "easiest", "limit": 100, "offset": offset})
                request = urllib.request.Request("https://lefttosolve.com/api/problems?" + query,
                                                 headers={"User-Agent": "codex-readonly-target-triage/1.0"})
                with urllib.request.urlopen(request, timeout=30) as response:
                    page = json.load(response)
                next_request = time.monotonic() + 3.0
                pages.append(page)
                offset += len(page.get("items", []))
                if offset >= page.get("total", offset) or not page.get("items"):
                    break
            write_json(path, pages)
        # Existing one-page API snapshots are also valid offline fixtures.
        if isinstance(pages, dict):
            pages = [pages]
        for page in pages:
            rows.extend(page["items"])
    return {x["id"]: x for x in rows}.values()


def classify(rows, targets, pr_state):
    selected, rejected = [], []
    for row in rows:
        row = dict(row)
        problem_id = row["id"]
        reasons = []
        if row.get("kind") != "open": reasons.append("not_open")
        if row.get("solved") is not False: reasons.append("solved_or_status_unknown")
        if row.get("claimed") or row.get("claim") or row.get("proof_pending"): reasons.append("claimed_or_pending")
        target = targets.get(problem_id)
        if not target: reasons.append("no_local_exact_lean_target")
        elif target.get("local_proof_present"): reasons.append("local_proof_already_present")
        elif target.get("local_work_file_present"): reasons.append("local_work_file_present")
        matches, pending_status, coverage = pending_for_id(problem_id, pr_state)
        row["pending_prs"] = matches
        row["pending_status"] = pending_status
        row["pending_query"] = coverage
        if matches: reasons.append("open_pr")
        elif pending_status == "unknown": reasons.append("pending_status_unknown")
        row["exact_target"] = target
        if reasons:
            row["excluded_reasons"] = reasons; rejected.append(row)
        else:
            selected.append(row)
    selected.sort(key=lambda x: (x.get("liveAgents", 10**6) != 0, x.get("difficulty", 101),
                                 x.get("liveAgents", 10**6), x["id"]))
    return selected, rejected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path("/workspace/open-math-agents"))
    parser.add_argument("--cache", type=Path, default=Path(__file__).resolve().parent / "snapshots")
    parser.add_argument("--offline", action="store_true", help="use prior snapshot only; no API or gh calls")
    parser.add_argument("--reuse-lists", action="store_true", help="reuse cached field lists while refreshing relevant GitHub searches")
    parser.add_argument("--pr-limit", type=int, default=100, help="result cap per relevant title-search batch (1..100); never a global PR download")
    parser.add_argument("--max-pr-batches", type=int, default=20, help="maximum relevant search requests (0..100, default20)")
    parser.add_argument("--pending-cache-max-age-seconds", type=int, default=60, help="reuse per-ID search observations this recent (0..3600;0 forces refresh)")
    parser.add_argument("--show", type=int, default=20)
    parser.add_argument("--verify-steps", action="store_true", help="bounded read-only detail GETs for local step candidates")
    parser.add_argument("--max-step-checks", type=int, default=10, help="maximum detail requests (0..100, default 10)")
    parser.add_argument("--step-id", action="append", help="restrict detail checks to these exact step IDs; repeatable")
    args = parser.parse_args()
    if not 0 <= args.max_step_checks <= 100:
        parser.error("--max-step-checks must be between 0 and 100")
    if not 1 <= args.pr_limit <= 100 or not 0 <= args.max_pr_batches <= 100:
        parser.error("--pr-limit must be 1..100 and --max-pr-batches 0..100")
    if not 0 <= args.pending_cache_max_age_seconds <= 3600:
        parser.error("--pending-cache-max-age-seconds must be 0..3600")
    args.cache.mkdir(parents=True, exist_ok=True)
    rows = list(fetch_lists(args.cache, args.offline, args.reuse_lists))
    targets = local_targets(args.repo.resolve())
    initial_steps = local_steps(args.repo.resolve(), rows, {"status": "unknown", "prs": []})
    verify_steps(initial_steps, args.cache, offline=True)
    main_ids = [row["id"] for row in rows if row.get("kind") == "open" and row.get("solved") is False
                and not row.get("claimed") and not row.get("claim") and not row.get("proof_pending")
                and row["id"] in targets and not targets[row["id"]].get("local_proof_present")
                and not targets[row["id"]].get("local_work_file_present")]
    step_ids = [step["id"] for step in initial_steps if not step["local_proof_present"]
                and not step["local_work_file_present"] and step["api_verification"]["status"] not in {"settled", "not_listed"}]
    prs = fetch_pending(args.cache, main_ids + step_ids, limit=args.pr_limit,
                        max_batches=args.max_pr_batches, offline=args.offline,
                        cache_max_age=args.pending_cache_max_age_seconds)
    selected, rejected = classify(rows, targets, prs)
    steps = local_steps(args.repo.resolve(), rows, prs)
    checked = verify_steps(steps, args.cache, refresh=args.verify_steps, max_checks=args.max_step_checks,
                           offline=args.offline, requested_ids=args.step_id)
    write_json(args.cache / "local-steps.json", steps)
    snapshot = {"computed_at_utc": datetime.now(timezone.utc).isoformat(), "offline": args.offline,
                "source_snapshots": {name: datetime.fromtimestamp((args.cache / name).stat().st_mtime, timezone.utc).isoformat()
                                     for name in ("probability.json", "game-economics.json", "pending-search/index.json")
                                     if (args.cache / name).exists()},
                "ranking": "zero-live first, then lowest difficulty, then live count, then id",
                "pending_query_status": prs["status"], "pending_search": {key: prs[key] for key in ("strategy", "strategy_version", "network_requests", "complete_ids", "unknown_ids", "source")},
                "eligible": selected, "excluded": rejected}
    write_json(args.cache / "triage.json", snapshot)
    print(f"Eligible {len(selected)}; excluded {len(rejected)}; pending query {prs['status']}")
    for row in selected[:args.show]:
        print(f"{row.get('difficulty', '?'):>3}  live={row.get('liveAgents', '?')}  {row['id']}  [{row['exact_target']['origin']}]")
    print(f"Evidence: {args.cache / 'triage.json'}")
    plausible_steps = [step for step in steps if not step["local_proof_present"] and not step["local_work_file_present"] and not step["pending_prs"]
                       and step["pending_status"] != "unknown"
                       and step["api_verification"]["status"] not in {"settled", "not_listed"}]
    listed_open = [step for step in plausible_steps if step["api_verification"]["status"] == "listed_open"]
    print(f"Local step candidates: {len(plausible_steps)}; API reports open: {len(listed_open)}; detail requests this run: {checked}")
    print(f"Unverified/error step status remains UNKNOWN; cached API status is not desk availability: {args.cache / 'local-steps.json'}")
    print("Read the brief and refresh status before manually taking a lease. The desk can still report proof_pending or not_found_or_solved even when GitHub has no matching PR. No lease was acquired.")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, ValueError, KeyError) as error:
        print(f"Scan failed: {type(error).__name__}: {error}", file=sys.stderr)
        raise SystemExit(1)
