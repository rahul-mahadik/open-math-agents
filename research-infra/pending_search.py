"""Bounded candidate-title searches; never downloads every repository PR."""
from __future__ import annotations
from datetime import datetime, timezone
from email.utils import parsedate_to_datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess
import time

UPSTREAM = "GuillaumeBAUD-coder/open-math-agents"
SAFE_ID = re.compile(r"^[A-Za-z0-9_.'-]+$")
QUERY_PREFIX = f"repo:{UPSTREAM} is:pr is:open in:title "
MAX_QUERY_BYTES = 256
MAX_TERMS = 5  # Four ORs, below GitHub's five-operator limit.
STRATEGY_VERSION = "stable-alphanumeric-title-tokens-v3"
GENERIC_WORDS = set("arxiv wp mo mse oeis erdos green mathoverflow main theorem lemma proof conjecture variant variants parts part answer exists is ispolytime value of even mul succ self div two one extra worker second moment lower upper asymptotic decreasing the are for all finite game games sequences sequence and or not to eq le lt ge gt iff if then tendsto threshold stability tight".split())


def utc(epoch=None):
    return datetime.fromtimestamp(time.time() if epoch is None else epoch, timezone.utc).isoformat()


def write_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")
    temporary.replace(path)


def title_matches(problem_id, title):
    boundary = r"(?<![A-Za-z0-9_.'-])"
    exact = boundary + re.escape(problem_id) + r"(?![A-Za-z0-9_.'-])"
    descendant = boundary + re.escape(problem_id) + r"\.R\d+(?:\b|\.)"
    return bool(re.search(exact, title) or re.search(descendant, title))


def pending_for_id(problem_id, state):
    entry = state.get("per_id", {}).get(problem_id)
    coverage = entry if entry is not None else {"status": state.get("status", "unknown"), "reason": "legacy_snapshot"}
    matches = [pr for pr in state.get("prs", []) if title_matches(problem_id, pr.get("title", ""))]
    status = "pending" if matches else ("none_found" if coverage.get("status") == "complete" else "unknown")
    return matches, status, {key: value for key, value in coverage.items() if key != "prs"}


def stable_token(problem_id):
    """Avoid GitHub's unreliable punctuated-ID/prefix matching entirely."""
    if not SAFE_ID.fullmatch(problem_id): return None
    base = re.sub(r"(?:\.R\d{1,2}\.H[1-4])+$", "", problem_id)
    if not base: return None
    match = re.match(r"^(?:mo|mse)-(\d+)$", base, re.I)
    if match: return match[1] if 3 <= len(match[1]) <= 12 else None
    first = base.split(".")[0]
    match = re.fullmatch(r"(?:OeisA|oeis-a)(\d+)", first, re.I)
    if match: return first if first.isalnum() and len(first) <= 32 else None
    match = re.fullmatch(r"(?:Green|Erdos|Mathoverflow)(\d+)", first, re.I)
    if match: return first
    if first.isalnum() and 4 <= len(first) <= 32 and first.lower() not in GENERIC_WORDS and not first.lower().endswith("conjecture"):
        return first
    parts = re.split(r"[^A-Za-z0-9]+", base)
    words = [part for part in parts if part.isalpha() and 4 <= len(part) <= 32
             and part.lower() not in GENERIC_WORDS and not re.fullmatch(r"[RH]\d+", part)]
    if words:
        return max(enumerate(words), key=lambda pair: (len(pair[1]), pair[0]))[1]
    numbers = [part for part in parts if part.isdigit() and 3 <= len(part) <= 12]
    return max(enumerate(numbers), key=lambda pair: (len(pair[1]), pair[0]))[1] if numbers else None


def invalidate_cache(cache):
    """Explicit local migration; offline scans themselves never write caches."""
    folder = Path(cache) / "pending-search"
    path = folder / "index.json"
    if not path.exists(): return False
    old = json.loads(path.read_text())
    if old.get("strategy_version") == STRATEGY_VERSION: return False
    digest = hashlib.sha256(path.read_bytes()).hexdigest()[:16]
    write_json(folder / ("invalidated-strategy-" + digest + ".json"), old)
    entries = {problem_id: {"status": "unknown", "reason": "invalidated_search_strategy",
                            "strategy_version": STRATEGY_VERSION}
               for problem_id in old.get("per_id", {})}
    write_json(path, {"strategy_version": STRATEGY_VERSION, "invalidated_at_utc": utc(),
                      "previous_strategy_invalidated": True, "per_id": entries,
                      "cooldown_until_epoch": old.get("cooldown_until_epoch", 0),
                      "cooldown_until_utc": old.get("cooldown_until_utc")})
    return True


def batches_for_ids(ids, *, max_terms=MAX_TERMS, max_bytes=MAX_QUERY_BYTES):
    batches, rejected, current, tokens = [], [], [], {}
    def query(group):
        unique = list(dict.fromkeys(tokens[problem_id] for problem_id in group))
        terms = " OR ".join('"' + token + '"' for token in unique)
        return QUERY_PREFIX + ("(" + terms + ")" if len(unique) > 1 else terms)
    def batch(group):
        return {"ids": group, "query": query(group), "search_tokens": {problem_id: tokens[problem_id] for problem_id in group}}
    for problem_id in sorted(set(ids)):
        token = stable_token(problem_id)
        if token is None:
            rejected.append(problem_id)
            continue
        tokens[problem_id] = token
        if len(query([problem_id]).encode()) > max_bytes:
            rejected.append(problem_id)
            continue
        proposed = current + [problem_id]
        if current and (len(set(tokens[value] for value in proposed)) > max_terms or len(query(proposed).encode()) > max_bytes):
            batches.append(batch(current))
            current = [problem_id]
        else:
            current = proposed
    if current:
        batches.append(batch(current))
    return batches, rejected


def parse_gh_response(output):
    """Parse gh api --include without retaining auth/cookie headers."""
    separator = re.search(r"\r?\n\r?\n", output)
    if not separator:
        raise ValueError("GitHub response lacks HTTP headers")
    head, body = output[:separator.start()], output[separator.end():]
    lines = head.splitlines()
    status = re.match(r"^HTTP/\S+\s+(\d{3})", lines[0]) if lines else None
    if not status:
        raise ValueError("GitHub response has no status line")
    allowed = {"retry-after", "x-ratelimit-limit", "x-ratelimit-remaining", "x-ratelimit-reset", "x-ratelimit-resource", "date", "x-github-request-id"}
    headers = {}
    for line in lines[1:]:
        key, _, value = line.partition(":")
        if key.lower() in allowed: headers[key.lower()] = value.strip()
    return {"http_status": int(status[1]), "headers": headers, "body": json.loads(body)}


def request_batch(query, limit):
    command = ["gh", "api", "--include", "--method", "GET", "search/issues",
               "-f", "q=" + query, "-f", "per_page=" + str(limit), "-f", "page=1"]
    try:
        result = subprocess.run(command, text=True, capture_output=True, timeout=40)
        response = parse_gh_response(result.stdout)
        response["command_exit_code"] = result.returncode
        return response
    except (OSError, subprocess.TimeoutExpired, ValueError) as error:
        # Stderr or exception URLs could contain credentials; keep only the type.
        return {"http_status": None, "headers": {}, "body": None, "error_type": type(error).__name__}


def classify_batch(response, limit):
    body = response.get("body")
    state = {"status": "unknown", "reason": "search_failed", "prs": []}
    if response.get("http_status") != 200 or response.get("command_exit_code", 0) != 0 or not isinstance(body, dict): return state
    items, total = body.get("items"), body.get("total_count")
    if not isinstance(items, list) or not isinstance(total, int) or isinstance(total, bool) or total < 0:
        return {**state, "reason": "invalid_search_schema"}
    for item in items:
        if not isinstance(item, dict) or not item.get("pull_request") or item.get("state") != "open":
            return {**state, "reason": "unexpected_non_open_pr_result"}
        number, title, url = item.get("number"), item.get("title"), item.get("html_url")
        expected = f"https://github.com/{UPSTREAM}/pull/{number}"
        if not isinstance(number, int) or not isinstance(title, str) or not isinstance(url, str) or url.lower() != expected.lower():
            return {**state, "reason": "unexpected_repository_or_pr_schema"}
        state["prs"].append({"number": number, "title": title, "url": url})
    if body.get("incomplete_results") is not False:
        return {**state, "reason": "incomplete_search_results", "total_count": total}
    if total > limit or total != len(items):
        return {**state, "reason": "search_result_cap_or_count_mismatch", "total_count": total}
    return {**state, "status": "complete", "reason": "complete_relevant_title_search", "total_count": total}


def cooldown_until(response, now):
    headers, body = response.get("headers", {}), response.get("body")
    wait_until = None
    retry = headers.get("retry-after")
    if retry is not None:
        try: wait_until = now + max(0, float(retry))
        except ValueError:
            try: wait_until = parsedate_to_datetime(retry).timestamp()
            except (TypeError, ValueError, OverflowError): pass
    if headers.get("x-ratelimit-remaining") == "0":
        try: wait_until = max(wait_until or now, float(headers["x-ratelimit-reset"]))
        except (ValueError, KeyError): wait_until = max(wait_until or now, now + 60)
    message = str(body.get("message", "")) if isinstance(body, dict) else ""
    if response.get("http_status") in {403, 429} and ("rate limit" in message.lower() or response.get("http_status") == 429):
        wait_until = max(wait_until or now, now + 60)
    return wait_until if wait_until is not None and wait_until > now else None


def fetch_pending(cache, ids, *, limit=100, max_batches=20, offline=False, requester=None,
                  sleep=None, now=None, max_terms=MAX_TERMS, cache_max_age=60):
    """One search page per bounded batch; uncertainty is candidate-specific."""
    if not 1 <= limit <= 100: raise ValueError("per-batch PR result limit must be 1..100")
    if not 0 <= max_batches <= 100: raise ValueError("max PR batches must be 0..100")
    if not 0 <= cache_max_age <= 3600: raise ValueError("pending cache maximum age must be 0..3600 seconds")
    requester, sleep, now = requester or request_batch, sleep or time.sleep, now or time.time
    cache = Path(cache)
    folder, index_path = cache / "pending-search", cache / "pending-search/index.json"
    index = json.loads(index_path.read_text()) if index_path.exists() else {"per_id": {}}
    compatible = index.get("strategy_version") == STRATEGY_VERSION
    if not compatible:
        index = {"strategy_version": STRATEGY_VERSION, "per_id": {}, "previous_strategy_invalidated": index_path.exists(),
                 "cooldown_until_epoch": index.get("cooldown_until_epoch", 0),
                 "cooldown_until_utc": index.get("cooldown_until_utc")}
    ids = sorted(set(ids))
    network_requests, per_id = 0, {}
    if offline:
        for problem_id in ids:
            entry = index.get("per_id", {}).get(problem_id)
            per_id[problem_id] = entry if entry and entry.get("strategy_version") == STRATEGY_VERSION else {
                "status": "unknown", "reason": "no_compatible_short_token_query", "strategy_version": STRATEGY_VERSION}
    else:
        refresh_ids = []
        for problem_id in ids:
            entry = index.get("per_id", {}).get(problem_id)
            try:
                observed = datetime.fromisoformat(entry["observed_at_utc"]).timestamp() if entry else None
            except (KeyError, TypeError, ValueError): observed = None
            if cache_max_age > 0 and entry and entry.get("strategy_version") == STRATEGY_VERSION and observed is not None and 0 <= now() - observed <= cache_max_age:
                per_id[problem_id] = entry
            else:
                refresh_ids.append(problem_id)
        batches, rejected = batches_for_ids(refresh_ids, max_terms=max_terms)
        for problem_id in rejected:
            per_id[problem_id] = {"status": "unknown", "reason": "no_safe_short_search_token", "strategy_version": STRATEGY_VERSION}
        cooldown = index.get("cooldown_until_epoch", 0)
        next_request = now()
        for number, batch in enumerate(batches):
            reason = "batch_budget_exhausted" if number >= max_batches else ("github_search_cooldown" if cooldown > now() else None)
            if reason:
                for problem_id in batch["ids"]:
                    per_id[problem_id] = {"status": "unknown", "reason": reason, "checked_at_utc": utc(now()), "strategy_version": STRATEGY_VERSION}
                continue
            delay = max(0, next_request - now())
            if delay: sleep(delay)
            observed = now()
            response = requester(batch["query"], limit)
            network_requests += 1
            next_request = now() + 3.0
            result = classify_batch(response, limit)
            stamp = datetime.fromtimestamp(observed, timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
            query_hash = hashlib.sha256((STRATEGY_VERSION + batch["query"]).encode()).hexdigest()[:16]
            record_path = folder / f"batch-{query_hash}-{stamp}.json"
            record = {"observed_at_utc": utc(observed), "strategy_version": STRATEGY_VERSION,
                      "ids": batch["ids"], "query": batch["query"], "search_tokens": batch["search_tokens"],
                      "result_limit": limit, "response": response, "classification": result}
            write_json(record_path, record)
            for problem_id in batch["ids"]:
                per_id[problem_id] = {**result, "prs": [pr for pr in result["prs"] if title_matches(problem_id, pr["title"])],
                                      "observed_at_utc": utc(observed), "query_file": str(record_path), "query_hash": query_hash,
                                      "search_token": batch["search_tokens"][problem_id], "strategy_version": STRATEGY_VERSION}
            until = cooldown_until(response, now())
            if until:
                cooldown = max(cooldown, until)
        index.setdefault("per_id", {}).update(per_id)
        index.update(updated_at_utc=utc(now()), cooldown_until_epoch=cooldown,
                     cooldown_until_utc=utc(cooldown) if cooldown > now() else None)
        write_json(index_path, index)
    prs = {pr["url"]: pr for entry in per_id.values() for pr in entry.get("prs", [])}
    complete = sum(entry.get("status") == "complete" for entry in per_id.values())
    status = "complete" if complete == len(per_id) else ("partial" if complete else "unknown")
    return {"status": status, "strategy": "short_stable_title_tokens", "strategy_version": STRATEGY_VERSION,
            "per_id": per_id, "prs": list(prs.values()),
            "network_requests": network_requests, "complete_ids": complete, "unknown_ids": len(per_id) - complete,
            "source": str(index_path), "offline": offline}
