#!/usr/bin/env python3
"""Durable local attempt records and a read-only status dashboard; no network."""
from __future__ import annotations
import argparse
from contextlib import contextmanager
from datetime import datetime, timezone
import json
from pathlib import Path
import sqlite3
import uuid

DEFAULT_DB = Path(__file__).resolve().parent / "state/attempts.sqlite3"


def cached_status(snapshots=None, prewarm_log=Path("/workspace/scratch/lean-prewarm-build.log")):
    snapshots = snapshots or Path(__file__).resolve().parent / "snapshots"
    result = {}
    for name in ("doctor", "triage", "bootstrap-status"):
        path = snapshots / (name + ".json")
        if not path.exists(): continue
        try:
            data = json.loads(path.read_text())
            value = {"file": str(path), "observed_or_computed_utc": data.get("observed_at_utc", data.get("computed_at_utc")),
                     "remote_refreshed": False}
            if name == "doctor":
                value.update(cpu=data.get("cpu_logical"), memory_gib=data.get("memory_gib"),
                             disk_free_gib=data.get("disk_free_gib"), cache=data.get("mathlib_cache", {}).get("error"))
            elif name == "triage":
                value.update(eligible=len(data.get("eligible", [])), excluded=len(data.get("excluded", [])),
                             pending_query_status=data.get("pending_query_status"), source_snapshots=data.get("source_snapshots"))
            else:
                value.update(mode=data.get("mode"), status=data.get("status"), active_writer_count=len(data.get("active_writers", [])))
            result[name] = value
        except (OSError, ValueError, AttributeError):
            result[name] = {"status": "cached_snapshot_unreadable", "remote_refreshed": False}
    if prewarm_log and prewarm_log.exists():
        stat = prewarm_log.stat()
        result["prewarm_log"] = {"file": str(prewarm_log), "bytes": stat.st_size,
                                 "modified_utc": datetime.fromtimestamp(stat.st_mtime, timezone.utc).isoformat(),
                                 "build_result": "not inferred from file presence; inspect log/checker separately"}
    return result


def utc_now():
    return datetime.now(timezone.utc).isoformat()


class Ledger:
    def __init__(self, path=DEFAULT_DB):
        self.path = Path(path)

    @contextmanager
    def _write(self):
        self.path.parent.mkdir(parents=True, exist_ok=True)
        db = sqlite3.connect(self.path, timeout=10)
        db.execute("PRAGMA journal_mode=WAL")
        db.executescript("""
          CREATE TABLE IF NOT EXISTS attempts (
            id TEXT PRIMARY KEY, problem_id TEXT NOT NULL, kind TEXT NOT NULL,
            status TEXT NOT NULL, summary TEXT NOT NULL, started_utc TEXT NOT NULL,
            updated_utc TEXT NOT NULL, artifact_path TEXT);
          CREATE TABLE IF NOT EXISTS events (
            seq INTEGER PRIMARY KEY AUTOINCREMENT, at_utc TEXT NOT NULL,
            kind TEXT NOT NULL, problem_id TEXT, attempt_id TEXT, data_json TEXT NOT NULL);
          CREATE TABLE IF NOT EXISTS artifacts (
            url TEXT PRIMARY KEY, problem_id TEXT NOT NULL, status TEXT NOT NULL,
            title TEXT NOT NULL, observed_utc TEXT NOT NULL, metadata_json TEXT NOT NULL);
          CREATE TABLE IF NOT EXISTS sessions (
            lease_key TEXT PRIMARY KEY, problem_id TEXT NOT NULL,
            status TEXT NOT NULL, updated_utc TEXT NOT NULL, state_json TEXT NOT NULL);
        """)
        try:
            with db: yield db
        finally:
            db.close()

    @staticmethod
    def _event(db, kind, problem_id=None, attempt_id=None, data=None):
        db.execute("INSERT INTO events(at_utc,kind,problem_id,attempt_id,data_json) VALUES(?,?,?,?,?)",
                   (utc_now(), kind, problem_id, attempt_id, json.dumps(data or {}, ensure_ascii=False)))

    def event(self, kind, problem_id=None, attempt_id=None, data=None):
        with self._write() as db:
            self._event(db, kind, problem_id, attempt_id, data)

    def record_attempt(self, problem_id, status, summary, attempt_id=None, kind="open", artifact_path=None):
        now = utc_now()
        with self._write() as db:
            if attempt_id:
                old = db.execute("SELECT problem_id FROM attempts WHERE id=?", (attempt_id,)).fetchone()
                if not old:
                    raise ValueError("attempt ID does not exist; omit --attempt-id to create one")
                if old[0] != problem_id:
                    raise ValueError("attempt ID belongs to another problem")
                db.execute("UPDATE attempts SET kind=?,status=?,summary=?,updated_utc=?,artifact_path=? WHERE id=?",
                           (kind, status, summary, now, artifact_path, attempt_id))
            else:
                attempt_id = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ-") + uuid.uuid4().hex[:10]
                db.execute("INSERT INTO attempts VALUES(?,?,?,?,?,?,?,?)",
                           (attempt_id, problem_id, kind, status, summary, now, now, artifact_path))
            self._event(db, "attempt_status", problem_id, attempt_id, {"status": status, "summary": summary})
        return attempt_id

    def record_artifact(self, url, problem_id, status, title, metadata=None):
        with self._write() as db:
            db.execute("INSERT INTO artifacts VALUES(?,?,?,?,?,?) ON CONFLICT(url) DO UPDATE SET "
                       "problem_id=excluded.problem_id,status=excluded.status,title=excluded.title,"
                       "observed_utc=excluded.observed_utc,metadata_json=excluded.metadata_json",
                       (url, problem_id, status, title, utc_now(), json.dumps(metadata or {}, ensure_ascii=False)))
            self._event(db, "artifact_record", problem_id, data={"url": url, "status": status})

    def upsert_session(self, state):
        with self._write() as db:
            db.execute("INSERT INTO sessions VALUES(?,?,?,?,?) ON CONFLICT(lease_key) DO UPDATE SET "
                       "problem_id=excluded.problem_id,status=excluded.status,updated_utc=excluded.updated_utc,state_json=excluded.state_json",
                       (state["lease_key"], state["problem_id"], state["status"], utc_now(),
                        json.dumps(state, ensure_ascii=False)))

    def status(self, event_limit=10):
        result = {"as_of_utc": utc_now(), "source": "local records; no remote refresh performed",
                  "database_exists": self.path.exists(), "attempts": [], "artifacts": [], "sessions": [], "events": []}
        if not self.path.exists():
            return result
        # mode=ro prevents status from creating/upgrading the database.
        db = sqlite3.connect(self.path.resolve().as_uri() + "?mode=ro", uri=True, timeout=10)
        db.row_factory = sqlite3.Row
        try:
            db.execute("BEGIN")
            tables = {row[0] for row in db.execute("SELECT name FROM sqlite_master WHERE type='table'")}
            for table in ("attempts", "artifacts", "sessions"):
                if table not in tables:
                    continue
                order = "observed_utc" if table == "artifacts" else "updated_utc"
                result[table] = [dict(row) for row in db.execute(f"SELECT * FROM {table} ORDER BY {order} DESC")]
            if "events" in tables:
                result["events"] = [dict(row) for row in db.execute("SELECT * FROM events ORDER BY seq DESC LIMIT ?", (max(0, event_limit),))]
            for collection, column in (("artifacts", "metadata_json"), ("sessions", "state_json"), ("events", "data_json")):
                for row in result[collection]:
                    row[column.removesuffix("_json")] = json.loads(row.pop(column))
        finally:
            db.close()
        return result


def print_status(value):
    print(value["source"])
    print("As of " + value["as_of_utc"])
    for attempt in value["attempts"]:
        print(f"ATTEMPT {attempt['problem_id']} [{attempt['status']}] {attempt['summary']}")
    for artifact in value["artifacts"]:
        print(f"ARTIFACT [{artifact['status']}] {artifact['url']} (recorded {artifact['observed_utc']})")
    for session in value["sessions"]:
        state = session["state"]
        print(f"SESSION {session['problem_id']} [{session['status']}] fingerprint={session['lease_key'][:12]} "
              f"stop={state.get('stop_reason')} deadline={state.get('deadline_utc')}")
    if not any(value[key] for key in ("attempts", "artifacts", "sessions")):
        print("No local records yet.")
    for name, item in value.get("cached_snapshots", {}).items():
        print(f"CACHE {name}: {item.get('observed_or_computed_utc', item.get('modified_utc', 'unknown'))} (not remotely refreshed)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--db", type=Path, default=DEFAULT_DB)
    sub = parser.add_subparsers(dest="command")
    status = sub.add_parser("status")
    status.add_argument("--json", action="store_true")
    status.add_argument("--events", type=int, default=10)
    record = sub.add_parser("record", help="explicitly create/update a local attempt record")
    for name in ("problem", "status", "summary"):
        record.add_argument("--" + name, required=True)
    record.add_argument("--attempt-id")
    record.add_argument("--kind", default="open")
    record.add_argument("--artifact-path")
    artifact = sub.add_parser("artifact", help="record known PR metadata without any network query")
    for name in ("url", "problem", "status", "title"):
        artifact.add_argument("--" + name, required=True)
    args = parser.parse_args()
    ledger = Ledger(args.db)
    if args.command == "record":
        identity = ledger.record_attempt(args.problem, args.status, args.summary, args.attempt_id, args.kind, args.artifact_path)
        print(json.dumps({"attempt_id": identity, "status": args.status}))
    elif args.command == "artifact":
        ledger.record_artifact(args.url, args.problem, args.status, args.title)
        print(json.dumps({"recorded": args.url, "status": args.status, "remote_checked": False}))
    else:
        value = ledger.status(getattr(args, "events", 10))
        value["cached_snapshots"] = cached_status()
        if getattr(args, "json", False): print(json.dumps(value, indent=2, ensure_ascii=False))
        else: print_status(value)


if __name__ == "__main__":
    main()
