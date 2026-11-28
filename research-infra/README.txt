Lean attack infrastructure
==========================

These tools support ongoing Probability and Game Theory & Economics attempts.
They never acquire leases, post notes, push branches, open pull requests, install
software, or start model runners. The site protocol and unchanged upstream
checker remain authoritative. No new cloud service or paid resource was created.

Quick use
---------
From /workspace/math-attack-infra:

  python3 doctor.py --output snapshots/doctor.json
  python3 scan_targets.py
  python3 scan_targets.py --offline
  python3 scan_targets.py --reuse-lists --max-pr-batches 20
  python3 scan_targets.py --verify-steps --max-step-checks 3
  python3 check_proof.py proof proofs/PROBLEM_ID.lean
  python3 check_proof.py helper examples/green39_partial.lean \
    -d Green39Partial.repair_cover
  python3 attempt_ledger.py status
  python3 lease_supervisor.py status
  python3 bootstrap.py
  python3 checkpoint.py
  python3 package_workbench.py --root /path/to/workbench --output /path/to/kit.zip
  python3 -m unittest -v test_triage.py test_pending_search.py test_check_proof.py test_bootstrap.py test_sessions.py test_checkpoint.py

Global checker options must precede proof/helper:

  python3 check_proof.py --repo /workspace/open-math-agents \
    --fc /workspace/open-math-agents/.oma/formal-conjectures \
    --timeout 1800 proof proofs/PROBLEM_ID.lean

The helper mode requires every declaration to be audited explicitly via -d.
Its success label is helpers_verified, which does not mean that any exact
Left to Solve target was proved. Only proof mode invokes tools/check.sh and
preserves its full exact-target, lint, kernel, and axiom verdict.

Each checker run preserves source, source hash, logs, job metadata, and verdict
in a unique runs/ directory. Source files are never edited by this wrapper.
Proof mode checks the formal-conjectures git commit against data/catalog.json,
then invokes the actual upstream checker. It does not weaken target statements.
Source changes during a proof run invalidate its result. The whole job has a
bounded timeout; compiler child processes are terminated on timeout.

A per-checkout flock serializes this wrapper's jobs. Direct lake, oma.sh check,
or check.sh calls DO NOT honor that lock: do not overlap them with wrapper proof
runs against the same mutable checkout. For real parallel checking, give each
worker its own writable FC/build tree, with the same pinned dependencies.

Target scanner
--------------
The scanner fetches kind=open lists for Probability and the exact field name
Game Theory & Economics. Site API requests are spaced at least three seconds
apart. Field lists younger than five minutes are reused; --reuse-lists also
permits older cached field lists while refreshing only relevant GitHub searches.
Source snapshot times remain visible rather than being called fresh observations.

Pending discovery uses bounded GitHub search/issues GETs for short, stable
alphanumeric tokens from candidate IDs, followed by exact-ID and reduction-
descendant filtering locally. Examples: Green39, CatchUp, LennonPittel,
bayesNash, numeric MO IDs, and 03207 from arxiv-1902.03207. Whole numbered
namespaces such as OeisA87455, Erdos872 and Mathoverflow339137 stay intact;
extracting only their digits was observed missing known open PR19627. A full punctuated-ID
search was observed returning zero even while an open descendant PR existed;
its short bayesNash search found that PR. A second control found that digits
inside OeisA87455 are not a safe substitute for the whole alphanumeric token.
Negative observations from strategies v1/v2 have therefore been invalidated,
including previously complete cached results. Strategy stable-alphanumeric-title-tokens-v3 rejects old cache entries
even offline. The saved real counterexample is a regression fixture.

The scanner does not download every repository PR: the global queue exceeds
10000. Queries contain at most five unique short tokens/four ORs and 256 UTF-8
bytes; related IDs sharing a token share its query. Each batch fetches one page,
capped by --pr-limit 1..100 (default 100), with at most --max-pr-batches 0..100
requests per run (default 20). Missing a safe token, a capped/mismatched result
count, incomplete_results, malformed output or an HTTP error leaves affected
candidates unknown. Successful unrelated batches remain usable.

Queries are paced at least three seconds apart. Retry-After and GitHub rate-limit
reset headers create a persisted cooldown, retained through strategy upgrades.
Later batches are left unknown rather than retried early. Per-ID observations
younger than 60 seconds are reused; --pending-cache-max-age-seconds 0 forces a
refresh. Raw short-token query results, source times and versioned per-ID
coverage are under pending-search/. Offline mode never invokes gh or HTTP and
never rewrites the query cache. Historical full-ID/global snapshots are not
used as current absence evidence. Even a complete search's none_found is only a
candidate signal: GitHub indexing and recent submissions can lag, and the desk
remains authoritative. It is not proof that no pending submission exists.

It excludes solved/unknown-status, claimed, unformalized, pending-PR, already
tracked-proof, and locally in-progress rows. Ranking is explicit: zero-live
targets first, then lowest difficulty, then participant count and stable ID.

Exact Lean targets come from data/catalog.json OR from registered extra-problem
IDs with an actual git-tracked statements/<id>.lean file and the expected namespace/main
declaration. data/statements.json is read but may be stale or empty. A blank
API module/lean field is not enough to conclude that a problem is unformalized.
This corrected an important earlier selection error for merged MO statements.

snapshots/triage.json includes all eligible/excluded rows and reasons, exact
local module/target, matching PRs, and source snapshot times. Offline mode never
refreshes API/GitHub data; use its source times to judge age.

snapshots/local-steps.json lists hypotheses found in git-tracked reduction files,
including nested reductions, along with known proof/PR exclusions. Live status
for these is explicitly UNKNOWN. The step listing API returned HTTP403 in this
environment, so the tool does not invent a current open/live classification.
Untracked local reduction drafts are excluded: drafting a reduction locally does
not create any desk steps until that reduction is checked, submitted and merged.
Use the scanner against an updated upstream checkout; a git-tracked local commit
on a submission branch is not by itself evidence of upstream merge either.

Optional --verify-steps makes bounded read-only GET /api/problems/<step-id>
requests, at least three seconds apart; --max-step-checks defaults to 10 and
accepts 0..100. Repeat --step-id EXACT_ID to restrict which candidates are
checked. Raw responses and observation times are cached in step-details.json.
--offline always prevents network activity, even with --verify-steps, and uses
only previously cached detail responses. Ordinary offline triage also applies
cached settled status so those steps are not offered again.

The interpretation follows app/api/problems/[id]/route.ts: solved=true, a matching
solution-of-record, or a 410 settled response closes a step even if it has no
direct proof file (it may have been solved through child reductions). An exact
step response with solved=false and solution=null is labeled listed_open, not
guaranteed available. Missing fields, mismatched IDs, and HTTP/network errors
remain unknown. A 404 not_found is not_listed, rather than invented as solved.
Both settled and not_listed are excluded from the current candidate count.
The route's cached data can lag; the desk remains the final leasing authority.

IMPORTANT: a GitHub-clear row is a candidate, not a guaranteed available lease.
The desk also knows recent submissions not represented by matching PR titles.
Read the brief and use oma.sh next --problem ID to take a lease manually; it may
still return proof_pending or not_found_or_solved. Never force a duplicate proof
attempt merely because the scanner did not find a PR.

Current infrastructure and highest-value upgrades
------------------------------------------------
The read-only doctor snapshot observed 5 logical CPUs, 17.6 GiB memory, about
24.7 GiB disk free, the correct formal-conjectures pin, and Lean v4.33.1.
It sees rahul-mahadik/open-math-agents as a fork with push permission. The actual
research workflow has since pushed branches and opened PR19627 and PR20394;
these diagnostic commands themselves do not push or create PRs.

1. Persistent workspace and prewarmed, pinned Lean dependencies.
   Preserve the repository, .oma/formal-conjectures/.lake, ~/.elan,
   ~/.cache/mathlib, /workspace/scratch, and this directory across sessions.
   A stable box with roughly 8 CPU cores, 32 GiB RAM and 60-100 GiB SSD is a
   useful comfortable target for a few workers. The present machine is enough
   for continued attempts; extra hardware is not a prerequisite. No GPU is
   needed for Lean kernel checking. These are recommendations, not provisioning.

2. Resolve the Mathlib cache network path, or snapshot a complete source build.
   The environment advertises unrestricted networking, but the inherited proxy
   still returns CONNECT403 for lakecache.blob.core.windows.net. Re-selecting
   unrestricted would not demonstrate a fix. An environment/provider admin must
   resolve that actual hostname/path, or prepare the exact pinned dependency
   build in an allowed environment and preserve that reproducible artifact.
   Keep TLS verification and the managed proxy settings intact.
   Other required public sources include github.com, api.github.com,
   objects.githubusercontent.com, raw.githubusercontent.com, and
   releases.lean-lang.org. Follow join.txt for the current complete list.
   doctor.py only probes the cache host root. An ordinary HTTP403 at the root
   can mean listing is disabled; the current observed failure is specifically
   proxy CONNECT403, which prevents reaching artifact URLs at all.

   A safe snapshot recipe, after builds have stopped, is to archive the whole
   FC directory (including hidden .lake/packages, dependency source and their
   .lake/build trees, lake-manifest.json, lakefile.toml and lean-toolchain), the
   matching ~/.elan toolchain, and ~/.cache/mathlib if downloads are cached.
   For the current machine, an example archive command is:

     tar -C /workspace/open-math-agents/.oma -czf /path/to/persistent/fc-cache.tgz \
       formal-conjectures
     tar -C /home/agent -czf /path/to/persistent/elan-cache.tgz .elan

   These commands are examples only and were not executed; choose a destination
   with enough space. Stop concurrent writers first. Restore using the same
   platform/toolchain and verify the FC git pin before checking a proof. Keep
   source/notes/scripts separately backed up as well. lake pack only packages
   the root package's build directory; it does NOT include all dependency build
   trees under .lake/packages. Saving only a root .lake/build or a lake pack
   archive would lose most of Mathlib's compiled dependencies.

3. Reliable GitHub submission access and a full checker.
   The shared source build completed (8993 jobs), and a complete pinned cache
   checkpoint was captured locally after all original-import checks passed.
   The earlier missing-fork problem is resolved: real fork pushes and PR19627 /
   PR20394 creation succeeded. PR19627 and PR20394 passed the unchanged full original-target
   local checker. Its mathematical scope is conditional; no unconditional
   solution or remote merge/credit verdict is inferred here.
   Use gh auth login if running locally without an authenticated CLI; never
   paste tokens into chat. The site accepts proof/statement submissions, not
   infrastructure-only PRs. Keep these support scripts separate.

4. A small coordinated team rather than a large unattended fleet.
   One agent can research the mathematics, one search formal libraries and
   literature, and one test/formalize candidate lemmas. Use a separate lease per
   independent problem, heartbeat at the site's required interval, stop on a
   settled response, and publish verified DONE/dead-end notes. Preserve exact
   source and checker logs so future attempts continue from checked work.
   This package deliberately does not launch endless agents or spend model
   budget without a reviewable current task.

Validation performed
--------------------
The complete suite has 64 tests: eleven scanner/step tests, thirteen scalable pending-
search tests, five checker tests, ten bootstrap tests, fourteen bounded-session
and ledger tests, and eleven checkpoint-planning tests. Regression coverage includes stale metadata, untracked drafts,
settled parents without direct proof files, exact/descendant matching, a global
queue above 10000, one failed batch, result caps and incomplete responses,
query/OR limits, persisted Retry-After cooldown and strict offline operation.

Two final live short-token queries found the known open security PR18367
(bayesNash) and numeric-paper PR14971 (03207), with exact/descendant filtering.
No field APIs or global PR list were refreshed. Earlier full-ID search absence
results, including the root's 18-batch scan, were invalidated after the concrete
false negative; they must not be presented as reliable absence evidence.
Only current-strategy query evidence and the false-negative fixture are selected
for the portable kit. Historical raw evidence stays local for diagnosis.

A real helper run audited all nine Green39 finite lemmas. An early unchanged-
upstream checker invocation preserved the expected lint rejection of a skeleton.
Later, the unchanged full original-target checker accepted both conditional
submissions, MO142880 in PR20394 and Benford in PR19627. This is distinct from a helper-only audit, and
from an unconditional open-problem solution. The Benford reduction was submitted
in PR19627. Fork pushes and both PR creations succeeded; remote merge/credit
verdicts are not inferred from those facts.

Useful evidence
---------------
snapshots/doctor.json
snapshots/triage.json
snapshots/local-steps.json
snapshots/pending-short-token-validation.json
snapshots/pending-search/index.json
runs/20261128T035213Z-helper-py9jlhv8/
runs/20261128T035359Z-proof-z8ne49ai/

Run statuses and candidate lists are observations at their recorded times.

Verified examples included
--------------------------
examples/green39_partial.lean: nine standard finite-cover lemmas.
examples/green39-expectation.lean: exact fixed-template uncovered count.
examples/benford-cosine.lean: exact recurrence cosine representation.
examples/security-lp-diagnostic.lean: refutation of an unbounded binary-output LP subgoal.
These are supporting results and diagnostics, not full open-problem solutions.
The Benford reduction is submitted separately in PR #19627:
https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/19627
The conditional MO142880 submission passed the full original-target checker
locally and was submitted in PR #20394:
https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20394

For a fresh machine, install git, curl, python3, gh and elan, authenticate gh
locally, clone your fork, and run tools/oma.sh setup. Pass --repo and --fc to
these support tools when your installation paths differ from /workspace.
The full exact-import check remains the upstream checker or GitHub CI.

Durable sessions and pinned prewarm
----------------------------------
attempt_ledger.py provides a local SQLite WAL attempt/artifact journal and a
read-only dashboard over cached facts. PR19627/20394 remote verdicts remain
unknown in this cache. Both PRs have local full-check acceptance receipts with
their conditional scope. The dashboard does not poll GitHub. See sessions-notes.txt
for explicit record commands and timestamp semantics.

lease_supervisor.py defaults to read-only status or session dry-run. A real
heartbeat session requires --run, an explicit existing lease file, a work-file
activity signal, and finite runtime/idle bounds. It never acquires or releases
leases, launches models, or starts a fleet. It stops on settled/ended responses,
preserves restorable expiry, redacts lease IDs, and isolates state per lease.
Detailed usage and tested limits are in sessions-notes.txt.

bootstrap.py defaults to status without installs, builds, or network. An actual
prewarm requires --run and verified pins; source fallback must also be explicitly
chosen. It refuses active external Lean/Lake writers and uses the checker lock.
See bootstrap-notes.txt. No duplicate prewarm or live-tree snapshot was started
while the root agent's prewarm was active.

Finished-build checkpoints
--------------------------
checkpoint.py is status-only by default and never creates an archive or starts
a build. It inventories the complete hidden FC/dependency trees and elan,
checks pins/writers/external links, and budgets space without assuming compression
savings. Only an explicit --prepare-dir can write metadata and a guarded capture
recipe, and preparation is refused while writers are active. The recipe is executed separately once the warm stops, within the authorized
local task. It checks
source consistency before/after, writes only .partial until those checks pass,
and produces a final archive SHA256. See checkpoint-notes.txt for exact commands,
restoration details and disk guards. A complete local capture has now passed
checksum, zstd integrity and full archive membership checks; its source inventory
remained unchanged. See research_notes/cache-checkpoint-receipt.json. Full
restoration compilation remains untested. The automated cap tests use tiny
synthetic compressed data.

An optional checkpoint --max-archive-gib cap permits a safely bounded compressed-
output attempt when the conservative uncompressed budget cannot fit. Cap plus
reserve must fit; successful compression is not assumed. The zstd child enforces
RLIMIT_FSIZE in exact bytes, and exceeding it leaves only a bounded .partial
file without finalization. Default conservative behavior and source guards are
unchanged. See checkpoint-notes.txt.

Portable source packaging
-------------------------
package_workbench.py defaults to a read-only plan. Its explicit --run regenerates
the recursive source manifest and a lean-workbench/-prefixed ZIP after the four
curated source directories stop changing. It excludes live state, caches and
checkpoint archives, preserves fixtures and experimental C/JSONL evidence, and
checks every member hash and ZIP CRC before publishing. The manifest omits its
own hash; a separate sidecar hashes the entire ZIP.
