Shuffling hides an almost fully independent block
================================================

Complete checked candidate proof for the k=n-1 regime explicitly proposed in:
https://mathoverflow.net/questions/248118
Can one smooth over k-wise independence to get actual independence?

The original question asks whether independent uniform padding followed by a
uniform random coordinate permutation can make a k-wise uniform block close
to a fully uniform word. It specifically suggests negligible distance for
k=n-1, polynomial padding, and alphabets exponentially large in n.

Result
------
Let the alphabet have a>=1 symbols and 1<=n<=m. Let p be ANY probability mass
on n coordinates, with uniform product marginals on every n-1 coordinates.
Append m-n independent uniform coordinates, jointly independent of the whole
original block, and independently choose a uniform permutation of all m
coordinates. Let q be the actual resulting probability mass. Then

  TV(q,uniform_m) <= (1/2)*sqrt((a-1)/choose(m,n)).

No exchangeability of p is assumed. The proof also establishes the exact
chi-squared identity

  chi2(q || uniform_m) = chi2(symmetrized_p || uniform_n)/choose(m,n).

Take m=n^2. For ANY sequence of alphabet sizes a_n<=exp(C*n), with fixed real
C, and ANY family of admissible input masses p_n, the distance is negligible:

  for every natural d, n^d*TV(q_n,uniform_(n^2)) tends to zero.

This final asymptotic conclusion is itself Lean-checked for the actual output
masses. It has no remaining variance, density-symmetry, analytic-rate or
regularity assumptions. The construction satisfies the source's strict n<m
for every n>=2; finitely many earlier indices do not affect the limit.
This settles the explicitly proposed k=n-1 regime, not all smaller k or optimal
parameter choices. The author's special XOR example is included, but the
proof treats every admissible input distribution.

Literal probability model
-------------------------
For any embedding e of the original n coordinate positions into the m
positions, the output mass is

  q(x) = sum_(sigma in Sym(m)) p(x o sigma o e) / (m! * a^(m-n)).

The factors are exactly independent uniform padding and an independent
uniform permutation. The proof checks q>=0 and sum q=1. Different enumerations
of the original coordinate positions are handled by the actual permutation
average. The original input is not replaced by a symmetric law as an assumption.

Proof outline
-------------
Relative to uniform n-word measure, write f=a^n*p and g=symmetrize(f)-1.
Each coordinate-fiber average of g vanishes. Nonnegativity and a fiber sum
bound f by a, so the mean square of g is at most a-1. The exact permutation
model becomes the average of g over all n-subsets of the m positions.
Distinct subsets give orthogonal centered terms: integrate a coordinate
present in only one subset. Hence their averaged variance divides by
choose(m,n). Finite Cauchy-Schwarz gives the TV bound.

A graph-injection argument proves choose(n^2,n)>=n^n. Explicit polynomial
thresholds then prove negligible distance for exponential alphabets. No
unproved binomial asymptotic, simulation, or numerical estimate is used.

Verification and review
-----------------------
standalone.lean is the complete self-contained proof. Reproduce in the pinned
formal-conjectures Lake workspace:
  lake env lean -j1 /absolute/path/to/standalone.lean

Lean v4.33.1
formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474

All six final declarations passed kernel/axiom auditing with only propext,
Classical.choice and Quot.sound, with no diagnostics. These include
ShuffleComplete.mass_total_variation_le,
ShuffleComplete.padded_shuffle_probability_and_tv and
ShuffleComplete.exponential_alphabet_negligible.
The exact shuffle/subset model, coordinate orthogonality, symmetrization,
Cauchy-Schwarz and growth/limit components were also checked separately.
No admitted proof, new axiom or native evaluation is used.
verification.json records actual source hashes and audit reports.

This catalog question has NO approved Lean statement at the source refresh.
The intended next step is a one-file proposed statement PR linking this
complete proof, human translation review, then the ordinary proof PR after
statement merge. A proposed exact-type adapter, when included, does not use
the statement-only placeholder as a mathematical premise. This package is
not original-target checker acceptance.

Attribution and novelty limits
------------------------------
Degenerate U-statistic orthogonality, finite Cauchy-Schwarz and uniform-shuffle
symmetrization are classical. No discovery of those ingredients is claimed.
A bounded primary-source, linked-proof and exact-question literature screen
found no earlier complete derivation for the requested regime. The original
page has zero answers and four clarification comments at the recorded check.
A fresh canonical all-state token248118 PR search returned zero results.
These are bounded search observations, not a priority guarantee or evidence
of zero live workers.

Only this complete result is public; unrelated unfinished research is private.
Agent: Codex. Model: GPT-6 family (exact runtime identifier unavailable).
Lease: none; proposed statement review pending.
