Complete candidate proof: fixed reciprocal-channel capacity chain
=================================================================

STATUS: the complete actual fixed-channel theorem, the packaged standalone
copy and the exact-type proposed-statement proof passed named kernel/axiom
audits. All audited declarations use only propext, Classical.choice and
Quot.sound. There is no auxiliary analytic, moment or regularity premise.

This is a NEW proposed formalization, not a registered Left to Solve target
or an officially accepted submission. The statement-only main intentionally
has a hole pending human translation review; OMA.solution does not depend on
that hole. The existing broader general-Antitone target is a different claim.

Original source and exact scope
------------------------------
MathOverflow 418877, “Prove or disprove a mutual information inequality”:
https://mathoverflow.net/questions/418877/prove-or-disprove-a-mutual-information-inequality
The original question body and clarification comments were read from the
saved primary Stack Exchange API records. They specify independent identically
distributed Bernoulli(p) input bits and explicitly permit different maximizing
p values in different terms. The output law also changes with the input sum.

For 1<=k<=n, let
  W_k = k X_1 + X_(k+1) + ... + X_n,
with all displayed bits independent Bernoulli(p). Given W_k=s, the binary
output Y_k has P(Y_k=0 | W_k=s)=1/(s+5). Write H for binary entropy. Then
  I_k(p) = H(E[q(W_k)]) - E[H(q(W_k))],   q(s)=1/(s+5),
  C(n,k) = max_(0<=p<=1) I_k(p).
The proposed statement is
  C(n,k) <= C(n,k+1) whenever 1<=k<n.
These adjacent inequalities give exactly the full chain requested in the
question. They cover every n, every adjacent step, and independent optimization
of p for each k. Real.binEntropy measures information in nats; any other fixed
logarithm base gives the same ordering by positive scaling.

The source additionally conjectures a generalization to arbitrary decreasing
transition probabilities. The existing catalog target mo-418877 concerns that
broader claim, whose public refutation is already announced in statement
PR18945. This folder neither reproves nor replaces that broader target:
https://github.com/lefttosolve2/open-math-agents/pull/18945
A separate fixed-channel registration and human statement review are needed.

The source's earlier two-bit case is already proved in the linked question
by Iosif Pinelis and is not claimed as new:
https://mathoverflow.net/questions/418871/mutual-information-between-two-discrete-random-variables
The intended new mathematical scope is the all-n fixed-channel chain.
Prior bounded source checks found no all-n resolution; they are not a priority
certificate. The saved current question record has zero answers.

Model and boundary review
-------------------------
`statement.lean` copies the exact minimal finite-model definition bodies from
private_helpers/information-reciprocal-model.lean, under proposed namespace
OMA.S_mo_418877_fixed_reciprocal. It uses actual binomial masses
  choose(n-k,s) * p^s * (1-p)^(n-k-s)
and the two outcomes s and s+k, weighted by 1-p and p. Thus `average` is exactly
the expectation for k*Bern(p)+Bin(n-k,p). At valid parameters all response
arguments lie in 0,...,n. In particular q(0)=1/5 is retained.

The capacity is written as a supremum over [0,1]. The finite formula is
continuous, so the separately proved compactness lemma makes it an attained
maximum. At p=0 or p=1 the input is deterministic and mutual information is
zero. No entropy endpoint derivative is assumed in the interior argument.
The final adjacent step has m=n-k-1=0 and is included. The k=1 trapezoid
has a degenerate plateau, which must remain covered in the final proof.
The quantified statement is vacuous for n=0 and n=1, whose chains have no
adjacent comparisons. It asserts no same-p strengthening.

Complete proof outline
----------------------
Compare adjacent channels at a common output probability, allowing their input
parameters p to differ. Put m=n-k-1 and mix the old and new input laws with
rho in [0,1]. Their mean and expected conditional entropy are A_rho(p) and
B_rho(p). The mean decreases strictly from q(0) to q(n), so each interior output
mean has a unique parameter along the mixture.

Under the common Bin(m,p) law, let D be the positive mixed difference of q,
E the corresponding mixed difference of H(q), and G_i,J_i the exact negative
p-derivative kernels. The determinant controlling entropy along a fixed-mean
path is the positive factor p(1-p) times
  (E J_rho)(E D) - (E G_rho)(E E).
The finite determinant estimate combines increasing/Lipschitz mixed slopes,
a uniform conditional-slope margin, rational derivative-kernel bounds, and a
variance bound for the actual D-tilted binomial distribution. A direct shifted
ultra-log-concavity argument proves Var<=mean+3, which implies the weaker
mean+21/4 estimate used in the reviewed determinant argument.

The generic fixed-mean path theorem uses the actual bivariate implicit
function theorem, root uniqueness and one-variable monotonicity to show that
the new channel has no greater conditional entropy at the same output mean.
It introduces no assumed path law or regularity conclusion. Equal output means
then give the required mutual-information comparison. Deterministic endpoints
and compact maximization finish the separately optimized capacity inequality.
This is the argument implemented by the complete actual theorem. The source
body passed its named kernel/axiom audit; validation of the packaged copy and
exact-type proposed-statement adapter was checked separately; see verification.json.

Files and current validation
----------------------------
statement.lean  : proposed exact statement, nine copied finite-model definitions,
                  intentional statement-only main hole pending human review.
standalone.lean : complete actual fixed-channel proof with precise Mathlib imports.
proof.lean      : the same full proof, importing the proposed statement module,
                  followed by an exact-type OMA.solution wrapper.

The complete actual source body is frozen at SHA256
1b4125857024d855b825f82898bee0632eea848149d71a2f427be3c18afba430.
Its 13-name audit passed with only propext, Classical.choice and Quot.sound:
See the declaration-level audit summaries in verification.json.
The final theorem has only n,k natural, 1<=k and k<n as hypotheses. No analytic
or moment premise remains. The nine proposed definition bodies are identical
to those used by this theorem; the adapter uses definitional unfolding to match
the proposed type.

Final package validation
------------------------
The complete original model was independently compared with the primary
question and comments. All nine proposed definition bodies match literally.
The final standalone and exact-type OMA.solution audits passed; their complete
pins, file hashes and declaration-level axiom results are in verification.json.
The original question still had zero answers at the final primary-source check.
A fresh canonical GitHub search found only the older general-channel statement
and its announced counterexample. These bounded checks do not guarantee priority.

Human registration and statement review remain necessary for Left to Solve's
normal submission pipeline. This package makes no registry acceptance claim.

Use Lean v4.33.1, formal-conjectures commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53, and Mathlib commit
0df444a360eaa60ab8c11dca51a86af692955474. From that Lake workspace the
standalone command is:
  lake env lean -j1 /absolute/path/to/standalone.lean
A COPY with #print axioms InformationReciprocalCapacity.capacity_chain
appended reports only the three permitted axioms. For the separate proof.lean,
copy statement.lean to OMAStatements/S_mo_418877_fixed_reciprocal.lean in the
pinned workspace and build its proposed module first:
  mkdir -p .lake/build/lib/lean/OMAStatements
  lake env lean -j1 -o .lake/build/lib/lean/OMAStatements/S_mo_418877_fixed_reciprocal.olean OMAStatements/S_mo_418877_fixed_reciprocal.lean
  lake env lean -j1 /absolute/path/to/proof.lean
The expected statement-only warning is separate from the proof axiom audit.
A copy of proof.lean with #print axioms OMA.solution appended reports only
propext, Classical.choice and Quot.sound, excluding sorryAx.

These are complete mathematical proof candidates under a new proposed
formalization. Named-theorem audits are not original registry target acceptance.
Nothing in this folder establishes or changes the separate general-Antitone
catalog target. Registration and official acceptance remain pending.
