Checked supporting research artifacts

These files contain supporting lemmas, special cases, conditional reductions,
and a statement diagnostic. No original open conjecture is claimed solved.

- Green39: deterministic repair/greedy lemmas and exact fixed-template counts.
- Green28: rational fair-factor cases and a thin-factor exclusion whose first
  fractional coefficient is specifically at degree one. The unrestricted
  real-coefficient case remains open. The PMF bridge proves that if one finite
  marginal has rational probabilities and an independent sum is uniform, both
  marginals are uniform. It copies the pinned Green28/IsZeroOne definitions
  explicitly and adapts the accepted MO339137 bridge (credited in source);
  its self-contained Mathlib import audit passed. The *-original.lean variant
  now also passes a named audit against the actual original FC definitions.
  Sparse normalized factors1+cX^a+X^b now have checked bounds c<=1/2 for
  0<c<1 (Q monic for the all-gap reflection), and are excluded outright
  when a divides b, without requiring Q monic. See the exact hypotheses.
- CatchUp: strict win/loss certificate checker and finite counterexamples to
  external GE/T2 statements about arbitrary adjacent-pair unions. The original
  interval conjecture and site R1.H1/H2 remain open. The three *-original.lean
  variants now pass named helper audits against the actual original FC import, with no copied target declarations.
  Earlier copied-definition audits are retained separately as historical evidence.
  An all-even-start counterexample also rejects a parity-only GE repair.
  The high-deficit theorem proves a paired response for g >= number of pairs,
  with the stated lower bound on every start; small deficits remain outside it.
- Security LP: the old binary-dimension output promise is impossible; an
  already-pending corrected reduction supplies the repair route. This does
  not refute the security-game conjecture.
- Benford: the submitted reduction proves the cosine formula and both
  individual irrationalities, leaving mixed nonresonance and the analytic
  criterion. PR19627 passed the unchanged full local site checker against the
  original pinned import and exact type_of% target. Remote CI is separate.
  https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/19627
- Argmax: deterministic two-sided survival transport and profile-shift lemmas.
  Conditional reduction PR20394 passed the unchanged full local site checker;
  The profile integral also has checked explicit upper/lower tail bounds;
  finite convolution and factorial-weighted scalar bounds are checked too.
  Finite Gaussian product tilt, arbitrary measurable event tilt, and the
  positive-prefix survival tilt are now proved with actual Mathlib measures.
  The actual pre-Brownian unit-increment law and positive sampled-values
  survival tilt are now checked, uniformly over all probability-space versions.
  Cyclic rotation, its probability inequality, the Gaussian endpoint law and
  endpoint tail estimate now yield an explicit survival lower bound
  c_d*exp(-d^2*n/2)/(1+n)^(3/2), uniformly over actual pre-Brownian versions.
  A finite barrier and uniform positive probability of staying nonpositive at
  every positive integer are also checked for negative drift. Weak and strict
  sampled negative-survival events now agree almost surely by Gaussian
  non-atomicity at countably many positive integer times. Their uniform positive
  probability is checked. Reversing the finite increments now proves the exact
  equality of finite past-record and canonical positive-survival probabilities.
  A zero-total canonical rotation cut is checked too; the finite weighted
  counting bijection needed for the upper bound is still open.
  The actual atom comparison r_d^2*p_n <= P(D=n), n>0, is now checked
  uniformly over all qualifying processes and maximizers. The survival upper
  bound and continuous-maximizer estimates remain open.
  The original Brownian/random-walk probability estimates are not proved.
  https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20394

Use the exact Lean v4.33.1 and pinned Mathlib described in research-infra.
Named axioms audits use only propext, Classical.choice and Quot.sound.
The copied recurrence definitions in narrow check files are explicitly marked;
helper verification is distinct from full target acceptance by the site.

These are standalone audit files. Several copy the same pinned declarations
and reuse namespaces, so check each file separately. The *-original.lean
CatchUp variants directly use the imported pinned declarations.
