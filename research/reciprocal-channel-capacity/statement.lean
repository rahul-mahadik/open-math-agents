import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Nat.Choose.Basic

/-!
Proposed exact formalization of the fixed reciprocal-channel
question in MathOverflow 418877, “Prove or disprove a mutual information
inequality”, https://mathoverflow.net/questions/418877/ .
Not registered or accepted by Left to Solve. Complete audited proofs are
included in this package. The sole intentional statement hole is `main`.

For independent Bernoulli(p) bits, W_k = k*X_1 + X_(k+1) + ... + X_n has
law k*Bern(p) + Bin(n-k,p). The conditional probability of output Y=0 is
q(s)=1/(s+5), including q(0)=1/5. Thus I(W_k;Y) is exactly the binary-entropy
finite formula below. Real.binEntropy uses natural logarithms; changing the
entropy base multiplies all terms by the same positive constant.

Each capacity maximizes independently over p in [0,1]; no common-p inequality
is asserted. The adjacent comparisons are equivalent to the original finite
chain. The natural-number domain 1<=k<n includes its final step k=n-1, and
n=0 or n=1 has no adjacent comparison. This statement concerns the specified
reciprocal channel only. The existing general-Antitone registry statement is
a different claim and is not modified here.
-/

open Finset Set
open scoped BigOperators

namespace OMA.S_mo_418877_fixed_reciprocal

noncomputable def q (s : ℕ) : ℝ := 1 / (5 + (s : ℝ))

noncomputable def binomialWeight (m j : ℕ) (p : ℝ) : ℝ :=
  (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)

noncomputable def weightedMean (m : ℕ) (w f : ℕ → ℝ) : ℝ :=
  ∑ s ∈ range (m + 1), w s * f s

noncomputable def expectation (m : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  weightedMean m (fun s => binomialWeight m s p) f

noncomputable def average (n k : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  expectation (n - k) p (fun s => (1 - p) * f s + p * f (k + s))

noncomputable def inputMean (n k : ℕ) (p : ℝ) : ℝ := average n k p q

noncomputable def inputEntropyMean (n k : ℕ) (p : ℝ) : ℝ :=
  average n k p (fun s => Real.binEntropy (q s))

noncomputable def information (n k : ℕ) (p : ℝ) : ℝ :=
  Real.binEntropy (inputMean n k p) - inputEntropyMean n k p

noncomputable def capacity (n k : ℕ) : ℝ :=
  sSup (information n k '' Icc (0 : ℝ) 1)

/-- Adjacent separately optimized capacities for the original fixed channel.
The source question's full finite chain follows by iterating these inequalities. -/
theorem main : ∀ n k : ℕ, 1 ≤ k → k < n →
    capacity n k ≤ capacity n (k + 1) := by
  sorry

end OMA.S_mo_418877_fixed_reciprocal
