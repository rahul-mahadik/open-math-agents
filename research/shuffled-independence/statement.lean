import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Shuffling an almost fully independent block among independent uniform coordinates

Proposed formalization of the k = n - 1 regime explicitly raised in
MathOverflow 248118, by untitled459, 23 August 2016.
https://mathoverflow.net/questions/248118

Status: proposed statement awaiting human translation review; no approved
Lean statement for this registered question existed when this file was written.
The single `sorry` below is the intentional statement placeholder. A separate
exact-type adapter proves the proposition without using that placeholder.

The original n-coordinate block has an arbitrary probability mass function p;
no symmetry under coordinate permutations is assumed. Each marginal on n-1
coordinates is the uniform product law. Append n^2-n independent uniform
coordinates, independent of the entire original block, and apply an independent
uniform permutation of all n^2 positions. The formula shuffledMass is exactly
its probability mass function: the numerator averages the original block law
over all permutations, and the denominator accounts for the factorial number
of permutations and the independent uniform padding.

The result states that, for alphabet sizes at most exp(C*n), the half-L1 total
variation distance to the uniform product law vanishes faster than every
inverse polynomial. This formalizes the source's specified n-1-wise regime;
it does not characterize all smaller k. For every n>=2, the padding length
n^2 is strictly larger than n, as required in the source. The finitely many
initial indices do not affect the limit.
-/

namespace OMA.S_mo_248118

open Filter
open scoped BigOperators Topology

/-- The first n positions inside a word of length n^2. -/
def firstCoordinates (n : ℕ) : Fin n ↪ Fin (n^2) :=
  Fin.castLEEmb (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) n)

/-- Mass after independent uniform padding to length n^2 and uniform shuffling. -/
noncomputable def shuffledMass {n a : ℕ} (p : (Fin n → Fin a) → ℝ)
    (x : Fin (n^2) → Fin a) : ℝ :=
  (∑ σ : Equiv.Perm (Fin (n^2)), p (fun i => x (σ (firstCoordinates n i)))) /
    (((n^2).factorial : ℝ) * (a : ℝ)^(n^2-n))

/-- Half of the L1 distance from the uniform product mass on words of length m. -/
noncomputable def halfL1Uniform {m a : ℕ} (q : (Fin m → Fin a) → ℝ) : ℝ :=
  (∑ x : Fin m → Fin a, |q x - 1 / (a : ℝ)^m|) / 2

/-- The source's almost-full-independence and exponential-alphabet regime. -/
theorem main :
    ∀ (a : ℕ → ℕ) (C : ℝ) (p : ∀ n : ℕ, (Fin n → Fin (a n)) → ℝ),
      (∀ n, 1 ≤ a n) →
      (∀ n, 1 ≤ n → (a n : ℝ) ≤ Real.exp (C*(n : ℝ))) →
      (∀ n, 1 ≤ n → ∀ x, 0 ≤ p n x) →
      (∀ n, 1 ≤ n → ∑ x, p n x = 1) →
      (∀ n, 1 ≤ n → ∀ i x,
        ∑ v : Fin (a n), p n (Function.update x i v) = 1 / (a n : ℝ)^(n-1)) →
      ∀ d : ℕ, Tendsto
        (fun n : ℕ => (n : ℝ)^d * halfL1Uniform (shuffledMass (p n)))
        atTop (𝓝 0) := by
  sorry

end OMA.S_mo_248118
