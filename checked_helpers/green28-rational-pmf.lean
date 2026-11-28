import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

open scoped Polynomial BigOperators

namespace Green28Rational

lemma coeff_le_product_shift (P Q : ℚ[X]) (hQ : Q.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i) (i : ℕ) :
    P.coeff i ≤ (P * Q).coeff (i + Q.natDegree) := by
  have hsingle : P.coeff i * Q.coeff Q.natDegree ≤
      (P * Q).coeff (i + Q.natDegree) := by
    rw [Polynomial.coeff_mul]
    exact Finset.single_le_sum
      (fun (j : ℕ × ℕ) _ => mul_nonneg (hp j.1) (hq j.2))
      (Finset.mem_antidiagonal.mpr rfl :
        (i, Q.natDegree) ∈ Finset.antidiagonal (i + Q.natDegree))
  simpa only [hQ.coeff_natDegree, mul_one] using hsingle

lemma coeff_le_one (P Q : ℚ[X]) (hQ : Q.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hflat : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) (i : ℕ) :
    P.coeff i ≤ 1 := by
  apply (coeff_le_product_shift P Q hQ hp hq i).trans
  rcases hflat (i + Q.natDegree) with h | h <;> rw [h] <;> norm_num

lemma monic_rat_factors_lift (P Q : ℚ[X]) (hP : P.Monic) (hQ : Q.Monic)
    (hflat : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∃ A : ℤ[X], A.map (algebraMap ℤ ℚ) = P) ∧
      (∃ B : ℤ[X], B.map (algebraMap ℤ ℚ) = Q) := by
  have hlift : P * Q ∈ Polynomial.lifts (algebraMap ℤ ℚ) := by
    apply (Polynomial.lifts_iff_coeff_lifts _).mpr
    intro i
    rcases hflat i with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  obtain ⟨R, hR, _, hRmonic⟩ :=
    Polynomial.lifts_and_degree_eq_and_monic hlift (hP.mul hQ)
  constructor
  · have hdvd : P ∣ R.map (algebraMap ℤ ℚ) := by
      rw [hR]
      exact dvd_mul_right P Q
    obtain ⟨A, hA⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hRmonic hdvd
    exact ⟨A, by simpa [hP.leadingCoeff] using hA⟩
  · have hdvd : Q ∣ R.map (algebraMap ℤ ℚ) := by
      rw [hR]
      exact dvd_mul_left Q P
    obtain ⟨B, hB⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hRmonic hdvd
    exact ⟨B, by simpa [hQ.leadingCoeff] using hB⟩

theorem rational_fair_factors (P Q : ℚ[X]) (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hflat : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := monic_rat_factors_lift P Q hP hQ hflat
  have hcoeffA (i : ℕ) : (A.coeff i : ℚ) = P.coeff i := by
    simpa using congrArg (fun R : ℚ[X] => R.coeff i) hA
  have hcoeffB (i : ℕ) : (B.coeff i : ℚ) = Q.coeff i := by
    simpa using congrArg (fun R : ℚ[X] => R.coeff i) hB
  constructor
  · intro i
    have hlow : (0 : ℤ) ≤ A.coeff i := by exact_mod_cast (hcoeffA i).symm ▸ hp i
    have hhigh : A.coeff i ≤ (1 : ℤ) := by
      exact_mod_cast (hcoeffA i).symm ▸ coeff_le_one P Q hQ hp hq hflat i
    have hzeroone : A.coeff i = 0 ∨ A.coeff i = 1 := by omega
    rcases hzeroone with h | h
    · left; rw [← hcoeffA, h]; norm_num
    · right; rw [← hcoeffA, h]; norm_num
  · intro i
    have hflat' : ∀ i, (Q * P).coeff i = 0 ∨ (Q * P).coeff i = 1 := by
      simpa only [mul_comm] using hflat
    have hlow : (0 : ℤ) ≤ B.coeff i := by exact_mod_cast (hcoeffB i).symm ▸ hq i
    have hhigh : B.coeff i ≤ (1 : ℤ) := by
      exact_mod_cast (hcoeffB i).symm ▸ coeff_le_one Q P hP hq hp hflat' i
    have hzeroone : B.coeff i = 0 ∨ B.coeff i = 1 := by omega
    rcases hzeroone with h | h
    · left; rw [← hcoeffB, h]; norm_num
    · right; rw [← hcoeffB, h]; norm_num

lemma coeff_le_one_of_constant_one (P Q : ℚ[X]) (hQ : Q.coeff 0 = 1)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hflat : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) (i : ℕ) :
    P.coeff i ≤ 1 := by
  have hsingle : P.coeff i * Q.coeff 0 ≤ (P * Q).coeff (i + 0) := by
    rw [Polynomial.coeff_mul]
    exact Finset.single_le_sum
      (fun (j : ℕ × ℕ) _ => mul_nonneg (hp j.1) (hq j.2))
      (Finset.mem_antidiagonal.mpr rfl : (i, 0) ∈ Finset.antidiagonal (i + 0))
  have hcoeff : P.coeff i ≤ (P * Q).coeff i := by simpa [hQ] using hsingle
  apply hcoeff.trans
  rcases hflat i with h | h <;> rw [h] <;> norm_num

theorem rational_normalized_fair_factors (P Q : ℚ[X])
    (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hflat : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  have hPne : P ≠ 0 := by intro h; simpa [h] using hP0
  have hQne : Q ≠ 0 := by intro h; simpa [h] using hQ0
  have hPnonneg : 0 ≤ P.leadingCoeff := hp P.natDegree
  have hQnonneg : 0 ≤ Q.leadingCoeff := hq Q.natDegree
  have hPpos : 0 < P.leadingCoeff :=
    lt_of_le_of_ne hPnonneg (Polynomial.leadingCoeff_ne_zero.mpr hPne).symm
  have hQpos : 0 < Q.leadingCoeff :=
    lt_of_le_of_ne hQnonneg (Polynomial.leadingCoeff_ne_zero.mpr hQne).symm
  have hflat' : ∀ i, (Q * P).coeff i = 0 ∨ (Q * P).coeff i = 1 := by
    simpa only [mul_comm] using hflat
  have hPone : P.leadingCoeff ≤ 1 := coeff_le_one_of_constant_one P Q hQ0 hp hq hflat P.natDegree
  have hQone : Q.leadingCoeff ≤ 1 := coeff_le_one_of_constant_one Q P hP0 hq hp hflat' Q.natDegree
  have htop : P.leadingCoeff * Q.leadingCoeff = 1 := by
    have h := hflat (P.natDegree + Q.natDegree)
    rw [Polynomial.natDegree_add_coeff_mul] at h
    rcases h with h | h
    · exact False.elim ((mul_pos hPpos hQpos).ne' h)
    · exact h
  have hPmonic : P.Monic := by
    apply le_antisymm hPone
    have h := mul_le_mul_of_nonneg_left hQone hPnonneg
    simpa [htop] using h
  have hQmonic : Q.Monic := by
    apply le_antisymm hQone
    have h := mul_le_mul_of_nonneg_right hPone hQnonneg
    simpa [htop] using h
  exact rational_fair_factors P Q hPmonic hQmonic hp hq hflat

theorem real_rational_fair_factors (P Q : ℝ[X]) (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hflat : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hPrat : ∀ i, ∃ a : ℚ, (a : ℝ) = P.coeff i)
    (hQrat : ∀ i, ∃ a : ℚ, (a : ℝ) = Q.coeff i) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  have hPlift : P ∈ Polynomial.lifts (Rat.castHom ℝ) :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr hPrat
  have hQlift : Q ∈ Polynomial.lifts (Rat.castHom ℝ) :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr hQrat
  obtain ⟨A, hA⟩ := (Polynomial.mem_lifts P).mp hPlift
  obtain ⟨B, hB⟩ := (Polynomial.mem_lifts Q).mp hQlift
  have hAc (i : ℕ) : (A.coeff i : ℝ) = P.coeff i := by
    simpa using congrArg (fun R : ℝ[X] => R.coeff i) hA
  have hBc (i : ℕ) : (B.coeff i : ℝ) = Q.coeff i := by
    simpa using congrArg (fun R : ℝ[X] => R.coeff i) hB
  have hAm : A.Monic := Polynomial.monic_of_injective (Rat.castHom ℝ).injective
    (by simpa only [hA] using hP)
  have hBm : B.Monic := Polynomial.monic_of_injective (Rat.castHom ℝ).injective
    (by simpa only [hB] using hQ)
  have hAnn : ∀ i, 0 ≤ A.coeff i := by
    intro i
    exact_mod_cast (hAc i).symm ▸ hp i
  have hBnn : ∀ i, 0 ≤ B.coeff i := by
    intro i
    exact_mod_cast (hBc i).symm ▸ hq i
  have hAB : (A * B).map (Rat.castHom ℝ) = P * Q := by
    rw [Polynomial.map_mul, hA, hB]
  have hABc (i : ℕ) : ((A * B).coeff i : ℝ) = (P * Q).coeff i := by
    have h := congrArg (fun R : ℝ[X] => R.coeff i) hAB
    rw [Polynomial.coeff_map] at h
    exact h
  have hABflat : ∀ i, (A * B).coeff i = 0 ∨ (A * B).coeff i = 1 := by
    intro i
    rcases hflat i with h | h
    · left; exact_mod_cast (hABc i).trans h
    · right; exact_mod_cast (hABc i).trans h
  obtain ⟨hA01, hB01⟩ := rational_fair_factors A B hAm hBm hAnn hBnn hABflat
  constructor
  · intro i
    rcases hA01 i with h | h
    · left; rw [← hAc, h]; norm_num
    · right; rw [← hAc, h]; norm_num
  · intro i
    rcases hB01 i with h | h
    · left; rw [← hBc, h]; norm_num
    · right; rw [← hBc, h]; norm_num

theorem real_one_rational_fair_factors (P Q : ℝ[X]) (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hflat : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hPrat : ∀ i, ∃ a : ℚ, (a : ℝ) = P.coeff i) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  have hPlift : P ∈ Polynomial.lifts (Rat.castHom ℝ) :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr hPrat
  obtain ⟨A, hA⟩ := (Polynomial.mem_lifts P).mp hPlift
  have hAm : A.Monic := Polynomial.monic_of_injective (Rat.castHom ℝ).injective
    (by simpa only [hA] using hP)
  have hRlift : P * Q ∈ Polynomial.lifts (Rat.castHom ℝ) := by
    apply (Polynomial.lifts_iff_coeff_lifts _).mpr
    intro i
    rcases hflat i with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  obtain ⟨R, hR⟩ := (Polynomial.mem_lifts (P * Q)).mp hRlift
  have hB : (R /ₘ A).map (Rat.castHom ℝ) = Q := by
    rw [Polynomial.map_divByMonic _ hAm, hR, hA]
    exact Polynomial.mul_divByMonic_cancel_left Q hP
  have hQrat : ∀ i, ∃ a : ℚ, (a : ℝ) = Q.coeff i := by
    intro i
    refine ⟨(R /ₘ A).coeff i, ?_⟩
    simpa using congrArg (fun T : ℝ[X] => T.coeff i) hB
  exact real_rational_fair_factors P Q hP hQ hp hq hflat hPrat hQrat

end Green28Rational

/- Pinned Green28 and Mathoverflow339137 definitions, copied exactly for a minimal-import check. -/
namespace Green28

def IsUniformOnSupport (X : PMF ℤ) : Prop :=
  ∃ (s : Finset ℤ) (hs : s.Nonempty), X = PMF.uniformOfFinset s hs

noncomputable def indepSum (X Y : PMF ℤ) : PMF ℤ := do
  let x ← X
  let y ← Y
  PMF.pure (x + y)

end Green28

namespace Mathoverflow339137

def IsZeroOne (P : ℝ[X]) := P.coeffs ⊆ {1}

end Mathoverflow339137

open scoped Polynomial ENNReal

/- PMF bridge helpers reused with provenance from the merged proof by @koolkao:
proofs/Mathoverflow339137.mathoverflow_339137_probabilistic.lean. -/
namespace OMA.MO339137

open Polynomial Mathoverflow339137 Green28

theorem unif_apply {s : Finset ℤ} (hs : s.Nonempty) (a : ℤ) :
    PMF.uniformOfFinset s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := by
  classical
  convert PMF.uniformOfFinset_apply hs a

theorem isZeroOne_iff (P : ℝ[X]) : IsZeroOne P ↔ ∀ n, P.coeff n ≠ 0 → P.coeff n = 1 := by
  constructor
  · intro h n hn
    have : P.coeff n ∈ P.coeffs := Polynomial.coeff_mem_coeffs hn
    simpa using h this
  · intro h c hc
    obtain ⟨n, hn, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
    simpa using h n (Polynomial.mem_support_iff.mp hn)

theorem nonneg_iff (P : ℝ[X]) : (∀ c ∈ P.coeffs, 0 ≤ c) ↔ ∀ n, 0 ≤ P.coeff n := by
  constructor
  · intro h n
    by_cases hn : P.coeff n = 0
    · simp [hn]
    · exact h _ (Polynomial.coeff_mem_coeffs hn)
  · intro h c hc
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
    exact h n

theorem uniform_eq {U : PMF ℤ} (h : IsUniformOnSupport U) {z w : ℤ} (hz : U z ≠ 0)
    (hw : U w ≠ 0) : U z = U w := by
  classical
  obtain ⟨s, hs, rfl⟩ := h
  rw [unif_apply] at hz hw ⊢
  rw [unif_apply]
  split_ifs at hz hw ⊢ <;> simp_all

theorem uniform_of_const {U : PMF ℤ} (hfin : U.support.Finite) (κ : ℝ≥0∞)
    (h : ∀ z, U z ≠ 0 → U z = κ) : IsUniformOnSupport U := by
  classical
  set S := hfin.toFinset with hS
  have hSne : S.Nonempty := by
    obtain ⟨x, hx⟩ := U.support_nonempty
    exact ⟨x, by simpa [hS] using hx⟩
  have hmem : ∀ z, z ∈ S ↔ U z ≠ 0 := fun z => by simp [hS]
  have hsum : (S.card : ℝ≥0∞) * κ = 1 := by
    rw [← U.tsum_coe, tsum_eq_sum (s := S) (fun z hz => by
      by_contra h'; exact hz ((hmem z).2 h'))]
    rw [Finset.sum_congr rfl (fun z hz => h z ((hmem z).1 hz))]
    simp
  have hκ : κ = (S.card : ℝ≥0∞)⁻¹ :=
    ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hsum)
  refine ⟨S, hSne, PMF.ext fun z => ?_⟩
  rw [unif_apply]
  split_ifs with hz
  · rw [h z ((hmem z).1 hz), hκ]
  · by_contra h'; exact hz ((hmem z).2 h')

theorem indepSum_apply (X Y : PMF ℤ) (z : ℤ) :
    indepSum X Y z = ∑' x, X x * Y (z - x) := by
  simp only [indepSum]
  show (X.bind fun x => Y.bind fun y => PMF.pure (x + y)) z = _
  rw [PMF.bind_apply]
  refine tsum_congr fun x => ?_
  rw [PMF.bind_apply, tsum_eq_single (z - x)]
  · simp
  · intro y hy
    rw [PMF.pure_apply, if_neg (by omega), mul_zero]

theorem indepSum_nat (X Y : PMF ℤ) (a b : ℤ) (hX : ∀ x < a, X x = 0) (hY : ∀ y < b, Y y = 0)
    (n : ℕ) : indepSum X Y (a + b + n) =
      ∑ i ∈ Finset.range (n + 1), X (a + i) * Y (b + ((n - i : ℕ) : ℤ)) := by
  rw [indepSum_apply]
  rw [tsum_eq_sum (s := (Finset.range (n + 1)).image (fun i : ℕ => a + (i : ℤ)))]
  · rw [Finset.sum_image (fun i _ j _ h => by simpa using h)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    congr 2
    push_cast [this]
    ring
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hx
    by_cases hxa : x < a
    · simp [hX x hxa]
    · have : a + n < x := by
        by_contra h'
        exact hx (x - a).toNat (by omega) (by omega)
      have hy := hY (a + b + n - x) (by omega)
      simp [hy]

theorem indepSum_neg (X Y : PMF ℤ) (hX : ∀ x < 0, X x = 0) (hY : ∀ y < 0, Y y = 0) (z : ℤ)
    (hz : z < 0) : indepSum X Y z = 0 := by
  rw [indepSum_apply, ENNReal.tsum_eq_zero]
  intro x
  by_cases hx : x < 0
  · simp [hX x hx]
  · have hy := hY (z - x) (by omega)
    simp [hy]

/-- polynomial with prescribed coefficients -/
theorem coeff_sum (f : ℕ → ℝ) (N : ℕ) (hf : ∀ i, N ≤ i → f i = 0) (n : ℕ) :
    (∑ i ∈ Finset.range N, C (f i) * X ^ i).coeff n = f n := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · exact (hf n (by omega)).symm

theorem shift_poly (X : PMF ℤ) (hfin : X.support.Finite) :
    ∃ a : ℤ, ∃ p : ℝ[X], (∀ x < a, X x = 0) ∧ (∀ n : ℕ, p.coeff n = (X (a + n)).toReal) ∧
      p ≠ 0 := by
  obtain ⟨a, ha⟩ := hfin.bddBelow
  obtain ⟨B, hB⟩ := hfin.bddAbove
  have hlo : ∀ x < a, X x = 0 := fun x hx => by
    by_contra h
    have := ha ((PMF.mem_support_iff X x).2 h); omega
  have hhi : ∀ x, B < x → X x = 0 := fun x hx => by
    by_contra h
    have := hB ((PMF.mem_support_iff X x).2 h); omega
  set N := (B - a + 1).toNat
  refine ⟨a, ∑ i ∈ Finset.range N, C (X (a + i)).toReal * Polynomial.X ^ i, hlo, ?_, ?_⟩
  · intro n
    refine coeff_sum _ N (fun i hi => ?_) n
    rw [hhi _ (by omega)]; rfl
  · intro hp
    obtain ⟨x, hx⟩ := X.support_nonempty
    have hxa : a ≤ x := ha hx
    have hc := coeff_sum (fun i => (X (a + i)).toReal) N (fun i hi => by
      rw [hhi _ (by omega)]; rfl) (x - a).toNat
    rw [hp, Polynomial.coeff_zero] at hc
    have hx' : a + ((x - a).toNat : ℤ) = x := by omega
    simp only [hx'] at hc
    have := (ENNReal.toReal_eq_zero_iff _).1 hc.symm
    rcases this with h | h
    · exact (PMF.mem_support_iff X x).1 hx h
    · exact PMF.apply_ne_top X x h

/-- From a zero-one normalized shift polynomial, the PMF is uniform. -/
theorem uniform_of_zeroOne (X : PMF ℤ) (hfin : X.support.Finite) (a : ℤ) (p : ℝ[X])
    (hlo : ∀ x < a, X x = 0) (hp : ∀ n : ℕ, p.coeff n = (X (a + n)).toReal) (α : ℝ)
    (hα : 0 < α) (h01 : IsZeroOne (p * C α⁻¹)) : IsUniformOnSupport X := by
  rw [isZeroOne_iff] at h01
  refine uniform_of_const hfin (ENNReal.ofReal α) fun z hz => ?_
  have hza : a ≤ z := by by_contra h; exact hz (hlo z (by omega))
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = a + n := ⟨(z - a).toNat, by omega⟩
  have hreal : (X (a + n)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨hz, PMF.apply_ne_top _ _⟩
  have hc : (p * C α⁻¹).coeff n = (X (a + n)).toReal * α⁻¹ := by
    rw [Polynomial.coeff_mul_C, hp]
  have h1 := h01 n (by rw [hc]; exact mul_ne_zero hreal (inv_ne_zero hα.ne'))
  rw [hc] at h1
  have : (X (a + n)).toReal = α := by
    field_simp at h1; linarith
  rw [← this, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]


theorem one_rational_marginal_uniform (X Y : PMF ℤ)
    (hXrat : ∀ z, ∃ c : ℚ, (c : ℝ) = (X z).toReal)
    (hX : X.support.Finite) (hY : Y.support.Finite)
    (hU : Green28.IsUniformOnSupport (Green28.indepSum X Y)) :
    Green28.IsUniformOnSupport X ∧ Green28.IsUniformOnSupport Y := by
  obtain ⟨a, p, hpa, hpc, hp0⟩ := shift_poly X hX
  obtain ⟨b, q, hqb, hqc, hq0⟩ := shift_poly Y hY
  have hpnn : ∀ n, 0 ≤ p.coeff n := fun n => by rw [hpc]; exact ENNReal.toReal_nonneg
  have hqnn : ∀ n, 0 ≤ q.coeff n := fun n => by rw [hqc]; exact ENNReal.toReal_nonneg
  set α := p.leadingCoeff
  set β := q.leadingCoeff
  have hα : 0 < α := lt_of_le_of_ne (hpnn _) (Ne.symm (leadingCoeff_ne_zero.2 hp0))
  have hβ : 0 < β := lt_of_le_of_ne (hqnn _) (Ne.symm (leadingCoeff_ne_zero.2 hq0))
  have hPm : (p * C α⁻¹).Monic := Polynomial.monic_mul_leadingCoeff_inv hp0
  have hQm : (q * C β⁻¹).Monic := Polynomial.monic_mul_leadingCoeff_inv hq0
  have hPnn : ∀ n, 0 ≤ (p * C α⁻¹).coeff n := fun n => by
    rw [Polynomial.coeff_mul_C]; exact mul_nonneg (hpnn n) (inv_nonneg.2 hα.le)
  have hQnn : ∀ n, 0 ≤ (q * C β⁻¹).coeff n := fun n => by
    rw [Polynomial.coeff_mul_C]; exact mul_nonneg (hqnn n) (inv_nonneg.2 hβ.le)
  -- coefficients of the product
  have hpq : ∀ n : ℕ, (p * q).coeff n = (indepSum X Y (a + b + n)).toReal := by
    intro n
    rw [indepSum_nat X Y a b hpa hqb n, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ENNReal.toReal_sum
        (fun i _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpc, hqc, ENNReal.toReal_mul]
  have hR : (p * C α⁻¹) * (q * C β⁻¹) = (p * q) * C (α⁻¹ * β⁻¹) := by
    rw [C_mul]; ring
  have hRm : ((p * C α⁻¹) * (q * C β⁻¹)).Monic := hPm.mul hQm
  have hR01 : IsZeroOne ((p * C α⁻¹) * (q * C β⁻¹)) := by
    rw [isZeroOne_iff]
    intro n hn
    have key : ∀ m, ((p * C α⁻¹) * (q * C β⁻¹)).coeff m ≠ 0 →
        ((p * C α⁻¹) * (q * C β⁻¹)).coeff m =
          (indepSum X Y (a + b + n)).toReal * (α⁻¹ * β⁻¹) := by
      intro m hm
      rw [hR, Polynomial.coeff_mul_C, hpq] at hm ⊢
      have hm' : (indepSum X Y (a + b + m)).toReal ≠ 0 := left_ne_zero_of_mul hm
      have hn' : (indepSum X Y (a + b + n)) ≠ 0 := by
        rw [hR, Polynomial.coeff_mul_C, hpq] at hn
        exact fun h => left_ne_zero_of_mul hn (by rw [h]; rfl)
      rw [uniform_eq hU (fun h => hm' (by rw [h]; rfl)) hn']
    have h1 := key _ (by rw [hRm.coeff_natDegree]; exact one_ne_zero)
    rw [hRm.coeff_natDegree] at h1
    rw [key n hn, ← h1]
  have hprat : ∀ n, ∃ c : ℚ, (c : ℝ) = p.coeff n := fun n => by
    rw [hpc]; exact hXrat (a + n)
  have normalize_rat (f : ℝ[X])
      (hf : ∀ n, ∃ c : ℚ, (c : ℝ) = f.coeff n) :
      ∀ n, ∃ c : ℚ, (c : ℝ) = (f * C f.leadingCoeff⁻¹).coeff n := by
    intro n
    obtain ⟨c, hc⟩ := hf n
    obtain ⟨d, hd⟩ := hf f.natDegree
    refine ⟨c * d⁻¹, ?_⟩
    rw [Polynomial.coeff_mul_C, Rat.cast_mul, Rat.cast_inv, hc, hd]
    rfl
  have hflat : ∀ n, ((p * C α⁻¹) * (q * C β⁻¹)).coeff n = 0 ∨
      ((p * C α⁻¹) * (q * C β⁻¹)).coeff n = 1 := by
    intro n
    by_cases h : ((p * C α⁻¹) * (q * C β⁻¹)).coeff n = 0
    · exact Or.inl h
    · exact Or.inr ((isZeroOne_iff _).mp hR01 n h)
  obtain ⟨hP01, hQ01⟩ := Green28Rational.real_one_rational_fair_factors
    (p * C α⁻¹) (q * C β⁻¹) hPm hQm hPnn hQnn hflat
    (normalize_rat p hprat)
  have h1 : IsZeroOne (p * C α⁻¹) :=
    (isZeroOne_iff _).mpr fun n hn => (hP01 n).resolve_left hn
  have h2 : IsZeroOne (q * C β⁻¹) :=
    (isZeroOne_iff _).mpr fun n hn => (hQ01 n).resolve_left hn
  exact ⟨uniform_of_zeroOne X hX a p hpa hpc α hα h1,
    uniform_of_zeroOne Y hY b q hqb hqc β hβ h2⟩


end OMA.MO339137

