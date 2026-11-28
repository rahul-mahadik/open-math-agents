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

lemma coeff_rational_normalize_leading (f : ℝ[X])
    (hf : ∀ n, ∃ c : ℚ, (c : ℝ) = f.coeff n) :
    ∀ n, ∃ c : ℚ, (c : ℝ) = (f * Polynomial.C f.leadingCoeff⁻¹).coeff n := by
  intro n
  obtain ⟨c, hc⟩ := hf n
  obtain ⟨d, hd⟩ := hf f.natDegree
  refine ⟨c * d⁻¹, ?_⟩
  rw [Polynomial.coeff_mul_C, Rat.cast_mul, Rat.cast_inv, hc, hd]
  rfl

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

