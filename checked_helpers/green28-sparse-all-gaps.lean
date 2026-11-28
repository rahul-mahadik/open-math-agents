import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Basic

open scoped Polynomial

/- A necessary coefficient bound for a genuinely sparse factor with an arbitrary first gap.
This does not prove that every three-term factor is fair; it rules out c>1/2 when 2a<b. -/
namespace Green28SparseFirstGap

lemma sparse_product_coeff (Q : ℝ[X]) (c : ℝ) (a b n : ℕ) :
    (((1 : ℝ[X]) + Polynomial.C c * Polynomial.X ^ a + Polynomial.X ^ b) * Q).coeff n =
      Q.coeff n + c * (if a ≤ n then Q.coeff (n - a) else 0) +
        (if b ≤ n then Q.coeff (n - b) else 0) := by
  simp only [add_mul, one_mul, mul_assoc, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']

lemma sparse_fraction_le_half (Q : ℝ[X]) (c : ℝ) (a b : ℕ)
    (ha : 0 < a) (hab : 2 * a < b) (hc : 0 < c) (hc1 : c < 1)
    (hq0 : Q.coeff 0 = 1) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hflat : ∀ n,
      (((1 : ℝ[X]) + Polynomial.C c * Polynomial.X ^ a + Polynomial.X ^ b) * Q).coeff n = 0 ∨
      (((1 : ℝ[X]) + Polynomial.C c * Polynomial.X ^ a + Polynomial.X ^ b) * Q).coeff n = 1) :
    c ≤ 1 / 2 := by
  let R := ((1 : ℝ[X]) + Polynomial.C c * Polynomial.X ^ a + Polynomial.X ^ b) * Q
  have hflatR : ∀ n, R.coeff n = 0 ∨ R.coeff n = 1 := hflat
  have hle (n : ℕ) : R.coeff n ≤ 1 := by
    rcases hflatR n with h | h
    · simp [h]
    · simp [h]
  have ra : R.coeff a = Q.coeff a + c := by
    dsimp only [R]
    rw [sparse_product_coeff]
    simp [show ¬ b ≤ a by omega, hq0]
  have r2a : R.coeff (2 * a) = Q.coeff (2 * a) + c * Q.coeff a := by
    dsimp only [R]
    rw [sparse_product_coeff]
    simp [show a ≤ 2 * a by omega, show ¬ b ≤ 2 * a by omega,
      show 2 * a - a = a by omega]
  have rb : R.coeff b = Q.coeff b + c * Q.coeff (b - a) + 1 := by
    dsimp only [R]
    rw [sparse_product_coeff]
    simp [show a ≤ b by omega, hq0]
  have rba : R.coeff (b + a) = Q.coeff (b + a) + c * Q.coeff b + Q.coeff a := by
    dsimp only [R]
    rw [sparse_product_coeff]
    simp [show a ≤ b + a by omega, show b ≤ b + a by omega]
  have rbaa : R.coeff (b + 2 * a) = Q.coeff (b + 2 * a) +
      c * Q.coeff (b + a) + Q.coeff (2 * a) := by
    dsimp only [R]
    rw [sparse_product_coeff]
    simp [show a ≤ b + 2 * a by omega, show b ≤ b + 2 * a by omega,
      show b + 2 * a - a = b + a by omega]
  have hqa : Q.coeff a = 1 - c := by
    have hpos : 0 < R.coeff a := by rw [ra]; linarith [hq a]
    have hone : R.coeff a = 1 := (hflatR a).resolve_left (ne_of_gt hpos)
    linarith
  have hqaPos : 0 < Q.coeff a := by rw [hqa]; linarith
  have hq2a : Q.coeff (2 * a) = 1 - c + c ^ 2 := by
    have hpos : 0 < R.coeff (2 * a) := by
      rw [r2a]
      exact (mul_pos hc hqaPos).trans_le (le_add_of_nonneg_left (hq (2 * a)))
    have hone : R.coeff (2 * a) = 1 := (hflatR (2 * a)).resolve_left (ne_of_gt hpos)
    rw [hqa] at r2a
    nlinarith
  have hqb : Q.coeff b = 0 := by
    have hprod : 0 ≤ c * Q.coeff (b - a) := mul_nonneg hc.le (hq (b - a))
    have hb := hle b
    have hqb0 := hq b
    linarith
  have hqba : Q.coeff (b + a) = c := by
    rw [hqb, mul_zero, add_zero] at rba
    have hpos : 0 < R.coeff (b + a) := by rw [rba]; linarith [hq (b + a)]
    have hone : R.coeff (b + a) = 1 := (hflatR (b + a)).resolve_left (ne_of_gt hpos)
    linarith
  have hb2 := hle (b + 2 * a)
  have hlast := hq (b + 2 * a)
  rw [hqba, hq2a] at rbaa
  nlinarith

lemma no_sparse_midpoint (Q : ℝ[X]) (c : ℝ) (a : ℕ)
    (ha : 0 < a) (hc : 0 < c) (hc1 : c < 1)
    (hq0 : Q.coeff 0 = 1) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hflat : ∀ n,
      (((1 : ℝ[X]) + Polynomial.C c * Polynomial.X ^ a + Polynomial.X ^ (2 * a)) * Q).coeff n = 0 ∨
      (((1 : ℝ[X]) + Polynomial.C c * Polynomial.X ^ a + Polynomial.X ^ (2 * a)) * Q).coeff n = 1) :
    False := by
  let R := ((1 : ℝ[X]) + Polynomial.C c * Polynomial.X ^ a + Polynomial.X ^ (2 * a)) * Q
  have ra : R.coeff a = Q.coeff a + c := by
    dsimp only [R]
    rw [sparse_product_coeff]
    simp [show ¬ 2 * a ≤ a by omega, hq0]
  have hpos : 0 < R.coeff a := by rw [ra]; linarith [hq a]
  have hone : R.coeff a = 1 := (hflat a).resolve_left (ne_of_gt hpos)
  have hqa : Q.coeff a = 1 - c := by linarith
  have r2a : R.coeff (2 * a) = Q.coeff (2 * a) + c * Q.coeff a + 1 := by
    dsimp only [R]
    rw [sparse_product_coeff]
    simp [show a ≤ 2 * a by omega, show 2 * a - a = a by omega, hq0]
  have hle : R.coeff (2 * a) ≤ 1 := by
    rcases hflat (2 * a) with h | h <;> simp [show R.coeff (2 * a) = _ from h]
  have hqaPos : 0 < Q.coeff a := by rw [hqa]; linarith
  have hprod : 0 < c * Q.coeff a := mul_pos hc hqaPos
  linarith [hq (2 * a)]

lemma sparse_fraction_le_half_all_gaps (Q : ℝ[X]) (c : ℝ) (a b : ℕ)
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hc1 : c < 1)
    (hq0 : Q.coeff 0 = 1) (hqMonic : Q.Monic) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hflat : ∀ n,
      (((1 : ℝ[X]) + Polynomial.C c * Polynomial.X ^ a + Polynomial.X ^ b) * Q).coeff n = 0 ∨
      (((1 : ℝ[X]) + Polynomial.C c * Polynomial.X ^ a + Polynomial.X ^ b) * Q).coeff n = 1) :
    c ≤ 1 / 2 := by
  rcases lt_trichotomy (2 * a) b with h | h | h
  · exact sparse_fraction_le_half Q c a b ha h hc hc1 hq0 hq hflat
  · subst b
    exact (no_sparse_midpoint Q c a ha hc hc1 hq0 hq hflat).elim
  · let P : ℝ[X] := 1 + Polynomial.C c * Polynomial.X ^ a + Polynomial.X ^ b
    have hPdeg : P.natDegree ≤ b := by
      apply Polynomial.natDegree_add_le_of_degree_le
      · apply Polynomial.natDegree_add_le_of_degree_le
        · simp
        · exact (Polynomial.natDegree_C_mul_X_pow_le c a).trans hab.le
      · simp
    have hPreflect : P.reflect b = 1 + Polynomial.C c * Polynomial.X ^ (b - a) + Polynomial.X ^ b := by
      dsimp only [P]
      simp only [Polynomial.reflect_add, Polynomial.reflect_one,
        Polynomial.reflect_C_mul_X_pow, Polynomial.reflect_monomial,
        Polynomial.revAt_le hab.le, Polynomial.revAt_le (le_refl b), Nat.sub_self, pow_zero]
      ring
    have hQ0 : (Q.reflect Q.natDegree).coeff 0 = 1 := by
      simpa using hqMonic.coeff_natDegree
    have hQ : ∀ n, 0 ≤ (Q.reflect Q.natDegree).coeff n := by
      intro n
      simpa only [Polynomial.coeff_reflect] using hq (Polynomial.revAt Q.natDegree n)
    have hflat' : ∀ n,
        (((1 : ℝ[X]) + Polynomial.C c * Polynomial.X ^ (b - a) + Polynomial.X ^ b) *
          Q.reflect Q.natDegree).coeff n = 0 ∨
        (((1 : ℝ[X]) + Polynomial.C c * Polynomial.X ^ (b - a) + Polynomial.X ^ b) *
          Q.reflect Q.natDegree).coeff n = 1 := by
      intro n
      rw [← hPreflect, ← Polynomial.reflect_mul P Q hPdeg le_rfl]
      simpa only [Polynomial.coeff_reflect] using hflat (Polynomial.revAt (b + Q.natDegree) n)
    exact sparse_fraction_le_half (Q.reflect Q.natDegree) c (b - a) b
      (by omega) (by omega) hc hc1 hQ0 hQ hflat'

end Green28SparseFirstGap
