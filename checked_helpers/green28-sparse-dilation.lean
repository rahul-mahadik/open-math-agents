import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Basic

open scoped Polynomial

/- Residue-zero contraction and the divisible-exponent sparse subcase.
These lemmas do not prove Green's full unfair-polynomial conjecture. -/
namespace Green28SparseDilation

lemma contracted_product_coeff (P Q : ℝ[X]) (a n : ℕ) (ha : 0 < a) :
    (P * Polynomial.contract a Q).coeff n =
      (Polynomial.expand ℝ a P * Q).coeff (n * a) := by
  calc
    (P * Polynomial.contract a Q).coeff n = (Polynomial.contract a Q * P).coeff n := by
      rw [mul_comm]
    _ = (Polynomial.contract a (Q * Polynomial.expand ℝ a P)).coeff n := by
      rw [Polynomial.contract_mul_expand ha.ne']
    _ = (Q * Polynomial.expand ℝ a P).coeff (n * a) :=
      Polynomial.coeff_contract ha.ne' _ _
    _ = (Polynomial.expand ℝ a P * Q).coeff (n * a) := by rw [mul_comm]

lemma contract_preserves_binary_nonnegative (P Q : ℝ[X]) (a : ℕ) (ha : 0 < a)
    (hq0 : Q.coeff 0 = 1) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hflat : ∀ n, (Polynomial.expand ℝ a P * Q).coeff n = 0 ∨
      (Polynomial.expand ℝ a P * Q).coeff n = 1) :
    (Polynomial.contract a Q).coeff 0 = 1 ∧
    (∀ n, 0 ≤ (Polynomial.contract a Q).coeff n) ∧
    (∀ n, (P * Polynomial.contract a Q).coeff n = 0 ∨
      (P * Polynomial.contract a Q).coeff n = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Polynomial.coeff_contract ha.ne', zero_mul] using hq0
  · intro n
    simpa only [Polynomial.coeff_contract ha.ne'] using hq (n * a)
  · intro n
    rw [contracted_product_coeff P Q a n ha]
    exact hflat (n * a)

lemma sparse_product_coeff (Q : ℝ[X]) (c : ℝ) (a b n : ℕ) :
    (((1 : ℝ[X]) + Polynomial.C c * Polynomial.X ^ a + Polynomial.X ^ b) * Q).coeff n =
      Q.coeff n + c * (if a ≤ n then Q.coeff (n - a) else 0) +
        (if b ≤ n then Q.coeff (n - b) else 0) := by
  simp only [add_mul, one_mul, mul_assoc, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']

lemma positive_residue_before_top (Q : ℝ[X]) (c : ℝ) (a b : ℕ)
    (ha : 0 < a) (hc : 0 < c) (hc1 : c < 1)
    (hq0 : Q.coeff 0 = 1) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hflat : ∀ n,
      (((1 : ℝ[X]) + Polynomial.C c * Polynomial.X ^ a + Polynomial.X ^ b) * Q).coeff n = 0 ∨
      (((1 : ℝ[X]) + Polynomial.C c * Polynomial.X ^ a + Polynomial.X ^ b) * Q).coeff n = 1) :
    ∀ k, k * a < b → 0 < Q.coeff (k * a) ∧ Q.coeff (k * a) ≤ 1 := by
  intro k
  induction k with
  | zero => simp [hq0]
  | succ k ih =>
    intro hk
    have hsucc : (k + 1) * a = k * a + a := by ring
    have hprev := ih (by omega)
    have hprodPos : 0 < c * Q.coeff (k * a) := mul_pos hc hprev.1
    have hprodLt : c * Q.coeff (k * a) < 1 := by
      have hh := mul_le_mul_of_nonneg_left hprev.2 hc.le
      have hh' : c * Q.coeff (k * a) ≤ c := by simpa only [mul_one] using hh
      exact hh'.trans_lt hc1
    have hcoef :
        (((1 : ℝ[X]) + Polynomial.C c * Polynomial.X ^ a + Polynomial.X ^ b) * Q).coeff
          ((k + 1) * a) = Q.coeff ((k + 1) * a) + c * Q.coeff (k * a) := by
      rw [sparse_product_coeff]
      simp [show a ≤ (k + 1) * a by omega, show ¬ b ≤ (k + 1) * a by omega,
        show (k + 1) * a - a = k * a by omega]
    have hpos : 0 <
        (((1 : ℝ[X]) + Polynomial.C c * Polynomial.X ^ a + Polynomial.X ^ b) * Q).coeff
          ((k + 1) * a) := by rw [hcoef]; linarith [hq ((k + 1) * a)]
    have hone := (hflat ((k + 1) * a)).resolve_left (ne_of_gt hpos)
    rw [hcoef] at hone
    constructor <;> linarith

lemma no_sparse_dividing_exponents (Q : ℝ[X]) (c : ℝ) (a b : ℕ)
    (ha : 0 < a) (hab : a < b) (hdiv : a ∣ b) (hc : 0 < c) (hc1 : c < 1)
    (hq0 : Q.coeff 0 = 1) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hflat : ∀ n,
      (((1 : ℝ[X]) + Polynomial.C c * Polynomial.X ^ a + Polynomial.X ^ b) * Q).coeff n = 0 ∨
      (((1 : ℝ[X]) + Polynomial.C c * Polynomial.X ^ a + Polynomial.X ^ b) * Q).coeff n = 1) :
    False := by
  obtain ⟨m, rfl⟩ := hdiv
  have hm : 0 < m := by by_contra h; simp [show m = 0 by omega] at hab
  have hprevIndex : (m - 1) * a < a * m := by
    rw [mul_comm a m]
    exact Nat.mul_lt_mul_of_pos_right (by omega) ha
  have hprev := positive_residue_before_top Q c a (a * m) ha hc hc1 hq0 hq hflat
    (m - 1) hprevIndex
  have hdiff : a * m - a = (m - 1) * a := by
    rw [Nat.sub_mul, one_mul, mul_comm a m]
  have hcoef :
      (((1 : ℝ[X]) + Polynomial.C c * Polynomial.X ^ a + Polynomial.X ^ (a * m)) * Q).coeff
        (a * m) = Q.coeff (a * m) + c * Q.coeff ((m - 1) * a) + 1 := by
    rw [sparse_product_coeff]
    simp [show a ≤ a * m by omega, hdiff, hq0]
  have hle :
      (((1 : ℝ[X]) + Polynomial.C c * Polynomial.X ^ a + Polynomial.X ^ (a * m)) * Q).coeff
        (a * m) ≤ 1 := by
    rcases hflat (a * m) with h | h <;> simp [h]
  have hprod := mul_pos hc hprev.1
  rw [hcoef] at hle
  linarith [hq (a * m)]

end Green28SparseDilation
