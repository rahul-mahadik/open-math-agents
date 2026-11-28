import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Basic

open scoped BigOperators

/- Finite nonnegative convolution estimates for exponential generating functions.
All estimates are deterministic and independent of any random-walk law. -/
namespace ArgmaxConvolution

lemma antidiagonal_sum_fst (f : ℕ → ℝ) (n : ℕ) :
    (∑ p ∈ Finset.antidiagonal n, f p.1) = ∑ i ∈ Finset.range (n + 1), f i := by
  simpa using Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p : ℕ × ℕ => f p.1) n

lemma antidiagonal_sum_snd (f : ℕ → ℝ) (n : ℕ) :
    (∑ p ∈ Finset.antidiagonal n, f p.2) = ∑ i ∈ Finset.range (n + 1), f i := by
  calc
    _ = ∑ p ∈ Finset.antidiagonal n, f p.1 :=
      Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ => f p.1)
    _ = _ := antidiagonal_sum_fst f n

lemma convolution_le_of_profile_split
    (f g w : ℕ → ℝ) (n : ℕ) (K Bf Bg : ℝ)
    (hK : 0 ≤ K) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) (hwn : 0 ≤ w n)
    (hf0 : ∀ i, i ≤ n → 0 ≤ f i) (hg0 : ∀ j, j ≤ n → 0 ≤ g j)
    (hf : ∀ i, i ≤ n → f i ≤ Bf * w i)
    (hg : ∀ j, j ≤ n → g j ≤ Bg * w j)
    (hprofile : ∀ i j : ℕ, i + j = n → w i ≤ K * w n ∨ w j ≤ K * w n) :
    (∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2) ≤
      K * w n * (Bf * (∑ j ∈ Finset.range (n + 1), g j) +
        Bg * (∑ i ∈ Finset.range (n + 1), f i)) := by
  have hKwn : 0 ≤ K * w n := mul_nonneg hK hwn
  calc
    _ ≤ ∑ p ∈ Finset.antidiagonal n, K * w n * (Bf * g p.2 + Bg * f p.1) := by
      apply Finset.sum_le_sum
      intro p hp
      have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
      have hi : p.1 ≤ n := by omega
      have hj : p.2 ≤ n := by omega
      rcases hprofile p.1 p.2 hsum with hwi | hwj
      · calc
          _ ≤ (Bf * (K * w n)) * g p.2 :=
            mul_le_mul_of_nonneg_right ((hf p.1 hi).trans
              (mul_le_mul_of_nonneg_left hwi hBf)) (hg0 p.2 hj)
          _ = K * w n * (Bf * g p.2) := by ring
          _ ≤ K * w n * (Bf * g p.2 + Bg * f p.1) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hBg (hf0 p.1 hi))) hKwn
      · calc
          _ ≤ f p.1 * (Bg * (K * w n)) :=
            mul_le_mul_of_nonneg_left ((hg p.2 hj).trans
              (mul_le_mul_of_nonneg_left hwj hBg)) (hf0 p.1 hi)
          _ = K * w n * (Bg * f p.1) := by ring
          _ ≤ K * w n * (Bf * g p.2 + Bg * f p.1) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg hBf (hg0 p.2 hj))) hKwn
    _ = K * w n * (Bf * (∑ p ∈ Finset.antidiagonal n, g p.2) +
        Bg * (∑ p ∈ Finset.antidiagonal n, f p.1)) := by
      simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    _ = _ := by rw [antidiagonal_sum_snd, antidiagonal_sum_fst]

lemma polynomial_profile_half_bound (p : ℝ) (hp : 0 ≤ p) (i n : ℕ) (hni : n ≤ 2 * i) :
    1 / (1 + (i : ℝ)) ^ p ≤ (2 : ℝ) ^ p * (1 / (1 + (n : ℝ)) ^ p) := by
  have hi : 0 < 1 + (i : ℝ) := by have := Nat.cast_nonneg (α := ℝ) i; linarith
  have hn : 0 < 1 + (n : ℝ) := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hbase : 1 + (n : ℝ) ≤ 2 * (1 + (i : ℝ)) := by
    have hc : (n : ℝ) ≤ 2 * (i : ℝ) := by exact_mod_cast hni
    linarith
  have hpow : (1 + (n : ℝ)) ^ p ≤ (2 : ℝ) ^ p * (1 + (i : ℝ)) ^ p := by
    calc
      _ ≤ (2 * (1 + (i : ℝ))) ^ p := Real.rpow_le_rpow hn.le hbase hp
      _ = _ := Real.mul_rpow (by norm_num) hi.le
  rw [mul_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hi _) (Real.rpow_pos_of_pos hn _)]
  simpa only [one_mul] using hpow

lemma polynomial_profile_split (p : ℝ) (hp : 0 ≤ p) (n i j : ℕ) (hij : i + j = n) :
    (1 / (1 + (i : ℝ)) ^ p ≤ (2 : ℝ) ^ p * (1 / (1 + (n : ℝ)) ^ p)) ∨
      (1 / (1 + (j : ℝ)) ^ p ≤ (2 : ℝ) ^ p * (1 / (1 + (n : ℝ)) ^ p)) := by
  by_cases hi : n ≤ 2 * i
  · exact Or.inl (polynomial_profile_half_bound p hp i n hi)
  · exact Or.inr (polynomial_profile_half_bound p hp j n (by omega))

lemma scalar_envelope_induction (c : ℕ → ℝ) (K B S : ℝ)
    (hK : 1 ≤ K) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hc1 : c 1 ≤ B)
    (hcstep : ∀ m : ℕ, 1 ≤ m → c (m + 1) ≤ K * (c m * S + B * S ^ m)) :
    ∀ m : ℕ, c (m + 1) ≤ ((m : ℝ) + 1) * K ^ m * B * S ^ m := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  intro m
  induction m with
  | zero => simpa using hc1
  | succ m ih =>
      calc
        _ ≤ K * (c (m + 1) * S + B * S ^ (m + 1)) := hcstep (m + 1) (by omega)
        _ ≤ K * ((((m : ℝ) + 1) * K ^ m * B * S ^ m) * S + B * S ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_right ih hS]) hK0
        _ = (((m : ℝ) + 1) * K ^ (m + 1) + K) * B * S ^ (m + 1) := by
          simp only [pow_succ]
          ring
        _ ≤ ((((m : ℝ) + 1) + 1) * K ^ (m + 1)) * B * S ^ (m + 1) := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hS _)
          apply mul_le_mul_of_nonneg_right _ hB
          have hkpow : K ≤ K ^ (m + 1) := le_self_pow₀ hK (Nat.succ_ne_zero m)
          nlinarith
        _ = _ := by simp only [Nat.cast_add, Nat.cast_one]

lemma scalar_envelope_factorial_sum_le_exp (c : ℕ → ℝ) (K B S : ℝ)
    (hK : 1 ≤ K) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hc1 : c 1 ≤ B)
    (hcstep : ∀ m : ℕ, 1 ≤ m → c (m + 1) ≤ K * (c m * S + B * S ^ m))
    (N : ℕ) :
    (∑ m ∈ Finset.range N, c (m + 1) / ((m + 1).factorial : ℝ)) ≤
      B * Real.exp (K * S) := by
  have hc := scalar_envelope_induction c K B S hK hB hS hc1 hcstep
  calc
    _ ≤ ∑ m ∈ Finset.range N, B * ((K * S) ^ m / (m.factorial : ℝ)) := by
      apply Finset.sum_le_sum
      intro m _
      calc
        _ ≤ (((m : ℝ) + 1) * K ^ m * B * S ^ m) / ((m + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right (hc m) (Nat.cast_nonneg _)
        _ = B * ((K * S) ^ m / (m.factorial : ℝ)) := by
          have hm : (m : ℝ) + 1 ≠ 0 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
          rw [show ((m : ℝ) + 1) * K ^ m * B * S ^ m =
            ((m : ℝ) + 1) * (B * (K * S) ^ m) by rw [mul_pow]; ring]
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
            mul_div_mul_left _ _ hm, mul_div_assoc]
    _ = B * (∑ m ∈ Finset.range N, (K * S) ^ m / (m.factorial : ℝ)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ B * Real.exp (K * S) :=
      mul_le_mul_of_nonneg_left
        (Real.sum_le_exp_of_nonneg (mul_nonneg (zero_le_one.trans hK) hS) N) hB

end ArgmaxConvolution
