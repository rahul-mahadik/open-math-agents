import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Polynomial BigOperators

namespace Green28ThinFactor

lemma product_coeff_le_one (P Q : ℝ[X])
    (hflat : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) (n : ℕ) :
    (P * Q).coeff n ≤ 1 := by
  rcases hflat n with h | h <;> rw [h] <;> norm_num

lemma q_coeff_le_one (P Q : ℝ[X]) (hp0 : P.coeff 0 = 1)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hflat : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) (n : ℕ) :
    Q.coeff n ≤ 1 := by
  have hsingle : P.coeff 0 * Q.coeff n ≤ (P * Q).coeff n := by
    rw [Polynomial.coeff_mul]
    exact Finset.single_le_sum
      (fun ij _ => mul_nonneg (hp ij.1) (hq ij.2))
      (Finset.mem_antidiagonal.mpr (by omega) :
        (0, n) ∈ Finset.antidiagonal n)
  rw [hp0, one_mul] at hsingle
  exact hsingle.trans (product_coeff_le_one P Q hflat n)

lemma product_coeff_split_zero (P Q : ℝ[X]) (hp0 : P.coeff 0 = 1) (n : ℕ) :
    (P * Q).coeff n =
      (∑ i ∈ Finset.range n, P.coeff (i + 1) * Q.coeff (n - (i + 1))) + Q.coeff n := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j) n,
    Finset.sum_range_succ']
  simp [hp0]

lemma q_positive_before_top (P Q : ℝ[X]) (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hflat : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hp1 : 0 < P.coeff 1) (hp1lt : P.coeff 1 < 1)
    (hthin : (∑ i ∈ Finset.range (P.natDegree - 1), P.coeff (i + 1)) ≤ 1) :
    ∀ n, 0 < n → n < P.natDegree → 0 < Q.coeff n ∧ Q.coeff n < 1 := by
  have hqb := q_coeff_le_one P Q hp0 hp hq hflat
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hntop
    by_cases hn1 : n = 1
    · subst n
      have hc : (P * Q).coeff 1 = Q.coeff 1 + P.coeff 1 := by
        rw [Polynomial.mul_coeff_one, hp0, hq0]
        ring
      have hcpos : 0 < (P * Q).coeff 1 := by rw [hc]; linarith [hq 1]
      have hc1 : (P * Q).coeff 1 = 1 := (hflat 1).resolve_left (ne_of_gt hcpos)
      rw [hc] at hc1
      constructor <;> linarith
    · have hn2 : 2 ≤ n := by omega
      have hprev := ih (n - 1) (by omega) (by omega) (by omega)
      let S : ℝ := ∑ i ∈ Finset.range n, P.coeff (i + 1) * Q.coeff (n - (i + 1))
      have hSpos : 0 < S := by
        have hsingle : P.coeff 1 * Q.coeff (n - 1) ≤ S := by
          exact Finset.single_le_sum
            (fun i _ => mul_nonneg (hp (i + 1)) (hq (n - (i + 1))))
            (Finset.mem_range.mpr hn : 0 ∈ Finset.range n)
        exact (mul_pos hp1 hprev.1).trans_le hsingle
      have hSlt : S < ∑ i ∈ Finset.range n, P.coeff (i + 1) := by
        apply Finset.sum_lt_sum
        · intro i hi
          exact (mul_le_mul_of_nonneg_left (hqb (n - (i + 1))) (hp (i + 1))).trans_eq (mul_one _)
        · refine ⟨0, Finset.mem_range.mpr hn, ?_⟩
          simpa using mul_lt_of_lt_one_right hp1 hprev.2
      have hprefix : (∑ i ∈ Finset.range n, P.coeff (i + 1)) ≤
          ∑ i ∈ Finset.range (P.natDegree - 1), P.coeff (i + 1) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) (fun i _ _ => hp (i + 1))
      have hSone : S < 1 := hSlt.trans_le (hprefix.trans hthin)
      have hc : (P * Q).coeff n = S + Q.coeff n := product_coeff_split_zero P Q hp0 n
      have hcpos : 0 < (P * Q).coeff n := by rw [hc]; linarith [hq n]
      have hc1 : (P * Q).coeff n = 1 := (hflat n).resolve_left (ne_of_gt hcpos)
      rw [hc] at hc1
      constructor <;> linarith

theorem no_thin_factor_with_fractional_linear_coeff (P Q : ℝ[X])
    (hP : P.Monic) (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hflat : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hp1 : 0 < P.coeff 1) (hp1lt : P.coeff 1 < 1)
    (hthin : (∑ i ∈ Finset.range (P.natDegree - 1), P.coeff (i + 1)) ≤ 1) : False := by
  have hm : 2 ≤ P.natDegree := by
    by_contra h
    have hm01 : P.natDegree = 0 ∨ P.natDegree = 1 := by omega
    rcases hm01 with hm0 | hm1
    · have hz : P.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      linarith
    · have htop := hP.coeff_natDegree
      rw [hm1] at htop
      linarith
  have hprev := q_positive_before_top P Q hp0 hq0 hp hq hflat hp1 hp1lt hthin
    (P.natDegree - 1) (by omega) (by omega)
  have hsub : ({(P.natDegree, 0), (1, P.natDegree - 1)} : Finset (ℕ × ℕ)) ⊆
      Finset.antidiagonal P.natDegree := by
    intro ij hij
    simp only [Finset.mem_insert, Finset.mem_singleton] at hij
    rcases hij with rfl | rfl
    · exact Finset.mem_antidiagonal.mpr (by omega)
    · exact Finset.mem_antidiagonal.mpr (by omega)
  have htwo := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun ij : ℕ × ℕ => P.coeff ij.1 * Q.coeff ij.2) hsub
    (fun ij _ _ => mul_nonneg (hp ij.1) (hq ij.2))
  have hne : (P.natDegree, 0) ≠ (1, P.natDegree - 1) := by
    intro h
    have := congrArg Prod.fst h
    omega
  have hnot : (P.natDegree, 0) ∉ ({(1, P.natDegree - 1)} : Finset (ℕ × ℕ)) := by
    simpa only [Finset.mem_singleton] using hne
  rw [Finset.sum_insert hnot, Finset.sum_singleton] at htwo
  simp only [hP.coeff_natDegree, hq0, one_mul, mul_one] at htwo
  rw [← Polynomial.coeff_mul] at htwo
  have hle := product_coeff_le_one P Q hflat P.natDegree
  have hpos := mul_pos hp1 hprev.1
  linarith

lemma eval_one_eq_two_add_internal (P : ℝ[X]) (hP : P.Monic)
    (hp0 : P.coeff 0 = 1) (hm : 1 ≤ P.natDegree) :
    P.eval 1 = 2 + ∑ i ∈ Finset.range (P.natDegree - 1), P.coeff (i + 1) := by
  have hmid := Finset.sum_range_succ' (fun i => P.coeff i) (P.natDegree - 1)
  rw [show P.natDegree - 1 + 1 = P.natDegree by omega] at hmid
  rw [Polynomial.eval_eq_sum_range]
  simp only [one_pow, mul_one]
  rw [Finset.sum_range_succ, hP.coeff_natDegree, hmid, hp0]
  ring

theorem eval_one_gt_three_of_fractional_linear_coeff (P Q : ℝ[X])
    (hP : P.Monic) (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hflat : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hp1 : 0 < P.coeff 1) (hp1lt : P.coeff 1 < 1) : 3 < P.eval 1 := by
  have hm : 1 ≤ P.natDegree := by
    by_contra h
    have hz : P.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    linarith
  by_contra h
  have heval := eval_one_eq_two_add_internal P hP hp0 hm
  have hthin : (∑ i ∈ Finset.range (P.natDegree - 1), P.coeff (i + 1)) ≤ 1 := by
    linarith
  exact no_thin_factor_with_fractional_linear_coeff P Q hP hp0 hq0 hp hq hflat hp1 hp1lt hthin

theorem product_eval_one_gt_nine_of_fractional_linear_coeff (P Q : ℝ[X])
    (hP : P.Monic) (hQ : Q.Monic) (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hflat : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hp1 : 0 < P.coeff 1) (hp1lt : P.coeff 1 < 1) :
    9 < (P * Q).eval 1 := by
  have hc : (P * Q).coeff 1 = Q.coeff 1 + P.coeff 1 := by
    rw [Polynomial.mul_coeff_one, hp0, hq0]
    ring
  have hcpos : 0 < (P * Q).coeff 1 := by rw [hc]; linarith [hq 1]
  have hc1 : (P * Q).coeff 1 = 1 := (hflat 1).resolve_left (ne_of_gt hcpos)
  rw [hc] at hc1
  have hq1 : 0 < Q.coeff 1 := by linarith
  have hq1lt : Q.coeff 1 < 1 := by linarith
  have hp3 := eval_one_gt_three_of_fractional_linear_coeff P Q hP hp0 hq0 hp hq hflat hp1 hp1lt
  have hq3 := eval_one_gt_three_of_fractional_linear_coeff Q P hQ hq0 hp0 hq hp
    (fun n => by simpa only [mul_comm] using hflat n) hq1 hq1lt
  rw [Polynomial.eval_mul]
  nlinarith [mul_pos (by linarith : 0 < P.eval 1 - 3) (by linarith : 0 < Q.eval 1 - 3)]

theorem product_support_card_ge_ten_of_fractional_linear_coeff (P Q : ℝ[X])
    (hP : P.Monic) (hQ : Q.Monic) (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hflat : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hp1 : 0 < P.coeff 1) (hp1lt : P.coeff 1 < 1) :
    10 ≤ (P * Q).support.card := by
  have heval : (P * Q).eval 1 = ((P * Q).support.card : ℝ) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum]
    simp only [one_pow, mul_one]
    calc
      _ = ∑ _i ∈ (P * Q).support, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hflat i).resolve_left (Polynomial.mem_support_iff.mp hi)
      _ = ((P * Q).support.card : ℝ) := by simp
  have h9 := product_eval_one_gt_nine_of_fractional_linear_coeff P Q hP hQ hp0 hq0 hp hq hflat hp1 hp1lt
  rw [heval] at h9
  have hnat : 9 < (P * Q).support.card := by exact_mod_cast h9
  omega

end Green28ThinFactor

