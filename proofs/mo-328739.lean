import OMAStatements.S_mo_328739
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators

import Mathlib.Analysis.MeanInequalities

namespace VisitCounterexample
open OMA.S_mo_328739
open scoped BigOperators

def outcome : Fin 1 → Fin 4 := fun _ => 0
noncomputable def uniform : Fin 4 → ℝ := fun _ => 1/4

theorem strict_violation :
    (priorNorm uniform (1/2) * (1 : ℝ)^(1-(1/2 : ℝ)) - 1/2)/(1-1/2) <
      weightedVisits outcome uniform (1/2) := by
  norm_num [priorNorm, weightedVisits, visits, outcome, uniform, Fin.sum_univ_one]

end VisitCounterexample

namespace PermanentViolation
open OMA.S_mo_328739
open scoped BigOperators

def path (m : ℕ) : Fin (m+m) → Fin (m+m) :=
  Fin.addCases (fun i => Fin.castAdd m i) (fun i => Fin.castAdd m i)

noncomputable def prior (m : ℕ) : Fin (m+m) → ℝ :=
  Fin.addCases (fun _ => 3/(4*(m : ℝ))) (fun _ => 1/(4*(m : ℝ)))

private lemma path_left {m : ℕ} (i : Fin m) : path m (Fin.castAdd m i) = Fin.castAdd m i :=
  Fin.addCases_left i
private lemma path_right {m : ℕ} (i : Fin m) : path m (Fin.natAdd m i) = Fin.castAdd m i :=
  Fin.addCases_right i
private lemma prior_left {m : ℕ} (i : Fin m) : prior m (Fin.castAdd m i) = 3/(4*(m:ℝ)) :=
  Fin.addCases_left i
private lemma prior_right {m : ℕ} (i : Fin m) : prior m (Fin.natAdd m i) = 1/(4*(m:ℝ)) :=
  Fin.addCases_right i

private lemma before {m : ℕ} (i j : Fin m) : Fin.castAdd m i < Fin.natAdd m j := by
  change i.val < m+j.val
  omega

theorem first_count {m : ℕ} (i : Fin m) :
    visits (path m) (Fin.castAdd m i) (Fin.castAdd m i) = 1 := by
  unfold visits
  have he : Finset.univ.filter
      (fun j : Fin (m+m) => j ≤ Fin.castAdd m i ∧ path m j = Fin.castAdd m i) =
      {Fin.castAdd m i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_insert]
    refine Fin.addCases ?_ ?_ j
    · intro k
      simp only [path_left, Fin.castAdd_inj]
      constructor
      · exact And.right
      · intro h; subst k; simp
    · intro k
      simp only [not_le.mpr (before i k), false_and, ne_of_gt (before i k)]
  rw [he]; simp

theorem second_count {m : ℕ} (i : Fin m) :
    visits (path m) (Fin.natAdd m i) (Fin.castAdd m i) = 2 := by
  unfold visits
  have he : Finset.univ.filter
      (fun j : Fin (m+m) => j ≤ Fin.natAdd m i ∧ path m j = Fin.castAdd m i) =
      {Fin.castAdd m i, Fin.natAdd m i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_insert]
    refine Fin.addCases ?_ ?_ j
    · intro k
      simp only [path_left, (before k i).le, true_and, Fin.castAdd_inj, ne_of_lt (before k i), or_false]
    · intro k
      simp only [path_right, Fin.castAdd_inj, ne_of_gt (before i k), false_or, Fin.natAdd_inj]
      constructor
      · exact And.right
      · intro h; subst k; simp
  rw [he]
  rw [Finset.card_pair (ne_of_lt (before i i))]

theorem prior_probability {m : ℕ} (hm : 0 < m) :
    (∀ i, 0 ≤ prior m i) ∧ (∑ i, prior m i) = 1 := by
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  constructor
  · intro i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp only [prior_left, prior_right] <;> positivity
  · rw [Fin.sum_univ_add]
    simp only [prior_left, prior_right, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring

theorem family_cost {m : ℕ} (hm : 0 < m) :
    weightedVisits (path m) (prior m) (1/2) = (3/4)*(1 + (Real.sqrt 2)⁻¹) := by
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [weightedVisits, Fin.sum_univ_add]
  simp only [path_left, path_right, prior_left, first_count, second_count,
    Nat.cast_one, Real.one_rpow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
  field_simp

theorem family_norm {m : ℕ} (hm : 0 < m) :
    priorNorm (prior m) (1/2) = Real.sqrt (10/(16*(m:ℝ))) := by
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnon := (prior_probability hm).1
  unfold priorNorm
  simp_rw [abs_of_nonneg (hnon _)]
  rw [show (1/(1/2:ℝ)) = (2:ℕ) by norm_num]
  simp only [Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  congr 1
  rw [Fin.sum_univ_add]
  simp only [prior_left, prior_right, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

theorem family_rhs {m : ℕ} (hm : 0 < m) :
    (priorNorm (prior m) (1/2) * ((m+m : ℕ):ℝ)^(1-(1/2:ℝ)) - 1/2)/(1-1/2) =
      Real.sqrt 5 - 1 := by
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [family_norm hm, show 1-(1/2:ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (by positivity)]
  have h : 10 / (16*(m:ℝ)) * ((m+m : ℕ):ℝ) = 5/4 := by push_cast; field_simp; ring
  rw [h, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 5)]
  rw [show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
  ring

theorem family_strict {m : ℕ} (hm : 0 < m) :
    (priorNorm (prior m) (1/2) * ((m+m : ℕ):ℝ)^(1-(1/2:ℝ)) - 1/2)/(1-1/2) <
      weightedVisits (path m) (prior m) (1/2) := by
  rw [family_cost hm, family_rhs hm]
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h2pos := Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)
  have h2u : Real.sqrt 2 < 10/7 := by nlinarith [sq_nonneg (Real.sqrt 2 - 10/7)]
  have h5u : Real.sqrt 5 < 9/4 := by nlinarith [sq_nonneg (Real.sqrt 5 - 9/4)]
  have hi : (7/10:ℝ) < (Real.sqrt 2)⁻¹ := by
    rw [← one_div, lt_div_iff₀ h2pos]; linarith
  linarith

end PermanentViolation

/-! The original argument applies an estimate for a positive visit count
to every coordinate. The correction uses the prior restricted to visited
coordinates. The separate logarithmic estimate also holds for every path. -/
namespace CorrectVisitBounds
open OMA.S_mo_328739
open scoped BigOperators

def finalCount {T k : ℕ} (s : Fin T → Fin k) (x : Fin k) : ℕ :=
  (Finset.univ.filter (fun j => s j = x)).card

noncomputable def harmonic (α : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ((i : ℝ)+1)^(-α)

theorem grouped {T k : ℕ} (s : Fin T → Fin k) (μ : Fin k → ℝ) (α : ℝ) :
    weightedVisits s μ α = ∑ x, μ x * harmonic α (finalCount s x) := by
  induction T with
  | zero => simp [weightedVisits, finalCount, harmonic]
  | succ T ih =>
    let pre : Fin T → Fin k := fun j => s j.castSucc
    let last := s (Fin.last T)
    have hvisit (i : Fin T) :
        visits s i.castSucc (s i.castSucc) = visits pre i (pre i) := by
      simp only [visits, Finset.card_filter, Fin.sum_univ_castSucc, pre, Fin.castSucc_le_castSucc_iff,
        not_le.mpr i.castSucc_lt_last, false_and, if_false, add_zero]
    have hcount (x : Fin k) : finalCount s x = finalCount pre x + if last = x then 1 else 0 := by
      simp only [finalCount, Finset.card_filter, Fin.sum_univ_castSucc, pre, last]
    have hlast : visits s (Fin.last T) last = finalCount s last := by
      simp only [visits, finalCount, Fin.le_last, true_and]
    have hdiff (x : Fin k) : μ x * harmonic α (finalCount s x) =
        μ x * harmonic α (finalCount pre x) +
        if last = x then μ last * ((finalCount pre last : ℝ)+1)^(-α) else 0 := by
      rw [hcount]
      by_cases h : last = x
      · subst x; simp [harmonic, Finset.sum_range_succ, mul_add]
      · simp [h]
    have hsorted : weightedVisits s μ α = weightedVisits pre μ α +
        ((finalCount pre last : ℝ) + 1)^(-α) * μ last := by
      unfold weightedVisits
      rw [Fin.sum_univ_castSucc]
      simp_rw [hvisit]
      change _ + (visits s (Fin.last T) last : ℝ)^(-α)*μ last = _
      rw [hlast, hcount, if_pos rfl, Nat.cast_add, Nat.cast_one]
    rw [hsorted, ih pre, Finset.sum_congr rfl (fun x _ => hdiff x), Finset.sum_add_distrib]
    simp [mul_comm]
end CorrectVisitBounds

namespace CorrectVisitBounds
open scoped BigOperators

private theorem gain {x α : ℝ} (hx : 0 ≤ x) (h0 : 0 < α) (h1 : α < 1) :
    (1-α) * (x+1)^(-α) ≤ (x+1)^(1-α) - x^(1-α) := by
  have hp : 0 < x+1 := by linarith
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1-α) (w₂ := α)
    (p₁ := x) (p₂ := x+1) (by linarith) h0.le hx hp.le (by ring)
  have hpow := Real.rpow_pos_of_pos hp α
  rw [Real.rpow_neg hp.le, Real.rpow_sub hp, Real.rpow_one]
  field_simp
  nlinarith

theorem harmonic_fractional {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (n : ℕ) (hn : 0 < n) :
    (1-α)*harmonic α n ≤ (n:ℝ)^(1-α)-α := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | m
    · simp [harmonic]
    · have h := ih (Nat.succ_pos _)
      have hg := gain (x := ((m+1 : ℕ):ℝ)) (by positivity) h0 h1
      change (1-α)*(∑ i ∈ Finset.range (m+1+1), ((i:ℝ)+1)^(-α)) ≤ _
      rw [Finset.sum_range_succ]
      change (1-α)*(harmonic α (m+1) + _) ≤ _
      rw [Nat.cast_succ (m+1)]
      nlinarith

theorem harmonic_one (n : ℕ) (hn : 0 < n) : harmonic 1 n ≤ 1 + Real.log (n:ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | m
    · simp [harmonic]
    · let x : ℝ := ((m+1:ℕ):ℝ)
      have hx : 0 < x := by dsimp [x]; positivity
      have hx' : 0 < x+1 := by linarith
      have hstep := Real.log_le_sub_one_of_pos (div_pos hx hx')
      rw [Real.log_div hx.ne' hx'.ne'] at hstep
      have heq : x/(x+1) - 1 = -(x+1)⁻¹ := by field_simp; ring
      rw [heq] at hstep
      have hi := ih (Nat.succ_pos _)
      change (∑ i ∈ Finset.range (m+1+1), ((i:ℝ)+1)^(-(1:ℝ))) ≤ _
      rw [Finset.sum_range_succ, Nat.cast_succ (m+1)]
      change harmonic 1 (m+1) + (x+1)^(-(1:ℝ)) ≤ 1+Real.log (x+1)
      rw [Real.rpow_neg hx'.le, Real.rpow_one]
      change harmonic 1 (m+1) ≤ 1+Real.log x at hi
      linarith
end CorrectVisitBounds

namespace CorrectVisitBounds
open OMA.S_mo_328739
open scoped BigOperators

theorem counts_sum {T k : ℕ} (s : Fin T → Fin k) : (∑ x, finalCount s x) = T := by
  simp only [finalCount, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

noncomputable def visitedPrior {T k : ℕ} (s : Fin T → Fin k) (μ : Fin k → ℝ) (x : Fin k) :=
  if finalCount s x = 0 then 0 else μ x

theorem corrected_fractional {T k : ℕ} (s : Fin T → Fin k) (μ : Fin k → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    weightedVisits s μ α ≤
      (priorNorm (visitedPrior s μ) α * (T:ℝ)^(1-α) -
        α * ∑ x, visitedPrior s μ x)/(1-α) := by
  let v := visitedPrior s μ
  have hv (x : Fin k) : 0 ≤ v x := by dsimp [v, visitedPrior]; split <;> simp [hμ]
  have hr : 0 < 1-α := by linarith
  have hterm (x : Fin k) :
      (1-α)*(μ x * harmonic α (finalCount s x)) + α*v x ≤
        v x * ((finalCount s x:ℕ):ℝ)^(1-α) := by
    by_cases hz : finalCount s x = 0
    · simp [v, visitedPrior, hz, harmonic]
    · have hh := mul_le_mul_of_nonneg_left (harmonic_fractional h0 h1 _
          (Nat.pos_of_ne_zero hz)) (hμ x)
      simp only [v, visitedPrior, if_neg hz]
      nlinarith
  have hc : (1/α).HolderConjugate (1/(1-α)) := by
    rw [Real.holderConjugate_iff]
    exact ⟨(lt_div_iff₀ h0).mpr (by linarith), by simp [one_div]⟩
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
    (f := v) (g := fun x => ((finalCount s x:ℕ):ℝ)^(1-α)) hc
    (fun x _ => hv x) (fun _ _ => Real.rpow_nonneg (by positivity) _)
  have hpow (x : Fin k) : (((finalCount s x:ℕ):ℝ)^(1-α))^(1/(1-α:ℝ)) = finalCount s x := by
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hr.ne', Real.rpow_one]
  simp_rw [hpow] at hhold
  have hm : (∑ x, (finalCount s x:ℝ)) = (T:ℝ) := by exact_mod_cast counts_sum s
  rw [hm] at hhold
  have hp : (∑ x, (v x)^(1/α))^α = priorNorm v α := by
    unfold priorNorm; simp_rw [abs_of_nonneg (hv _)]
  simp only [one_div, inv_inv] at hhold
  rw [show (∑ x, (v x)^α⁻¹)^α = priorNorm v α by simpa [one_div] using hp] at hhold
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hterm x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← grouped] at hs
  apply (le_div_iff₀ hr).mpr
  change _ ≤ priorNorm v α * _ - α*(∑ x, v x)
  linarith [hs.trans hhold]

theorem logarithmic {T k : ℕ} (s : Fin T → Fin k) (μ : Fin k → ℝ)
    (hT : 0 < T) (hμ : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1) :
    weightedVisits s μ 1 ≤ Real.log (T:ℝ) + 1 := by
  rw [grouped]
  have hT' : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have each (x : Fin k) : harmonic 1 (finalCount s x) ≤ Real.log (T:ℝ) + 1 := by
    rcases Nat.eq_zero_or_pos (finalCount s x) with hz | hp
    · simp [hz, harmonic]; linarith [Real.log_nonneg hT']
    · have hb : finalCount s x ≤ T := by
        simpa [finalCount] using
          (Finset.card_le_card (Finset.filter_subset (fun j => s j = x) (Finset.univ : Finset (Fin T))))
      have hlog := Real.log_le_log (by exact_mod_cast hp : (0:ℝ) < finalCount s x)
        (by exact_mod_cast hb : (finalCount s x:ℝ) ≤ T)
      linarith [harmonic_one _ hp]
  calc
    _ ≤ ∑ x, μ x * (Real.log (T:ℝ)+1) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (each x) (hμ x))
    _ = _ := by rw [← Finset.sum_mul, hm, one_mul]

end CorrectVisitBounds


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328739.main) := by
  intro h
  obtain ⟨hnon, hsum⟩ := PermanentViolation.prior_probability (by decide : 0 < 1)
  have hbound := (h (1+1) (1+1) (PermanentViolation.path 1) (PermanentViolation.prior 1)
    (by decide) (by decide) hnon hsum).1 (1/2) (by norm_num) (by norm_num)
  exact (not_lt_of_ge hbound) (PermanentViolation.family_strict (by decide : 0 < 1))
