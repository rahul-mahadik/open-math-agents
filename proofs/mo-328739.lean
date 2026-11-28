import OMAStatements.S_mo_328739
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators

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

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328739.main) := by
  intro h
  obtain ⟨hnon, hsum⟩ := PermanentViolation.prior_probability (by decide : 0 < 1)
  have hbound := (h (1+1) (1+1) (PermanentViolation.path 1) (PermanentViolation.prior 1)
    (by decide) (by decide) hnon hsum).1 (1/2) (by norm_num) (by norm_num)
  exact (not_lt_of_ge hbound) (PermanentViolation.family_strict (by decide : 0 < 1))
