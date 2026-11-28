import OMAStatements.S_mo_283344
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MO283344OneDimensionalOLS
open MeasureTheory
open scoped BigOperators ENNReal

noncomputable def slope {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  (∑ i, x i * y i) / (∑ i, (x i) ^ 2)

noncomputable def residual {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i * slope x y - y i

noncomputable def rss {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i, (residual x y i) ^ 2

lemma slope_normal_equation {n : ℕ} (x y : Fin n → ℝ)
    (hx : (∑ i, (x i) ^ 2) ≠ 0) :
    (∑ i, (x i) ^ 2) * slope x y = ∑ i, x i * y i := by
  unfold slope
  field_simp

lemma slope_inverse_formula {n : ℕ} (x y : Fin n → ℝ) :
    slope x y = (∑ i, (x i) ^ 2)⁻¹ * (∑ i, x i * y i) := by
  simp only [slope, div_eq_mul_inv, mul_comm]

lemma rss_formula {n : ℕ} (x y : Fin n → ℝ)
    (hx : (∑ i, (x i) ^ 2) ≠ 0) :
    rss x y = (∑ i, (y i) ^ 2) - (∑ i, x i * y i) ^ 2 / (∑ i, (x i) ^ 2) := by
  have hexpand (i : Fin n) :
      (residual x y i) ^ 2 =
        (slope x y) ^ 2 * (x i) ^ 2 -
          2 * slope x y * (x i * y i) + (y i) ^ 2 := by
    unfold residual
    ring
  simp_rw [rss, hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  unfold slope
  field_simp
  ring

def oldX : Fin 4 → ℝ := ![1, 3, 49, 51]
def newX : Fin 4 → ℝ := ![149, 151, 49, 51]
def label : Fin 4 → ℝ := ![0, 0, 1, 1]

theorem gram_and_slopes :
    (∑ i, (oldX i) ^ 2) = 5012 ∧ (∑ i, (newX i) ^ 2) = 50004 ∧
      slope oldX label = 25 / 1253 ∧ slope newX label = 25 / 12501 := by
  norm_num [slope, oldX, newX, label, Fin.sum_univ_succ]

theorem repeated_binary_labels :
    label 0 = label 1 ∧ label 2 = label 3 ∧ label 0 ≠ label 2 := by
  norm_num [label, Matrix.cons_val_two, Matrix.cons_val_three]

theorem within_class_distances (i j : Fin 4) (h : label i = label j) :
    |oldX i - oldX j| = |newX i - newX j| := by
  fin_cases i <;> fin_cases j <;> norm_num [oldX, newX, label] at *

theorem cross_class_distances (i j : Fin 4) (h : label i ≠ label j) :
    |oldX i - oldX j| < |newX i - newX j| := by
  fin_cases i <;> fin_cases j <;> norm_num [oldX, newX, label] at *

theorem rss_values :
    rss oldX label = 6 / 1253 ∧ rss newX label = 22502 / 12501 := by
  norm_num [rss, residual, slope, oldX, newX, label, Fin.sum_univ_succ]

/-- Strict reversal, including the author's proposed weak inequality. -/
theorem rss_strictly_increases : rss oldX label < rss newX label := by
  rw [rss_values.1, rss_values.2]
  norm_num


end MO283344OneDimensionalOLS

namespace OMA.S_mo_283344.Finite
open scoped BigOperators

/-- In full column rank, the through-origin normal equations have at most one solution. -/
theorem normalEquation_unique {n d : ℕ} (X : Fin n → Fin d → ℝ)
    (y : Fin n → ℝ) (hX : FullColumnRank X) (β γ : Fin d → ℝ)
    (hβ : NormalEquation X y β) (hγ : NormalEquation X y γ) : β = γ := by
  let δ : Fin n → ℝ := fun i => fit X β i - fit X γ i
  have hd (i : Fin n) : (∑ j, X i j * (β j - γ j)) = δ i := by
    simp [δ, fit, mul_sub, Finset.sum_sub_distrib]
  have hn (j : Fin d) : (∑ i, X i j * δ i) = 0 := by
    calc
      (∑ i, X i j * δ i) =
          (∑ i, X i j * (fit X β i - y i)) - (∑ i, X i j * (fit X γ i - y i)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [δ]
        ring
      _ = 0 := by rw [hβ j, hγ j]; ring
  have hs : (∑ i, (δ i)^2) = 0 := by
    calc
      (∑ i, (δ i)^2) = ∑ i, (∑ j, X i j * (β j - γ j)) * δ i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hd]
        ring
      _ = ∑ j, (β j - γ j) * (∑ i, X i j * δ i) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by simp [hn]
  apply hX
  funext i
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (δ j))).mp hs i
    (Finset.mem_univ i)
  have hd0 := sq_eq_zero_iff.mp hz
  dsimp [δ] at hd0
  linarith

abbrev oldMatrix : Fin 4 → Fin 1 → ℝ := fun i _ => MO283344OneDimensionalOLS.oldX i
abbrev newMatrix : Fin 4 → Fin 1 → ℝ := fun i _ => MO283344OneDimensionalOLS.newX i
abbrev labels : Fin 4 → ℝ := MO283344OneDimensionalOLS.label
noncomputable def oldBeta : Fin 1 → ℝ := fun _ => 25/1253
noncomputable def newBeta : Fin 1 → ℝ := fun _ => 25/12501

theorem old_fullColumnRank : FullColumnRank oldMatrix := by
  intro β γ h
  funext j
  have hh := congr_fun h (0 : Fin 4)
  fin_cases j
  simpa [fit, oldMatrix, MO283344OneDimensionalOLS.oldX, Fin.sum_univ_succ] using hh

theorem new_fullColumnRank : FullColumnRank newMatrix := by
  intro β γ h
  funext j
  have hh := congr_fun h (0 : Fin 4)
  fin_cases j
  norm_num [fit, newMatrix, Fin.sum_univ_succ, MO283344OneDimensionalOLS.newX] at hh
  simpa using hh

theorem old_normalEquation : NormalEquation oldMatrix labels oldBeta := by
  intro j
  fin_cases j
  norm_num [fit, oldMatrix, labels, oldBeta, MO283344OneDimensionalOLS.oldX,
    MO283344OneDimensionalOLS.label, Fin.sum_univ_succ]

theorem new_normalEquation : NormalEquation newMatrix labels newBeta := by
  intro j
  fin_cases j
  norm_num [fit, newMatrix, labels, newBeta, MO283344OneDimensionalOLS.newX,
    MO283344OneDimensionalOLS.label, Fin.sum_univ_succ]

theorem pointDistance_one {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    pointDistance (fun i (_ : Fin 1) => x i) i j = |x i - x j| := by
  simp [pointDistance, Real.sqrt_sq_eq_abs]

theorem original_distance_premise (i j k : Fin 4) (hij : labels i = labels j)
    (hjk : labels j ≠ labels k) :
    pointDistance oldMatrix i j = pointDistance newMatrix i j ∧
      pointDistance oldMatrix i k < pointDistance newMatrix i k := by
  constructor
  · simpa only [oldMatrix, newMatrix, pointDistance_one] using
      MO283344OneDimensionalOLS.within_class_distances i j hij
  · have hik : labels i ≠ labels k := by rwa [hij]
    simpa only [oldMatrix, newMatrix, pointDistance_one] using
      MO283344OneDimensionalOLS.cross_class_distances i k hik

theorem residualNorm_old_eq : residualNorm oldMatrix labels oldBeta = Real.sqrt (6/1253) := by
  norm_num [residualNorm, fit, oldMatrix, labels, oldBeta, MO283344OneDimensionalOLS.oldX,
    MO283344OneDimensionalOLS.label, Fin.sum_univ_succ]

theorem residualNorm_new_eq : residualNorm newMatrix labels newBeta = Real.sqrt (22502/12501) := by
  norm_num [residualNorm, fit, newMatrix, labels, newBeta, MO283344OneDimensionalOLS.newX,
    MO283344OneDimensionalOLS.label, Fin.sum_univ_succ]

theorem residualNorm_strictly_increases :
    residualNorm oldMatrix labels oldBeta < residualNorm newMatrix labels newBeta := by
  rw [residualNorm_old_eq, residualNorm_new_eq]
  apply Real.sqrt_lt_sqrt <;> norm_num

/-- A full-rank, binary-labeled 4-by-1 counterexample to the original universal claim. -/
theorem not_finiteConjecture : ¬ finiteConjecture := by
  intro h
  have hl : ∀ i : Fin 4, labels i = (0 : ℝ) ∨ labels i = 1 := by
    intro i
    fin_cases i <;> norm_num [labels, MO283344OneDimensionalOLS.label]
  have hbad := h 4 1 0 1 oldMatrix newMatrix labels oldBeta newBeta hl
    old_fullColumnRank new_fullColumnRank old_normalEquation new_normalEquation original_distance_premise
  exact (not_lt_of_ge residualNorm_strictly_increases.le) hbad

end OMA.S_mo_283344.Finite

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_283344.main) := by
  intro conjectures
  exact OMA.S_mo_283344.Finite.not_finiteConjecture conjectures.1
