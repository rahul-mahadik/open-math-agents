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
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
A strict counterexample to each comparison in MathOverflow 283344.
With labels (0,0,1,1), the feature values change from (1,3,49,51) to
(149,151,49,51). The four observations have equal probabilities.
User44143's 2017 comment gives an equality example for the first comparison.
The present construction strictly reverses each comparison, including the
two statistical claims under the sampling convention in the statement.
https://mathoverflow.net/questions/283344/
-/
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

namespace RegressionIID

inductive Row | a | b | c | d
abbrev Sample := List Row

def oldX : Row → ℝ | .a => 1 | .b => 3 | .c => 49 | .d => 51
def newX : Row → ℝ | .a => 149 | .b => 151 | .c => 49 | .d => 51
def label : Row → ℝ | .a | .b => 0 | .c | .d => 1

def sumRows (f : Row → ℝ) : Sample → ℝ
  | [] => 0
  | r :: l => f r + sumRows f l

def numerator (x : Row → ℝ) := sumRows (fun r => x r * label r)
def denominator (x : Row → ℝ) := sumRows (fun r => (x r)^2)
noncomputable def slope (x : Row → ℝ) (l : Sample) := numerator x l / denominator x l

/-- Exact expectation over n iid training observations. -/
noncomputable def expect : ℕ → (Sample → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => expect n (fun l =>
      (f (.a :: l) + f (.b :: l) + f (.c :: l) + f (.d :: l)) / 4)

theorem expect_mono (n : ℕ) (f g : Sample → ℝ)
    (h : ∀ l, l.length = n → f l ≤ g l) : expect n f ≤ expect n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    apply ih
    intro l hl
    have ha := h (.a :: l) (by simp [hl])
    have hb := h (.b :: l) (by simp [hl])
    have hc := h (.c :: l) (by simp [hl])
    have hd := h (.d :: l) (by simp [hl])
    linarith

theorem expect_congr (n : ℕ) (f g : Sample → ℝ)
    (h : ∀ l, l.length = n → f l = g l) : expect n f = expect n g :=
  le_antisymm (expect_mono n f g (fun l hl => (h l hl).le))
    (expect_mono n g f (fun l hl => (h l hl).ge))

theorem expect_affine (n : ℕ) (f g : Sample → ℝ) (a b c : ℝ) :
    expect n (fun l => a * f l + b * g l + c) =
    a * expect n f + b * expect n g + c := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [expect]
    rw [← ih]
    congr 1
    funext l
    ring

theorem expect_const (n : ℕ) (c : ℝ) : expect n (fun _ => c) = c := by
  simpa using expect_affine n (fun _ => 0) (fun _ => 0) 0 0 c

theorem expect_hits (n : ℕ) : expect n (sumRows label) = (n : ℝ) / 2 := by
  induction n with
  | zero => norm_num [expect, sumRows]
  | succ n ih =>
    simp only [expect]
    trans expect n (fun l => 1 * sumRows label l + 0 * sumRows label l + 1/2)
    · apply expect_congr
      intro l _
      simp [sumRows, label]
      ring
    · rw [expect_affine, ih]
      push_cast
      ring

theorem old_bounds (l : Sample) :
    0 ≤ numerator oldX l ∧ 49 * numerator oldX l ≤ denominator oldX l ∧
      (l.length : ℝ) ≤ denominator oldX l := by
  induction l with
  | nil => norm_num [numerator, denominator, sumRows]
  | cons r l ih =>
    rcases ih with ⟨h1,h2,h3⟩
    unfold numerator denominator at *
    cases r <;> simp only [sumRows, oldX, label, List.length_cons, Nat.cast_add, Nat.cast_one] at * <;>
      repeat' apply And.intro
    all_goals linarith

theorem new_bounds (l : Sample) :
    0 ≤ sumRows label l ∧ 49 * sumRows label l ≤ numerator newX l ∧
    (l.length : ℝ) ≤ denominator newX l ∧ denominator newX l ≤ 22801 * l.length := by
  induction l with
  | nil => norm_num [sumRows,numerator,denominator]
  | cons r l ih =>
    rcases ih with ⟨h1,h2,h3,h4⟩
    unfold numerator denominator at *
    cases r <;> simp only [sumRows, newX, label, List.length_cons, Nat.cast_add, Nat.cast_one] at * <;>
      repeat' apply And.intro
    all_goals linarith

theorem old_slope_bounds (l : Sample) (h : 0 < l.length) :
    0 ≤ slope oldX l ∧ slope oldX l ≤ 1/49 := by
  obtain ⟨h1,h2,h3⟩ := old_bounds l
  have hp : (0 : ℝ) < l.length := by exact_mod_cast h
  have hd : 0 < denominator oldX l := lt_of_lt_of_le hp h3
  exact ⟨div_nonneg h1 hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩

theorem mean_new_slope (n : ℕ) (hn : 0 < n) :
    49 / 45602 ≤ expect n (slope newX) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := expect_mono n (fun l => (49 / (22801 * (n:ℝ))) * sumRows label l +
      0 * sumRows label l + 0) (slope newX) (by
    intro l hl
    obtain ⟨h1,h2,h3,h4⟩ := new_bounds l
    rw [hl] at h3 h4
    have hd := lt_of_lt_of_le hn' h3
    simp only [zero_mul, add_zero, slope]
    apply (le_div_iff₀ hd).mpr
    have hk : 0 ≤ 49 / (22801 * (n:ℝ)) * sumRows label l := by positivity
    have hm := mul_le_mul_of_nonneg_left h4 hk
    have he : (49 / (22801 * (n:ℝ)) * sumRows label l) * (22801 * n) =
        49 * sumRows label l := by field_simp
    exact hm.trans (he.le.trans h2))
  rw [expect_affine, expect_hits] at h
  have he : 49 / (22801 * (n:ℝ)) * ((n:ℝ)/2) = 49/45602 := by field_simp; ring
  simpa [he] using h

noncomputable def test (f : Row → ℝ) : ℝ := (f .a + f .b + f .c + f .d)/4
noncomputable def residual (x : Row → ℝ) (l : Sample) (r : Row) := slope x l * x r - label r
noncomputable def meanError (n : ℕ) (x : Row → ℝ) :=
  expect n (fun l => test (residual x l))
noncomputable def errorVariance (n : ℕ) (x : Row → ℝ) :=
  expect n (fun l => test (fun r => (residual x l r)^2)) - (meanError n x)^2

theorem variance_centered (n : ℕ) (x : Row → ℝ) (c : ℝ) :
    expect n (fun l => test (fun r => (residual x l r - c)^2)) =
      errorVariance n x + (meanError n x - c)^2 := by
  trans expect n (fun l => 1 * test (fun r => (residual x l r)^2) +
    (-2*c) * test (residual x l) + c^2)
  · apply expect_congr
    intro l _
    unfold test
    ring
  · rw [expect_affine]
    unfold errorVariance meanError
    ring

theorem old_var_bound (n : ℕ) (hn : 0 < n) : errorVariance n oldX ≤ (26/49)^2 := by
  have h := expect_mono n (fun l => test (fun r => (residual oldX l r - (-23/49))^2))
      (fun _ => (26/49)^2) (by
    intro l hl
    obtain ⟨h0,h1⟩ := old_slope_bounds l (by rwa [hl])
    have he (r : Row) : (residual oldX l r - (-23/49))^2 ≤ (26/49)^2 := by
      have hr : -1 ≤ residual oldX l r ∧ residual oldX l r ≤ 3/49 := by
        cases r <;> simp only [residual,oldX,label] <;> constructor <;> linarith
      nlinarith [mul_nonneg (show 0 ≤ residual oldX l r + 1 by linarith [hr.1])
        (show 0 ≤ 3/49 - residual oldX l r by linarith [hr.2])]
    unfold test
    linarith [he .a,he .b,he .c,he .d])
  rw [expect_const, variance_centered] at h
  nlinarith [sq_nonneg (meanError n oldX - (-23/49))]

theorem new_var_bound (n : ℕ) (hn : 0 < n) :
    (1 + 200*(49/45602))/4 ≤ errorVariance n newX := by
  let m := meanError n newX
  have h := expect_mono n
    (fun l => 50 * slope newX l + 0 * slope newX l + 1/4)
    (fun l => test (fun r => (residual newX l r - m)^2)) (by
      intro l _
      unfold test residual
      simp only [newX, label]
      nlinarith [sq_nonneg (100*slope newX l - m - 1/2), sq_nonneg (slope newX l)])
  rw [expect_affine, variance_centered] at h
  dsimp [m] at h
  linarith [mean_new_slope n hn]

theorem variance_strictly_increases (n : ℕ) (hn : 0 < n) :
    errorVariance n oldX < errorVariance n newX := by
  linarith [old_var_bound n hn, new_var_bound n hn]

end RegressionIID



/-! Private concrete law for separate statistical counterexample checks. -/
namespace MO283344WitnessLaw
open MeasureTheory OMA.S_mo_283344.Statistical
open scoped ENNReal

def rowOld : Fin 4 → ℝ := ![1, 3, 49, 51]
def rowNew : Fin 4 → ℝ := ![149, 151, 49, 51]
def rowLabel : Fin 4 → ℝ := ![0, 0, 1, 1]

def observation (i : Fin 4) : Observation 1 :=
  ((fun _ => rowOld i, fun _ => rowNew i), rowLabel i)

noncomputable def rowLaw : Measure (Fin 4) := (1 / 4 : ℝ≥0∞) • Measure.count
noncomputable def law : Measure (Observation 1) := rowLaw.map observation

end MO283344WitnessLaw



namespace MO283344WitnessLaw
open MeasureTheory OMA.S_mo_283344.Statistical
open scoped BigOperators

noncomputable def scalarEstimator {N : ℕ} (X : Observation 1 → Feature 1)
    (sample : Fin N → Observation 1) : Feature 1 :=
  fun _ => (∑ i, X (sample i) 0 * response (sample i)) /
    (∑ i, (X (sample i) 0)^2)

end MO283344WitnessLaw


namespace RegressionIIDProduct
open RegressionIID MeasureTheory
open scoped BigOperators ENNReal

def row : Fin 4 → Row := ![.a, .b, .c, .d]
def dataList {n} (s : Fin n → Fin 4) : List Row := List.ofFn (fun i => row (s i))

noncomputable def uniformFour : Measure (Fin 4) := (1 / 4 : ℝ≥0∞) • Measure.count
instance : IsProbabilityMeasure uniformFour := by
  constructor
  norm_num [uniformFour, Measure.smul_apply, Measure.count_univ]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

noncomputable def sampleLaw (n : ℕ) := Measure.pi (fun _ : Fin n => uniformFour)

theorem integral_iid (n : ℕ) (F : (Fin n → Fin 4) → ℝ) :
    (∫ s, F s ∂sampleLaw n) = (1/4 : ℝ)^n * ∑ s, F s := by
  unfold sampleLaw
  rw [integral_fintype (Integrable.of_finite : Integrable F _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [measureReal_def, Measure.pi_singleton]
  simp [uniformFour, Measure.smul_apply]

theorem expand_head {n : ℕ} (F : (Fin (n+1) → Fin 4) → ℝ) :
    (∑ s, F s) = ∑ t : Fin n → Fin 4, ∑ r : Fin 4, F (Fin.cons r t) := by
  have h := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Fin 4))
    (fun p => F (Fin.cons p.1 p.2)) F (fun _ => rfl)
  rw [← h, Fintype.sum_prod_type, Finset.sum_comm]

theorem expand_last {n : ℕ} (F : (Fin (n+1) → Fin 4) → ℝ) :
    (∑ s, F s) = ∑ t : Fin n → Fin 4, ∑ r : Fin 4, F (Fin.snoc t r) := by
  have h := Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n+1) => Fin 4))
    (fun p => F (Fin.snoc p.2 p.1)) F (fun _ => rfl)
  rw [← h, Fintype.sum_prod_type, Finset.sum_comm]

theorem mean_rows (g : Row → ℝ) :
    ∑ r : Fin 4, g (row r) = g .a + g .b + g .c + g .d := by
  simp [Fin.sum_univ_succ, row, add_assoc]

theorem data_cons {n} (t : Fin n → Fin 4) (r : Fin 4) :
    dataList (Fin.cons r t) = row r :: dataList t := by
  simp [dataList, List.ofFn_succ]

theorem expect_training (n : ℕ) (f : Sample → ℝ) :
    expect n f = ∫ s : Fin n → Fin 4, f (dataList s) ∂sampleLaw n := by
  induction n generalizing f with
  | zero => rw [integral_iid]; simp [expect, dataList]
  | succ n ih =>
    rw [expect, ih, integral_iid, integral_iid, expand_head]
    simp_rw [data_cons]
    have h (t : Fin n → Fin 4) := mean_rows (fun r => f (r :: dataList t))
    simp_rw [h]
    rw [← Finset.sum_div, pow_succ]
    ring

theorem expect_training_test (n : ℕ) (f : Sample → Row → ℝ) :
    expect n (fun l => test (f l)) =
      ∫ s : Fin (n+1) → Fin 4,
        f (dataList (fun i => s i.castSucc)) (row (s (Fin.last n))) ∂sampleLaw (n+1) := by
  rw [expect_training, integral_iid, integral_iid, expand_last]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have h (t : Fin n → Fin 4) := mean_rows (f (dataList t))
  simp_rw [h]
  unfold test
  rw [← Finset.sum_div, pow_succ]
  ring

noncomputable def jointResidual (n : ℕ) (x : Row → ℝ) (s : Fin (n+1) → Fin 4) :=
  RegressionIID.residual x (dataList (fun i => s i.castSucc)) (row (s (Fin.last n)))

theorem centralVariance_eq (n : ℕ) (x : Row → ℝ) :
    (∫ s, (jointResidual n x s -
      ∫ t, jointResidual n x t ∂sampleLaw (n+1))^2 ∂sampleLaw (n+1)) = errorVariance n x := by
  have hmean := expect_training_test n (RegressionIID.residual x)
  let c := meanError n x
  have hm : (∫ s, jointResidual n x s ∂sampleLaw (n+1)) = c := hmean.symm
  rw [hm]
  have hc := expect_training_test n (fun l r => (RegressionIID.residual x l r - c)^2)
  change (∫ s, (jointResidual n x s - c)^2 ∂sampleLaw (n+1)) = _
  unfold jointResidual
  rw [← hc]
  have h := variance_centered n x c
  simpa [c] using h

theorem integral_observations {Y : Type*} [MeasurableSpace Y] (e : Fin 4 → Y)
    (n : ℕ) (F : (Fin n → Y) → ℝ) (hF : Measurable F) :
    (∫ t, F t ∂Measure.pi (fun _ : Fin n => uniformFour.map e)) =
      ∫ s : Fin n → Fin 4, F (fun i => e (s i)) ∂sampleLaw n := by
  have he : Measurable e := .of_discrete
  have hp : Measurable (fun (x : Fin n → Fin 4) i => e (x i)) :=
    measurable_pi_lambda _ (fun i => he.comp (measurable_pi_apply i))
  have hm := Measure.pi_map_pi (μ := fun _ : Fin n => uniformFour)
    (f := fun _ => e) (fun _ => he.aemeasurable)
  rw [← hm, integral_map hp.aemeasurable hF.aestronglyMeasurable]
  rfl

theorem centralVariance_observations {Y : Type*} [MeasurableSpace Y] (e : Fin 4 → Y)
    (n : ℕ) (x : Row → ℝ) (F : (Fin (n+1) → Y) → ℝ) (hF : Measurable F)
    (hfit : ∀ s, F (fun i => e (s i)) = jointResidual n x s) :
    let μ := Measure.pi (fun _ : Fin (n+1) => uniformFour.map e)
    (∫ t, (F t - ∫ u, F u ∂μ)^2 ∂μ) = errorVariance n x := by
  dsimp only
  let c := ∫ s : Fin (n+1) → Fin 4, F (fun i => e (s i)) ∂sampleLaw (n+1)
  rw [integral_observations e _ F hF]
  have hg : Measurable (fun t => (F t - c)^2) := (hF.sub measurable_const).pow_const 2
  change (∫ t, (F t - c)^2 ∂_) = _
  rw [integral_observations e _ (fun t => (F t - c)^2) hg]
  dsimp only [c]
  simp_rw [hfit]
  exact centralVariance_eq n x

/-- Every product sample of the mapped law belongs almost surely to the finite
coordinatewise image. The predicate does not need to be measurable. -/
theorem ae_observations {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (e : Fin 4 → Y) (n : ℕ) (P : (Fin n → Y) → Prop)
    (h : ∀ s : Fin n → Fin 4, P (fun i => e (s i))) :
    ∀ᵐ t ∂Measure.pi (fun _ : Fin n => uniformFour.map e), P t := by
  let f : (Fin n → Fin 4) → (Fin n → Y) := fun s i => e (s i)
  have he : Measurable e := .of_discrete
  have hf : Measurable f := measurable_pi_lambda _ (fun i => he.comp (measurable_pi_apply i))
  have hm := Measure.pi_map_pi (μ := fun _ : Fin n => uniformFour)
    (f := fun _ => e) (fun _ => he.aemeasurable)
  rw [← hm]
  have hs : MeasurableSet (Set.range f) := (Set.finite_range _).measurableSet
  have hr : ∀ᵐ t ∂(Measure.pi (fun _ : Fin n => uniformFour)).map f, t ∈ Set.range f :=
    (ae_map_iff hf.aemeasurable hs).2 (Filter.Eventually.of_forall fun s => ⟨s, rfl⟩)
  filter_upwards [hr] with t ht
  obtain ⟨s, rfl⟩ := ht
  exact h s

theorem memLp_observations {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (e : Fin 4 → Y) (n : ℕ) (F : (Fin n → Y) → ℝ) (hF : Measurable F) (p : ℝ≥0∞) :
    MemLp F p (Measure.pi (fun _ : Fin n => uniformFour.map e)) := by
  refine MemLp.of_bound hF.aestronglyMeasurable
      (∑ s : Fin n → Fin 4, ‖F (fun i => e (s i))‖) ?_
  apply ae_observations e n
  intro s
  exact Finset.single_le_sum (fun t _ => norm_nonneg (F (fun i => e (t i)))) (Finset.mem_univ s)

end RegressionIIDProduct



namespace MO283344WitnessConditions
open MeasureTheory MO283344WitnessLaw OMA.S_mo_283344.Statistical
open scoped BigOperators ENNReal

lemma observation_measurable : Measurable observation := measurable_of_finite _

instance rowLaw_probability : IsProbabilityMeasure rowLaw := by
  constructor
  norm_num [rowLaw, Measure.smul_apply, Measure.count_univ]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem lawIsProbabilityMeasure : IsProbabilityMeasure law :=
  Measure.isProbabilityMeasure_map observation_measurable.aemeasurable

lemma response_measurable : Measurable (response (d := 1)) := measurable_snd
lemma oldFeature_measurable : Measurable (oldFeature (d := 1)) := measurable_fst.comp measurable_fst
lemma newFeature_measurable : Measurable (newFeature (d := 1)) := measurable_snd.comp measurable_fst
lemma old_coordinate_measurable (j : Fin 1) : Measurable (fun z : Observation 1 => oldFeature z j) :=
  (measurable_pi_apply j).comp oldFeature_measurable
lemma new_coordinate_measurable (j : Fin 1) : Measurable (fun z : Observation 1 => newFeature z j) :=
  (measurable_pi_apply j).comp newFeature_measurable
lemma classSet_measurable (c : ℝ) : MeasurableSet {z : Observation 1 | response z = c} :=
  measurableSet_eq_fun response_measurable measurable_const

lemma integral_law (f : Observation 1 → ℝ) (hf : Measurable f) :
    (∫ z, f z ∂law) = (∑ i : Fin 4, f (observation i))/4 := by
  rw [law, integral_map observation_measurable.aemeasurable hf.aestronglyMeasurable,
    rowLaw, integral_smul_measure, integral_count]
  norm_num
  ring

lemma integral_class_law (c : ℝ) (f : Observation 1 → ℝ) (hf : Measurable f) :
    (∫ z in {z | response z = c}, f z ∂law) =
      (∑ i : Fin 4, if rowLabel i = c then f (observation i) else 0)/4 := by
  rw [← integral_indicator (classSet_measurable c),
    integral_law _ (hf.indicator (classSet_measurable c))]
  rfl

lemma classProbability_zero : classProbability law 0 = 1/2 := by
  have h := integral_class_law 0 (fun _ : Observation 1 => (1 : ℝ)) measurable_const
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h
  unfold classProbability
  rw [h]
  simp only [Fin.sum_univ_succ]
  norm_num [rowLabel, Matrix.cons_val_two, Matrix.cons_val_three]

lemma classProbability_one : classProbability law 1 = 1/2 := by
  have h := integral_class_law 1 (fun _ : Observation 1 => (1 : ℝ)) measurable_const
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h
  unfold classProbability
  rw [h]
  simp only [Fin.sum_univ_succ]
  norm_num [rowLabel, Matrix.cons_val_two, Matrix.cons_val_three]

lemma classMean_old_zero (j : Fin 1) : classMean law oldFeature 0 j = 2 := by
  rw [classMean, classProbability_zero, integral_class_law _ _ (old_coordinate_measurable j)]
  norm_num [observation, oldFeature, rowOld, rowLabel, Fin.sum_univ_succ]
lemma classMean_old_one (j : Fin 1) : classMean law oldFeature 1 j = 50 := by
  rw [classMean, classProbability_one, integral_class_law _ _ (old_coordinate_measurable j)]
  norm_num [observation, oldFeature, rowOld, rowLabel, Fin.sum_univ_succ]
lemma classMean_new_zero (j : Fin 1) : classMean law newFeature 0 j = 150 := by
  rw [classMean, classProbability_zero, integral_class_law _ _ (new_coordinate_measurable j)]
  norm_num [observation, newFeature, rowNew, rowLabel, Fin.sum_univ_succ]
lemma classMean_new_one (j : Fin 1) : classMean law newFeature 1 j = 50 := by
  rw [classMean, classProbability_one, integral_class_law _ _ (new_coordinate_measurable j)]
  norm_num [observation, newFeature, rowNew, rowLabel, Fin.sum_univ_succ]

theorem classCovariance_old (c : Fin 2) (j k : Fin 1) :
    classCovariance law oldFeature (c : ℝ) j k = 1 := by
  have hf : Measurable (fun z : Observation 1 =>
      (oldFeature z j - classMean law oldFeature (c:ℝ) j) *
      (oldFeature z k - classMean law oldFeature (c:ℝ) k)) :=
    ((old_coordinate_measurable j).sub measurable_const).mul
      ((old_coordinate_measurable k).sub measurable_const)
  rw [classCovariance, integral_class_law _ _ hf]
  fin_cases c <;> norm_num [classProbability_zero, classProbability_one, classMean_old_zero,
    classMean_old_one, observation, oldFeature, rowOld, rowLabel, Fin.sum_univ_succ]

theorem classCovariance_new (c : Fin 2) (j k : Fin 1) :
    classCovariance law newFeature (c : ℝ) j k = 1 := by
  have hf : Measurable (fun z : Observation 1 =>
      (newFeature z j - classMean law newFeature (c:ℝ) j) *
      (newFeature z k - classMean law newFeature (c:ℝ) k)) :=
    ((new_coordinate_measurable j).sub measurable_const).mul
      ((new_coordinate_measurable k).sub measurable_const)
  rw [classCovariance, integral_class_law _ _ hf]
  fin_cases c <;> norm_num [classProbability_zero, classProbability_one, classMean_new_zero,
    classMean_new_one, observation, newFeature, rowNew, rowLabel, Fin.sum_univ_succ]

theorem classComparison_law : ClassComparison law := by
  constructor
  · norm_num [meanSeparation, classMean_old_zero, classMean_old_one,
      classMean_new_zero, classMean_new_one, Fin.sum_univ_succ]
  · intro c
    funext j k
    rw [classCovariance_old, classCovariance_new]

lemma memLp_law (f : Observation 1 → ℝ) (hf : Measurable f) : MemLp f 2 law := by
  apply (memLp_map_measure_iff hf.aestronglyMeasurable observation_measurable.aemeasurable).2
  apply MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable
    (∑ i : Fin 4, ‖f (observation i)‖)
  exact Filter.Eventually.of_forall (fun i =>
    Finset.single_le_sum (fun j _ => norm_nonneg (f (observation j))) (Finset.mem_univ i))

lemma sharedLabels_law : SharedLabels law := by
  let lbl : Feature 1 → ℝ := fun v => if v 0 = 49 ∨ v 0 = 51 then 1 else 0
  have hs : MeasurableSet {v : Feature 1 | v 0 = (49:ℝ) ∨ v 0 = 51} :=
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).union
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
  have hl : Measurable lbl := Measurable.ite hs measurable_const measurable_const
  refine ⟨lbl, ?_⟩
  have hp : MeasurableSet {z : Observation 1 |
      response z = lbl (oldFeature z) ∧ response z = lbl (newFeature z)} :=
    (measurableSet_eq_fun response_measurable (hl.comp oldFeature_measurable)).inter
      (measurableSet_eq_fun response_measurable (hl.comp newFeature_measurable))
  apply (ae_map_iff observation_measurable.aemeasurable hp).2
  exact Filter.Eventually.of_forall (fun i => by
    fin_cases i <;> norm_num [lbl, observation, response, oldFeature, newFeature, rowOld, rowNew, rowLabel])

theorem lawConditions_law : LawConditions law := by
  refine ⟨?_, sharedLabels_law, ?_, ?_, ?_, ?_⟩
  · have hs : MeasurableSet {z : Observation 1 | response z = (0:ℝ) ∨ response z = 1} :=
      (classSet_measurable 0).union (classSet_measurable 1)
    apply (ae_map_iff observation_measurable.aemeasurable hs).2
    exact Filter.Eventually.of_forall (fun i => by
      fin_cases i <;> norm_num [observation, response, rowLabel])
  · rw [classProbability_zero]; norm_num
  · rw [classProbability_one]; norm_num
  · intro j; exact memLp_law _ (old_coordinate_measurable j)
  · intro j; exact memLp_law _ (new_coordinate_measurable j)

end MO283344WitnessConditions


/-! Private scalar estimator on arbitrary observations, and its admissibility
under the actual four-atom joint law. No risk comparison is assumed. -/
namespace MO283344WitnessLaw
open MeasureTheory OMA.S_mo_283344.Statistical OMA.S_mo_283344.Finite
open scoped BigOperators ENNReal

lemma measurable_oldFeature : Measurable (oldFeature : Observation 1 → Feature 1) :=
  measurable_fst.fst

lemma measurable_newFeature : Measurable (newFeature : Observation 1 → Feature 1) :=
  measurable_fst.snd

lemma measurable_scalarEstimator {N : ℕ} (X : Observation 1 → Feature 1)
    (hX : Measurable X) : Measurable (scalarEstimator (N := N) X) := by
  unfold scalarEstimator response
  fun_prop

lemma measurable_testResidual {N : ℕ} (X : Observation 1 → Feature 1)
    (hX : Measurable X) (β : (Fin N → Observation 1) → Feature 1)
    (hβ : Measurable β) : Measurable (testResidual X β) := by
  unfold testResidual trainingPart response
  fun_prop

lemma scalar_fullColumnRank {N : ℕ} (hN : 0 < N)
    (X : Observation 1 → Feature 1) (sample : Fin N → Observation 1)
    (hpos : ∀ i, 0 < X (sample i) 0) : FullColumnRank (design X sample) := by
  intro β γ hfit
  have hrow := congrFun hfit ⟨0, hN⟩
  simp only [fit, design, Fin.sum_univ_one, Fin.eq_zero] at hrow
  funext j
  have hj := Fin.eq_zero j
  subst j
  exact mul_left_cancel₀ (hpos ⟨0, hN⟩).ne' hrow

lemma scalar_normalEquation {N : ℕ} (hN : 0 < N)
    (X : Observation 1 → Feature 1) (sample : Fin N → Observation 1)
    (hpos : ∀ i, 0 < X (sample i) 0) :
    NormalEquation (design X sample) (responses sample) (scalarEstimator X sample) := by
  have hden : 0 < ∑ i, (X (sample i) 0)^2 := by
    apply Finset.sum_pos'
    · intro i hi
      exact sq_nonneg _
    · exact ⟨⟨0, hN⟩, Finset.mem_univ _, sq_pos_of_pos (hpos ⟨0, hN⟩)⟩
  intro j
  have hj := Fin.eq_zero j
  subst j
  simp only [fit, design, responses, scalarEstimator, Fin.sum_univ_one, Fin.eq_zero]
  calc
    _ = (∑ i, (X (sample i) 0)^2) *
          ((∑ i, X (sample i) 0 * response (sample i)) /
            (∑ i, (X (sample i) 0)^2)) -
          (∑ i, X (sample i) 0 * response (sample i)) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = 0 := by field_simp [hden.ne'] <;> ring

lemma oldFeature_observation_pos (i : Fin 4) : 0 < oldFeature (observation i) 0 := by
  fin_cases i <;> norm_num [oldFeature, observation, rowOld,
    Matrix.cons_val_two, Matrix.cons_val_three]

lemma newFeature_observation_pos (i : Fin 4) : 0 < newFeature (observation i) 0 := by
  fin_cases i <;> norm_num [newFeature, observation, rowNew,
    Matrix.cons_val_two, Matrix.cons_val_three]

lemma admissible_scalarEstimator {N : ℕ} (hN : 0 < N)
    (X : Observation 1 → Feature 1) (hX : Measurable X)
    (hpos : ∀ i : Fin 4, 0 < X (observation i) 0) :
    AdmissibleEstimator (N := N) law X (scalarEstimator (N := N) X) := by
  have hβ := measurable_scalarEstimator (N := N) X hX
  refine ⟨hβ, ?_, ?_⟩
  · apply RegressionIIDProduct.ae_observations observation N
    intro sample
    exact ⟨scalar_fullColumnRank hN X (fun i => observation (sample i)) (fun i => hpos _),
      scalar_normalEquation hN X (fun i => observation (sample i)) (fun i => hpos _)⟩
  · exact RegressionIIDProduct.memLp_observations observation (N + 1)
      (testResidual X (scalarEstimator X)) (measurable_testResidual X hX _ hβ) 2

theorem admissible_oldEstimator {N : ℕ} (hN : 0 < N) :
    AdmissibleEstimator (N := N) law oldFeature (scalarEstimator (N := N) oldFeature) :=
  admissible_scalarEstimator hN oldFeature measurable_oldFeature oldFeature_observation_pos

theorem admissible_newEstimator {N : ℕ} (hN : 0 < N) :
    AdmissibleEstimator (N := N) law newFeature (scalarEstimator (N := N) newFeature) :=
  admissible_scalarEstimator hN newFeature measurable_newFeature newFeature_observation_pos

end MO283344WitnessLaw


namespace MO283344WitnessRisk
open MO283344WitnessLaw OMA.S_mo_283344.Statistical MeasureTheory
open RegressionIIDProduct
open scoped BigOperators

theorem denom_sum {n : ℕ} (g : RegressionIID.Row → ℝ) (s : Fin n → Fin 4) :
    RegressionIID.sumRows g (dataList s) = ∑ i, g (row (s i)) := by
  induction n with
  | zero => simp [dataList, RegressionIID.sumRows]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    show RegressionIID.sumRows g (List.ofFn (fun i => row (s i))) = _
    rw [List.ofFn_succ, RegressionIID.sumRows]
    exact congrArg (g (row (s 0)) + ·) (ih (fun i => s i.succ))

theorem old_row (i : Fin 4) : oldFeature (observation i) 0 = RegressionIID.oldX (row i) := by
  fin_cases i <;> rfl

theorem new_row (i : Fin 4) : newFeature (observation i) 0 = RegressionIID.newX (row i) := by
  fin_cases i <;> rfl

theorem label_row (i : Fin 4) : response (observation i) = RegressionIID.label (row i) := by
  fin_cases i <;> rfl

theorem estimator_eq {n : ℕ} (X : Observation 1 → Feature 1) (x : RegressionIID.Row → ℝ)
    (hX : ∀ r, X (observation r) 0 = x (row r)) (s : Fin n → Fin 4) :
    scalarEstimator X (fun i => observation (s i)) 0 = RegressionIID.slope x (dataList s) := by
  unfold scalarEstimator RegressionIID.slope RegressionIID.numerator RegressionIID.denominator
  simp_rw [denom_sum, hX, label_row]

theorem residual_eq {n : ℕ} (X : Observation 1 → Feature 1) (x : RegressionIID.Row → ℝ)
    (hX : ∀ r, X (observation r) 0 = x (row r)) (s : Fin (n+1) → Fin 4) :
    testResidual X (scalarEstimator X) (fun i => observation (s i)) = jointResidual n x s := by
  have he : scalarEstimator X (trainingPart (fun i => observation (s i))) 0 =
      RegressionIID.slope x (dataList (fun i => s i.castSucc)) :=
    estimator_eq X x hX (fun i => s i.castSucc)
  unfold testResidual jointResidual RegressionIID.residual
  simp only [Fin.sum_univ_one, he, hX, label_row, mul_comm]

theorem variance_eq {n : ℕ} (X : Observation 1 → Feature 1) (x : RegressionIID.Row → ℝ)
    (hX : ∀ r, X (observation r) 0 = x (row r))
    (hm : Measurable (testResidual X (@scalarEstimator n X))) :
    testVariance law X (@scalarEstimator n X) = RegressionIID.errorVariance n x :=
  centralVariance_observations observation n x _ hm (residual_eq X x hX)
end MO283344WitnessRisk



namespace RegressionIIDConvergence
open RegressionIID Filter Topology

theorem sumRows_linear (f g : Row → ℝ) (a b : ℝ) (l : Sample) :
    sumRows (fun r => a * f r + b * g r) l = a * sumRows f l + b * sumRows g l := by
  induction l with
  | nil => simp [sumRows]
  | cons r l ih => simp only [sumRows, ih]; ring

theorem expect_sumRows (n : ℕ) (f : Row → ℝ) :
    expect n (sumRows f) = (n : ℝ) * test f := by
  induction n with
  | zero => simp [expect, sumRows]
  | succ n ih =>
    simp only [expect]
    trans expect n (fun l => 1 * sumRows f l + 0 * sumRows f l + test f)
    · apply expect_congr; intro l _; unfold test; simp only [sumRows]; ring
    · rw [expect_affine, ih]; push_cast; ring

theorem expect_sumRows_sq (n : ℕ) (f : Row → ℝ) (hf : test f = 0) :
    expect n (fun l => (sumRows f l)^2) = (n : ℝ) * test (fun r => (f r)^2) := by
  induction n with
  | zero => simp [expect, sumRows]
  | succ n ih =>
    simp only [expect]
    trans expect n (fun l => 1 * (sumRows f l)^2 + (2 * test f) * sumRows f l +
      test (fun r => (f r)^2))
    · apply expect_congr; intro l _; unfold test; simp only [sumRows]; ring
    · rw [expect_affine, ih, hf]; push_cast; ring

theorem expect_nonneg (n : ℕ) (f : Sample → ℝ) (hf : ∀ l, l.length = n → 0 ≤ f l) :
    0 ≤ expect n f := by
  have h := expect_mono n (fun _ => 0) f hf
  simpa [expect_const] using h

theorem expect_sq_ge (n : ℕ) (f : Sample → ℝ) : (expect n f)^2 ≤ expect n (fun l => (f l)^2) := by
  have h := expect_nonneg n (fun l => (f l - expect n f)^2) (fun l _ => sq_nonneg _)
  have he : expect n (fun l => (f l - expect n f)^2) =
      expect n (fun l => (f l)^2) - (expect n f)^2 := by
    trans expect n (fun l => 1 * (f l)^2 + (-2 * expect n f) * f l + (expect n f)^2)
    · apply expect_congr; intro l _; ring
    · rw [expect_affine]; ring
  rw [he] at h
  linarith

noncomputable def beta (x : Row → ℝ) : ℝ :=
  test (fun r => x r * label r) / test (fun r => (x r)^2)
noncomputable def centered (x : Row → ℝ) (r : Row) : ℝ := x r * label r - beta x * (x r)^2
noncomputable def moment (n : ℕ) (x : Row → ℝ) : ℝ :=
  expect n (fun l => (slope x l - beta x)^2)

theorem centered_test (x : Row → ℝ) (hx : test (fun r => (x r)^2) ≠ 0) :
    test (centered x) = 0 := by
  have he : test (centered x) = test (fun r => x r * label r) -
      beta x * test (fun r => (x r)^2) := by
    unfold test centered
    ring
  rw [he, beta, div_mul_cancel₀ _ hx]
  ring

theorem centered_sum (x : Row → ℝ) (l : Sample) :
    sumRows (centered x) l = numerator x l - beta x * denominator x l := by
  unfold centered numerator denominator
  simpa only [one_mul, neg_mul, sub_eq_add_neg] using
    sumRows_linear (fun r => x r * label r) (fun r => (x r)^2) 1 (-beta x) l

theorem moment_bound (x : Row → ℝ) (hx : test (fun r => (x r)^2) ≠ 0)
    (hden : ∀ l, (l.length : ℝ) ≤ denominator x l) (n : ℕ) (hn : 0 < n) :
    0 ≤ moment n x ∧ moment n x ≤ test (fun r => (centered x r)^2) / n := by
  constructor
  · exact expect_nonneg n _ (fun l _ => sq_nonneg _)
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have he := expect_mono n (fun l => (slope x l - beta x)^2)
      (fun l => (1 / (n : ℝ)^2) * (sumRows (centered x) l)^2 +
        0 * (sumRows (centered x) l)^2 + 0) (by
        intro l hl
        have hd : (n : ℝ) ≤ denominator x l := by simpa [hl] using hden l
        have hdp : 0 < denominator x l := hn'.trans_le hd
        have hsub : slope x l - beta x = sumRows (centered x) l / denominator x l := by
          rw [centered_sum]; unfold slope; field_simp
        rw [hsub, div_pow]
        simp only [zero_mul, add_zero, one_div_mul_eq_div]
        apply div_le_div_of_nonneg_left (sq_nonneg _)
        · positivity
        · nlinarith)
    rw [expect_affine, expect_sumRows_sq n _ (centered_test x hx)] at he
    have hcancel : 1 / (n : ℝ)^2 * ((n : ℝ) * test (fun r => (centered x r)^2)) =
        test (fun r => (centered x r)^2) / n := by field_simp
    simpa only [moment, zero_mul, add_zero, hcancel] using he

theorem moment_tendsto (x : Row → ℝ) (hx : test (fun r => (x r)^2) ≠ 0)
    (hden : ∀ l, (l.length : ℝ) ≤ denominator x l) :
    Tendsto (fun n => moment n x) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (moment_bound x hx hden n hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (moment_bound x hx hden n hn).2
  · exact tendsto_const_div_atTop_nhds_zero_nat _

theorem slope_mean_tendsto (x : Row → ℝ) (hx : test (fun r => (x r)^2) ≠ 0)
    (hden : ∀ l, (l.length : ℝ) ≤ denominator x l) :
    Tendsto (fun n => expect n (slope x)) atTop (𝓝 (beta x)) := by
  have hm := moment_tendsto x hx hden
  have hsq : Tendsto (fun n => (expect n (fun l => slope x l - beta x))^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _) (fun n => expect_sq_ge n _ ) hm
  have habs : Tendsto (fun n => |expect n (fun l => slope x l - beta x)|) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsq.sqrt
  have hz := (tendsto_zero_iff_abs_tendsto_zero _).mpr habs
  have ha := hz.add_const (beta x)
  convert ha using 1
  · funext n
    have he := expect_affine n (slope x) (slope x) 1 0 (-beta x)
    simp only [one_mul, zero_mul, add_zero] at he
    simp only [sub_eq_add_neg]
    linarith
  · ring

theorem slope_square_tendsto (x : Row → ℝ) (hx : test (fun r => (x r)^2) ≠ 0)
    (hden : ∀ l, (l.length : ℝ) ≤ denominator x l) :
    Tendsto (fun n => expect n (fun l => (slope x l)^2)) atTop (𝓝 ((beta x)^2)) := by
  have h := ((moment_tendsto x hx hden).add
    ((slope_mean_tendsto x hx hden).const_mul (2 * beta x))).sub_const ((beta x)^2)
  convert h using 1
  · funext n
    unfold moment
    have he := expect_affine n (fun l => (slope x l)^2) (slope x) 1 (-2 * beta x) ((beta x)^2)
    have hc : expect n (fun l => (slope x l - beta x)^2) =
        expect n (fun l => 1 * (slope x l)^2 + (-2 * beta x) * slope x l + (beta x)^2) := by
      apply expect_congr; intro l _; ring
    rw [hc, he]; ring
  · ring

theorem variance_tendsto (x : Row → ℝ) (hx : test (fun r => (x r)^2) ≠ 0)
    (hden : ∀ l, (l.length : ℝ) ≤ denominator x l) :
    Tendsto (fun n => errorVariance n x) atTop
      (𝓝 (test (fun r => (beta x * x r - label r)^2) -
        (test (fun r => beta x * x r - label r))^2)) := by
  have hmean := ((slope_mean_tendsto x hx hden).const_mul (test x)).sub_const (test label)
  have hsecond := (((slope_square_tendsto x hx hden).const_mul (test (fun r => (x r)^2))).sub
    ((slope_mean_tendsto x hx hden).const_mul (2 * test (fun r => x r * label r)))).add_const
      (test (fun r => (label r)^2))
  have h := hsecond.sub (hmean.pow 2)
  convert h using 1
  · funext n
    have hm : meanError n x = test x * expect n (slope x) - test label := by
      unfold meanError
      trans expect n (fun l => test x * slope x l + 0 * slope x l - test label)
      · apply expect_congr; intro l _; unfold test RegressionIID.residual; ring
      · simpa only [sub_eq_add_neg, zero_mul, add_zero] using expect_affine n (slope x) (slope x) (test x) 0 (-test label)
    have hs : expect n (fun l => test (fun r => (RegressionIID.residual x l r)^2)) =
        test (fun r => (x r)^2) * expect n (fun l => (slope x l)^2) -
          2 * test (fun r => x r * label r) * expect n (slope x) + test (fun r => (label r)^2) := by
      trans expect n (fun l => test (fun r => (x r)^2) * (slope x l)^2 +
        (-2 * test (fun r => x r * label r)) * slope x l + test (fun r => (label r)^2))
      · apply expect_congr; intro l _; unfold test RegressionIID.residual; ring
      · rw [expect_affine]; ring
    unfold errorVariance
    rw [hm, hs]
  · congr 1
    unfold test
    ring

theorem old_variance_tendsto :
    Tendsto (fun n => errorVariance n oldX) atTop
      (𝓝 (test (fun r => (beta oldX * oldX r - label r)^2) -
        (test (fun r => beta oldX * oldX r - label r))^2)) :=
  variance_tendsto oldX (by norm_num [test,oldX]) (fun l => (old_bounds l).2.2)

theorem new_variance_tendsto :
    Tendsto (fun n => errorVariance n newX) atTop
      (𝓝 (test (fun r => (beta newX * newX r - label r)^2) -
        (test (fun r => beta newX * newX r - label r))^2)) :=
  variance_tendsto newX (by norm_num [test,newX]) (fun l => (new_bounds l).2.2.1)

end RegressionIIDConvergence


namespace MO283344WitnessRisk
open MO283344WitnessLaw OMA.S_mo_283344.Statistical RegressionIID
open RegressionIIDConvergence MeasureTheory Filter Topology

theorem statistical_reversal {N : ℕ} (hn : 0 < N)
    (hm : Measurable (testResidual oldFeature (@scalarEstimator N oldFeature)))
    (hm' : Measurable (testResidual newFeature (@scalarEstimator N newFeature))) :
    testVariance law oldFeature (@scalarEstimator N oldFeature) <
      testVariance law newFeature (@scalarEstimator N newFeature) := by
  rw [variance_eq oldFeature oldX old_row hm, variance_eq newFeature newX new_row hm']
  exact variance_strictly_increases N hn

theorem both_statistical_claims_false
    [IsProbabilityMeasure law] (hlaw : LawConditions law) (hclass : ClassComparison law)
    (hm : ∀ n : ℕ, Measurable (testResidual oldFeature (@scalarEstimator (n+1) oldFeature)))
    (hm' : ∀ n : ℕ, Measurable (testResidual newFeature (@scalarEstimator (n+1) newFeature)))
    (ha : ∀ n : ℕ, AdmissibleEstimator law oldFeature (@scalarEstimator (n+1) oldFeature))
    (ha' : ∀ n : ℕ, AdmissibleEstimator law newFeature (@scalarEstimator (n+1) newFeature)) :
    ¬ statisticalConjecture ∧ ¬ asymptoticConjecture := by
  constructor
  · intro h
    have hf := h 1 1 law _ _ Nat.zero_lt_one hlaw hclass (ha 0) (ha' 0)
    exact (not_lt_of_gt (statistical_reversal Nat.zero_lt_one (hm 0) (hm' 0))) hf
  · intro h
    have ho := old_variance_tendsto.comp (tendsto_add_atTop_nat 1)
    have hn := new_variance_tendsto.comp (tendsto_add_atTop_nat 1)
    let v (x : Row → ℝ) := test (fun r => (beta x * x r - label r)^2) -
      (test (fun r => beta x * x r - label r))^2
    have ho' : Tendsto (fun n => testVariance law oldFeature (@scalarEstimator (n+1) oldFeature))
        atTop (𝓝 (v oldX)) := by
      simpa only [v, Function.comp_def, variance_eq oldFeature oldX old_row (hm _)] using ho
    have hn' : Tendsto (fun n => testVariance law newFeature (@scalarEstimator (n+1) newFeature))
        atTop (𝓝 (v newX)) := by
      simpa only [v, Function.comp_def, variance_eq newFeature newX new_row (hm' _)] using hn
    have hf := h 1 law (fun n => @scalarEstimator (n+1) oldFeature)
      (fun n => @scalarEstimator (n+1) newFeature) hlaw hclass
      (Eventually.of_forall fun n => ⟨ha n, ha' n⟩) _ _ ho' hn'
    norm_num [v,beta,test,oldX,newX,label] at hf

end MO283344WitnessRisk


namespace MO283344WitnessRisk
open MO283344WitnessLaw MO283344WitnessConditions OMA.S_mo_283344.Statistical MeasureTheory

theorem separate_statistical_disproofs : ¬ statisticalConjecture ∧ ¬ asymptoticConjecture := by
  letI : IsProbabilityMeasure law := lawIsProbabilityMeasure
  exact both_statistical_claims_false lawConditions_law classComparison_law
    (fun n => measurable_testResidual oldFeature measurable_oldFeature _
      (measurable_scalarEstimator oldFeature measurable_oldFeature))
    (fun n => measurable_testResidual newFeature measurable_newFeature _
      (measurable_scalarEstimator newFeature measurable_newFeature))
    (fun n => admissible_oldEstimator (Nat.succ_pos n))
    (fun n => admissible_newEstimator (Nat.succ_pos n))

end MO283344WitnessRisk

namespace RegressionCounterexample
open OMA.S_mo_283344

theorem refutes_each_comparison :
    (¬ Finite.finiteConjecture) ∧ (¬ Statistical.statisticalConjecture) ∧
      (¬ Statistical.asymptoticConjecture) :=
  ⟨Finite.not_finiteConjecture, MO283344WitnessRisk.separate_statistical_disproofs⟩

end RegressionCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_283344.main) := by
  intro conjectures
  exact RegressionCounterexample.refutes_each_comparison.2.2 conjectures.2.2
