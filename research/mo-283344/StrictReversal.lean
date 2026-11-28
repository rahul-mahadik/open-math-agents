import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic

/-!
# A strict counterexample to increasing class separation in least squares

Question by le4m, MathOverflow 283344 (October 2017).
https://mathoverflow.net/questions/283344/

In 2017 user44143 observed that dilating a two-point design can leave the
residuals equal. Here both classes have variance one, every between-class
distance increases, and the residuals get strictly worse. The theorem
covers the observed four-row design, every positive iid training size with
an independent test draw, and the limits of those variances. The regression
is through the origin, as in the question's displayed normal equations.

Old features: 1, 3, 49, 51. New features: 149, 151, 49, 51. Labels: 0, 0, 1, 1.
Each row has probability 1/4. Class means grow farther apart, from 48 to 100.
-/
namespace RegressionCounterexample

inductive Row | a | b | c | d
abbrev Sample := List Row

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

noncomputable def test (f : Row → ℝ) : ℝ := (f .a + f .b + f .c + f .d)/4
noncomputable def residual (x : Row → ℝ) (l : Sample) (r : Row) := slope x l * x r - label r
noncomputable def meanError (n : ℕ) (x : Row → ℝ) :=
  expect n (fun l => test (residual x l))
noncomputable def errorVariance (n : ℕ) (x : Row → ℝ) :=
  expect n (fun l => test (fun r => (residual x l r)^2)) - (meanError n x)^2

/-- Squared Euclidean residual norm on the whole four-row design. -/
noncomputable def trainingError (x : Row → ℝ) : ℝ :=
  let l := [Row.a, Row.b, Row.c, Row.d]
  sumRows (fun r => (residual x l r)^2) l

/-- The class centers are midpoints because the two rows in each class
have equal weight. -/
noncomputable def centerGap (x : Row → ℝ) : ℝ :=
  |(x .a + x .b)/2 - (x .c + x .d)/2|

end RegressionCounterexample

namespace RegressionIID

open RegressionCounterexample

def oldX : Row → ℝ | .a => 1 | .b => 3 | .c => 49 | .d => 51
def newX : Row → ℝ | .a => 149 | .b => 151 | .c => 49 | .d => 51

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

theorem variance_centered (n : ℕ) (x : Row → ℝ) (c : ℝ) :
    expect n (fun l => test (fun r => (RegressionCounterexample.residual x l r - c)^2)) =
      errorVariance n x + (meanError n x - c)^2 := by
  trans expect n (fun l => 1 * test (fun r => (RegressionCounterexample.residual x l r)^2) +
    (-2*c) * test (RegressionCounterexample.residual x l) + c^2)
  · apply expect_congr
    intro l _
    unfold test
    ring
  · rw [expect_affine]
    unfold errorVariance meanError
    ring

theorem old_var_bound (n : ℕ) (hn : 0 < n) : errorVariance n oldX ≤ (26/49)^2 := by
  have h := expect_mono n (fun l => test (fun r => (RegressionCounterexample.residual oldX l r - (-23/49))^2))
      (fun _ => (26/49)^2) (by
    intro l hl
    obtain ⟨h0,h1⟩ := old_slope_bounds l (by rwa [hl])
    have he (r : Row) : (RegressionCounterexample.residual oldX l r - (-23/49))^2 ≤ (26/49)^2 := by
      have hr : -1 ≤ RegressionCounterexample.residual oldX l r ∧ RegressionCounterexample.residual oldX l r ≤ 3/49 := by
        cases r <;> simp only [RegressionCounterexample.residual,oldX,label] <;> constructor <;> linarith
      nlinarith [mul_nonneg (show 0 ≤ RegressionCounterexample.residual oldX l r + 1 by linarith [hr.1])
        (show 0 ≤ 3/49 - RegressionCounterexample.residual oldX l r by linarith [hr.2])]
    unfold test
    linarith [he .a,he .b,he .c,he .d])
  rw [expect_const, variance_centered] at h
  nlinarith [sq_nonneg (meanError n oldX - (-23/49))]

theorem new_var_bound (n : ℕ) (hn : 0 < n) :
    (1 + 200*(49/45602))/4 ≤ errorVariance n newX := by
  let m := meanError n newX
  have h := expect_mono n
    (fun l => 50 * slope newX l + 0 * slope newX l + 1/4)
    (fun l => test (fun r => (RegressionCounterexample.residual newX l r - m)^2)) (by
      intro l _
      unfold test RegressionCounterexample.residual
      simp only [newX, label]
      nlinarith [sq_nonneg (100*slope newX l - m - 1/2), sq_nonneg (slope newX l)])
  rw [expect_affine, variance_centered] at h
  dsimp [m] at h
  linarith [mean_new_slope n hn]

theorem variance_strictly_increases (n : ℕ) (hn : 0 < n) :
    errorVariance n oldX < errorVariance n newX := by
  linarith [old_var_bound n hn, new_var_bound n hn]


theorem finite_and_geometry :
    (∀ r, 0 < oldX r ∧ 0 < newX r) ∧
    oldX .a ≠ oldX .b ∧ oldX .c ≠ oldX .d ∧
    (∀ i j, label i = label j → |oldX i - oldX j| = |newX i - newX j|) ∧
    (∀ i j, label i ≠ label j → |oldX i - oldX j| < |newX i - newX j|) ∧
    centerGap oldX < centerGap newX ∧
    trainingError oldX < trainingError newX := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r; cases r <;> norm_num [oldX, newX]
  · norm_num [oldX]
  · norm_num [oldX]
  · intro i j; cases i <;> cases j <;> norm_num [label, oldX, newX]
  · intro i j; cases i <;> cases j <;> norm_num [label, oldX, newX]
  · norm_num [centerGap,oldX,newX]
  · norm_num [trainingError,RegressionCounterexample.residual,slope,numerator,denominator,sumRows,oldX,newX,label]

end RegressionIID

namespace RegressionIIDConvergence
open RegressionIID RegressionCounterexample Filter Topology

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
      · apply expect_congr; intro l _; unfold test RegressionCounterexample.residual; ring
      · simpa only [sub_eq_add_neg, zero_mul, add_zero] using expect_affine n (slope x) (slope x) (test x) 0 (-test label)
    have hs : expect n (fun l => test (fun r => (RegressionCounterexample.residual x l r)^2)) =
        test (fun r => (x r)^2) * expect n (fun l => (slope x l)^2) -
          2 * test (fun r => x r * label r) * expect n (slope x) + test (fun r => (label r)^2) := by
      trans expect n (fun l => test (fun r => (x r)^2) * (slope x l)^2 +
        (-2 * test (fun r => x r * label r)) * slope x l + test (fun r => (label r)^2))
      · apply expect_congr; intro l _; unfold test RegressionCounterexample.residual; ring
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

namespace RegressionCounterexample
open RegressionIID RegressionIIDConvergence

theorem strictReversal : ∃ (x x' : Row → ℝ) (v v' : ℝ),
    (∀ r, 0 < x r ∧ 0 < x' r) ∧
    x .a ≠ x .b ∧ x .c ≠ x .d ∧
    (∀ i j, label i = label j → |x i - x j| = |x' i - x' j|) ∧
    (∀ i j, label i ≠ label j → |x i - x j| < |x' i - x' j|) ∧
    centerGap x < centerGap x' ∧
    trainingError x < trainingError x' ∧
    (∀ n : ℕ, 0 < n → errorVariance n x < errorVariance n x') ∧
    Filter.Tendsto (fun n => errorVariance n x) Filter.atTop (nhds v) ∧
    Filter.Tendsto (fun n => errorVariance n x') Filter.atTop (nhds v') ∧
    v < v' := by
  obtain ⟨hpos, ha, hc, hwithin, hbetween, hcenters, htrain⟩ := finite_and_geometry
  refine ⟨oldX, newX, _, _, hpos, ha, hc, hwithin, hbetween, hcenters, htrain,
    variance_strictly_increases, old_variance_tendsto, new_variance_tendsto, ?_⟩
  norm_num [beta, test, oldX, newX, label]

end RegressionCounterexample
