import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Tactic.Ring

/-! Countable Gaussian non-atomicity identifies weak and strict sampled
negative-drift survival events for every pre-Brownian process realization.
This is a supporting probability bridge, not an argmax tail estimate. -/

open MeasureTheory ProbabilityTheory

namespace ArgmaxStrictSurvival

lemma gaussian_hasLaw_ae_ne
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {m : ℝ} {v : NNReal} (hX : HasLaw X (gaussianReal m v) P)
    (hv : v ≠ 0) (a : ℝ) : ∀ᵐ ω ∂P, X ω ≠ a := by
  let := nullSingletonClass_gaussianReal (μ := m) hv
  have hzero : P {ω | X ω = a} = 0 := by
    have h := hX.measure_eq (p := fun x => x = a) (measurableSet_singleton a)
    simpa using h
  apply ae_iff.mpr
  simpa only [not_not] using hzero

lemma weak_strict_survival_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : ℕ → Ω → ℝ)
    (hS : ∀ᵐ ω ∂P, ∀ n, S n ω ≠ 0) :
    {ω | ∀ n, S n ω ≤ 0} =ᵐ[P] {ω | ∀ n, S n ω < 0} := by
  filter_upwards [hS] with ω hω
  change (∀ n, S n ω ≤ 0) = (∀ n, S n ω < 0)
  apply propext
  constructor
  · intro h n
    exact lt_of_le_of_ne (h n) (hω n)
  · intro h n
    exact (h n).le

lemma weak_strict_survival_real_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : ℕ → Ω → ℝ)
    (hS : ∀ᵐ ω ∂P, ∀ n, S n ω ≠ 0) :
    P.real {ω | ∀ n, S n ω ≤ 0} = P.real {ω | ∀ n, S n ω < 0} := by
  exact congrArg ENNReal.toReal (measure_congr (weak_strict_survival_ae S hS))

theorem sampled_drifted_values_ae_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : NNReal → Ω → ℝ} (hB : IsPreBrownianReal B P) (d : ℝ) :
    ∀ᵐ ω ∂P, ∀ n : ℕ,
      B ((n + 1 : ℕ) : NNReal) ω - d * (n + 1 : ℕ) ≠ 0 := by
  apply ae_all_iff.mpr
  intro n
  have hLaw : HasLaw
      (fun ω => B ((n + 1 : ℕ) : NNReal) ω - d * (n + 1 : ℕ))
      (gaussianReal (-((n + 1 : ℕ) : ℝ) * d) ((n + 1 : ℕ) : NNReal)) P := by
    have h := gaussianReal_sub_const (hB.hasLaw_eval ((n + 1 : ℕ) : NNReal))
      (d * (n + 1 : ℕ))
    convert h using 1; congr 1; ring
  exact gaussian_hasLaw_ae_ne hLaw (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) 0

theorem sampled_weak_strict_survival_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : NNReal → Ω → ℝ} (hB : IsPreBrownianReal B P) (d : ℝ) :
    {ω | ∀ n : ℕ, B ((n + 1 : ℕ) : NNReal) ω - d * (n + 1 : ℕ) ≤ 0} =ᵐ[P]
      {ω | ∀ n : ℕ, B ((n + 1 : ℕ) : NNReal) ω - d * (n + 1 : ℕ) < 0} :=
  weak_strict_survival_ae _ (sampled_drifted_values_ae_ne_zero hB d)

theorem sampled_weak_strict_survival_real_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : NNReal → Ω → ℝ} (hB : IsPreBrownianReal B P) (d : ℝ) :
    P.real {ω | ∀ n : ℕ, B ((n + 1 : ℕ) : NNReal) ω - d * (n + 1 : ℕ) ≤ 0} =
      P.real {ω | ∀ n : ℕ, B ((n + 1 : ℕ) : NNReal) ω - d * (n + 1 : ℕ) < 0} := by
  exact congrArg ENNReal.toReal (measure_congr (sampled_weak_strict_survival_ae hB d))

end ArgmaxStrictSurvival
