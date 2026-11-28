import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A uniform finite barrier for any family with the sampled drifted-Gaussian
marginals. No independence is needed, and only a.e. measurability is used. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ArgmaxGaussianBarrier

theorem gaussian_upper_tail (n : ℕ) (d K : ℝ) (hd : 0 ≤ d) :
    (gaussianReal (-(n : ℝ) * d) (n : NNReal)).real (Set.Ioi K) ≤
      Real.exp (-d * K) * Real.exp (-(d ^ 2 / 2) * (n : ℝ)) := by
  have h := measure_ge_le_exp_mul_mgf
    (μ := gaussianReal (-(n : ℝ) * d) (n : NNReal)) (X := id) K hd
    (integrable_exp_mul_gaussianReal d)
  rw [mgf_id_gaussianReal] at h
  simp only [NNReal.coe_natCast] at h
  have heq : (-(n : ℝ) * d) * d + (n : ℝ) * d ^ 2 / 2 =
      -(d ^ 2 / 2) * (n : ℝ) := by ring
  rw [heq] at h
  exact (measureReal_mono (fun x hx => (show K < x from hx).le)).trans h

theorem geometric_union_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (A : ℕ → Set Ω) (C q : ℝ) (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hA : ∀ n, P.real (A n) ≤ C * q ^ n) :
    P.real (⋃ n, A n) ≤ C / (1 - q) := by
  have hnorm : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  have hsum : Summable (fun n : ℕ => C * q ^ n) :=
    (summable_geometric_of_norm_lt_one hnorm).mul_left C
  have htotal : (∑' n : ℕ, C * q ^ n) = C / (1 - q) := by
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm, div_eq_mul_inv]
  have hbound : P (⋃ n, A n) ≤ ENNReal.ofReal (C / (1 - q)) := by
    calc
      _ ≤ ∑' n, P (A n) := measure_iUnion_le _
      _ ≤ ∑' n, ENNReal.ofReal (C * q ^ n) := by
        apply ENNReal.tsum_le_tsum
        intro n
        simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
          ENNReal.ofReal_le_ofReal (hA n)
      _ = ENNReal.ofReal (C / (1 - q)) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hC (pow_nonneg hq0 n)) hsum,
          htotal]
  have hnonneg : 0 ≤ C / (1 - q) := div_nonneg hC (sub_nonneg.mpr hq1.le)
  simpa only [measureReal_def, ENNReal.toReal_ofReal hnonneg] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

lemma exists_barrier_scale (d q : ℝ) (hd : 0 < d) (hq : q < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ Real.exp (-d * K) / (1 - q) ≤ 1 / 2 := by
  let c := (1 - q) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  let K := max 0 (-Real.log c / d)
  have hK : 0 ≤ K := le_max_left _ _
  have hlog : -Real.log c ≤ K * d :=
    (div_le_iff₀ hd).mp (le_max_right _ _)
  have he : Real.exp (-d * K) ≤ c := by
    calc
      _ ≤ Real.exp (Real.log c) := Real.exp_le_exp.mpr (by nlinarith)
      _ = c := Real.exp_log hc
  refine ⟨K, hK, ?_⟩
  apply (div_le_iff₀ (by linarith : 0 < 1 - q)).mpr
  dsimp [c] at he
  linarith

/-- A barrier depending only on the positive drift parameter works uniformly
over all probability-space realizations with the specified one-time laws. -/
theorem exists_uniform_gaussian_barrier (d : ℝ) (hd : 0 < d) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (S : ℕ → Ω → ℝ),
        (∀ n, HasLaw (S n) (gaussianReal (-(n : ℝ) * d) (n : NNReal)) P) →
        (1 / 2 : ℝ) ≤ P.real {ω | ∀ n, S n ω ≤ K} := by
  let q := Real.exp (-(d ^ 2 / 2))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    dsimp [q]
    apply Real.exp_lt_one_iff.mpr
    nlinarith
  obtain ⟨K, hK, hscale⟩ := exists_barrier_scale d q hd hq1
  refine ⟨K, hK, ?_⟩
  intro Ω _ P _ S hS
  let A : ℕ → Set Ω := fun n => {ω | K < S n ω}
  have hA (n : ℕ) : P.real (A n) ≤ Real.exp (-d * K) * q ^ n := by
    have h := gaussian_upper_tail n d K hd.le
    rw [show Real.exp (-(d ^ 2 / 2) * (n : ℝ)) = q ^ n by
      dsimp [q]; rw [mul_comm, Real.exp_nat_mul]] at h
    exact ((hS n).measureReal_eq measurableSet_Ioi).trans_le h
  have hunion : P.real (⋃ n, A n) ≤ 1 / 2 :=
    (geometric_union_bound P A (Real.exp (-d * K)) q (Real.exp_pos _).le hq0 hq1 hA).trans hscale
  have hnull : NullMeasurableSet (⋃ n, A n) P :=
    NullMeasurableSet.iUnion (fun n =>
      (hS n).aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi)
  have hcompl : (⋃ n, A n)ᶜ = {ω | ∀ n, S n ω ≤ K} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt, A]
  rw [← hcompl, measureReal_compl₀ hnull, probReal_univ]
  linarith

end ArgmaxGaussianBarrier

namespace ArgmaxNegativeWalkSurvival

lemma gaussian_iic_real_pos (m a : ℝ) :
    0 < (gaussianReal m 1).real (Set.Iic a) := by
  apply ENNReal.toReal_pos
  · intro hzero
    have h := (gaussianReal_absolutelyContinuous' m one_ne_zero) hzero
    simp at h
  · exact measure_ne_top _ _

/-- Negative-drift Gaussian samples of any pre-Brownian process have a
uniformly positive probability of never exceeding zero at positive integers. -/
theorem exists_uniform_negative_walk_survival (d : ℝ) (hd : 0 < d) :
    ∃ r : ℝ, 0 < r ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B : NNReal → Ω → ℝ), IsPreBrownianReal B P →
        r ≤ P.real {ω | ∀ n : ℕ,
          B ((n + 1 : ℕ) : NNReal) ω - d * (n + 1 : ℕ) ≤ 0} := by
  obtain ⟨K, hK, hbarrier⟩ := ArgmaxGaussianBarrier.exists_uniform_gaussian_barrier d hd
  let α := (gaussianReal (-d) 1).real (Set.Iic (-K))
  have hα : 0 < α := gaussian_iic_real_pos (-d) (-K)
  refine ⟨α / 2, half_pos hα, ?_⟩
  intro Ω _ P _ B hB
  let S : ℕ → Ω → ℝ := fun n ω => B (1 + (n : NNReal)) ω - B 1 ω - d * (n : ℝ)
  let X : Ω → ℝ := fun ω => B 1 ω - d
  have hSlaw (n : ℕ) : HasLaw (S n)
      (gaussianReal (-(n : ℝ) * d) (n : NNReal)) P := by
    have h := gaussianReal_sub_const ((hB.shift 1).hasLaw_eval (n : NNReal)) (d * (n : ℝ))
    convert h using 1; congr 1; ring
  have hXlaw : HasLaw X (gaussianReal (-d) 1) P := by
    simpa only [zero_sub] using gaussianReal_sub_const (hB.hasLaw_eval 1) d
  let E : Set (ℕ → ℝ) := {f | ∀ n, f n ≤ K}
  have hE : MeasurableSet E := by
    simp only [E, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro n
    exact measurableSet_le (measurable_pi_apply n) measurable_const
  let F : Set Ω := (fun ω n => S n ω) ⁻¹' E
  let A : Set Ω := X ⁻¹' Set.Iic (-K)
  have hF : (1 / 2 : ℝ) ≤ P.real F := hbarrier Ω P S hSlaw
  have hA : P.real A = α := hXlaw.measureReal_eq measurableSet_Iic
  have hInd : IndepFun (fun ω n => S n ω) X P := by
    exact (hB.indepFun_shift 1).comp
      (φ := fun f : NNReal → ℝ => fun n : ℕ => f (n : NNReal) - d * (n : ℝ))
      (ψ := fun g : Set.Iic (1 : NNReal) → ℝ => g ⟨1, by simp⟩ - d)
      (by fun_prop) (by fun_prop)
  have hinter : P.real (F ∩ A) = P.real F * P.real A := by
    have h := hInd.measure_inter_preimage_eq_mul E (Set.Iic (-K)) hE measurableSet_Iic
    simpa only [measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal h
  have hsub : F ∩ A ⊆ {ω | ∀ n : ℕ,
      B ((n + 1 : ℕ) : NNReal) ω - d * (n + 1 : ℕ) ≤ 0} := by
    intro ω hω n
    have hf : B (1 + (n : NNReal)) ω - B 1 ω - d * (n : ℝ) ≤ K := hω.1 n
    have ha : B 1 ω - d ≤ -K := hω.2
    have ht : ((n + 1 : ℕ) : NNReal) = 1 + (n : NNReal) := by simp [add_comm]
    rw [ht]
    push_cast
    nlinarith
  calc
    α / 2 ≤ P.real F * α := by nlinarith
    _ = P.real (F ∩ A) := by rw [hinter, hA]
    _ ≤ _ := measureReal_mono hsub

end ArgmaxNegativeWalkSurvival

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

namespace ArgmaxStrictSurvival

/-- For every strictly negative drift, strict negative survival at every
positive integer has a positive bound uniform over pre-Brownian versions. -/
theorem exists_uniform_strict_negative_walk_survival (d : ℝ) (hd : 0 < d) :
    ∃ r : ℝ, 0 < r ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B : NNReal → Ω → ℝ), IsPreBrownianReal B P →
        r ≤ P.real {ω | ∀ n : ℕ,
          B ((n + 1 : ℕ) : NNReal) ω - d * (n + 1 : ℕ) < 0} := by
  obtain ⟨r, hr, hsurvival⟩ :=
    ArgmaxNegativeWalkSurvival.exists_uniform_negative_walk_survival d hd
  refine ⟨r, hr, ?_⟩
  intro Ω _ P _ B hB
  rw [← sampled_weak_strict_survival_real_eq hB d]
  exact hsurvival Ω P B hB

end ArgmaxStrictSurvival
