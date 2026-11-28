import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Data.Real.Basic
import Lean.Elab.Tactic.Omega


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


/-! Finite unit-increment laws of an actual pre-Brownian process.
No pathwise continuity or choice of a particular probability-space version
is required: `HasLaw` includes a.e. measurability and exact pushforward law. -/

open MeasureTheory ProbabilityTheory

namespace ArgmaxBrownianIncrements

theorem unit_increment_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : NNReal → Ω → ℝ} (hB : IsPreBrownianReal B P) (k : ℕ) :
    HasLaw (fun ω => B ((k + 1 : ℕ) : NNReal) ω - B (k : NNReal) ω)
      (gaussianReal 0 1) P := by
  have hvar : nndist (((k + 1 : ℕ) : NNReal).1) ((k : NNReal).1) = 1 := by
    apply NNReal.eq
    simp only [NNReal.coe_one, coe_nndist, Real.dist_eq]
    change |((k + 1 : ℕ) : ℝ) - (k : ℝ)| = 1
    simp
  have h := hB.hasLaw_sub ((k + 1 : ℕ) : NNReal) (k : NNReal)
  rw [hvar] at h
  exact h

theorem unit_increments_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : NNReal → Ω → ℝ} (hB : IsPreBrownianReal B P) (n : ℕ) :
    iIndepFun (fun (i : Fin n) ω =>
      B ((i.val + 1 : ℕ) : NNReal) ω - B (i.val : NNReal) ω) P := by
  have ht : Monotone (fun i : Fin (n + 1) => (i.val : NNReal)) := by
    intro i j hij
    exact Nat.cast_le.mpr (Fin.val_fin_le.mpr hij)
  simpa only [Fin.val_succ, Fin.val_castSucc] using
    hB.hasIndepIncrements n (fun i : Fin (n + 1) => (i.val : NNReal)) ht

theorem unit_increments_hasLaw_pi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : NNReal → Ω → ℝ} (hB : IsPreBrownianReal B P) (n : ℕ) :
    HasLaw (fun ω (i : Fin n) =>
      B ((i.val + 1 : ℕ) : NNReal) ω - B (i.val : NNReal) ω)
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) P := by
  exact (unit_increments_iIndepFun hB n).hasLaw_pi
    (fun i => unit_increment_hasLaw hB i.val)

theorem drifted_unit_increment_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : NNReal → Ω → ℝ} (hB : IsPreBrownianReal B P) (d : ℝ) (k : ℕ) :
    HasLaw (fun ω => B ((k + 1 : ℕ) : NNReal) ω - B (k : NNReal) ω - d)
      (gaussianReal (-d) 1) P := by
  simpa only [zero_sub] using gaussianReal_sub_const (unit_increment_hasLaw hB k) d

theorem drifted_unit_increments_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : NNReal → Ω → ℝ} (hB : IsPreBrownianReal B P) (d : ℝ) (n : ℕ) :
    iIndepFun (fun (i : Fin n) ω =>
      B ((i.val + 1 : ℕ) : NNReal) ω - B (i.val : NNReal) ω - d) P := by
  exact (unit_increments_iIndepFun hB n).comp (fun _ x => x - d) (by fun_prop)

theorem drifted_unit_increments_hasLaw_pi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : NNReal → Ω → ℝ} (hB : IsPreBrownianReal B P) (d : ℝ) (n : ℕ) :
    HasLaw (fun ω (i : Fin n) =>
      B ((i.val + 1 : ℕ) : NNReal) ω - B (i.val : NNReal) ω - d)
      (Measure.pi (fun _ : Fin n => gaussianReal (-d) 1)) P := by
  exact (drifted_unit_increments_iIndepFun hB d n).hasLaw_pi
    (fun i => drifted_unit_increment_hasLaw hB d i.val)

end ArgmaxBrownianIncrements

namespace ArgmaxPastRecord

lemma prefix_sum_reversed_increments (f : ℕ → ℝ) (n : ℕ) (k : Fin n) (d : ℝ) :
    (∑ i ∈ Finset.univ.filter (fun j : Fin n => j ≤ k),
      (f (i.rev.val + 1) - f i.rev.val - d)) =
      (f n - d * (n : ℝ)) -
        (f (n - (k.val + 1)) - d * ((n - (k.val + 1) : ℕ) : ℝ)) := by
  let g : Fin (n + 1) → ℝ := fun j => -f (n - j.val) + d * ((n - j.val : ℕ) : ℝ)
  have hfilter : Finset.univ.filter (fun j : Fin n => j ≤ k) = Finset.Iic k := by
    ext i
    simp
  rw [hfilter]
  calc
    _ = ∑ i ∈ Finset.Iic k, (g i.succ - g i.castSucc) := by
      apply Finset.sum_congr rfl
      intro i _
      have hidx : n - (i.val + 1) + 1 = n - i.val := by omega
      simp only [g, Fin.val_succ, Fin.val_castSucc, Fin.val_rev]
      rw [← hidx]
      push_cast
      ring
    _ = g k.succ - g 0 := Fin.sum_Iic_sub k g
    _ = _ := by simp only [g, Fin.val_succ, Fin.val_zero, Nat.sub_zero]; ring

lemma positive_reversed_prefixes_iff_past_record (f : ℕ → ℝ) (n : ℕ) (d : ℝ) :
    (∀ k : Fin n, 0 < ∑ i ∈ Finset.univ.filter (fun j : Fin n => j ≤ k),
      (f (i.rev.val + 1) - f i.rev.val - d)) ↔
      (∀ k : Fin n, f k.val - d * (k.val : ℝ) < f n - d * (n : ℝ)) := by
  constructor
  · intro h k
    have hk := h k.rev
    rw [prefix_sum_reversed_increments] at hk
    have hidx : n - (k.rev.val + 1) = k.val := by
      simpa only [Fin.val_rev] using congrArg Fin.val (Fin.rev_rev k)
    rw [hidx] at hk
    linarith
  · intro h k
    rw [prefix_sum_reversed_increments]
    have hk := h k.rev
    simpa only [Fin.val_rev, sub_pos] using hk

theorem reversed_drifted_unit_increments_hasLaw_pi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : NNReal → Ω → ℝ} (hB : IsPreBrownianReal B P) (d : ℝ) (n : ℕ) :
    HasLaw (fun ω (i : Fin n) =>
      B ((i.rev.val + 1 : ℕ) : NNReal) ω - B (i.rev.val : NNReal) ω - d)
      (Measure.pi (fun _ : Fin n => gaussianReal (-d) 1)) P := by
  exact ((ArgmaxBrownianIncrements.drifted_unit_increments_iIndepFun hB d n).precomp
    (g := Fin.rev) Fin.rev_injective).hasLaw_pi
    (fun i => ArgmaxBrownianIncrements.drifted_unit_increment_hasLaw hB d i.rev.val)

lemma measurableSet_positive_prefixes (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | ∀ k : Fin n,
      0 < ∑ i ∈ Finset.univ.filter (fun j => j ≤ k), x i} := by
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  exact (isOpen_lt continuous_const (by fun_prop)).measurableSet

/-- Exact probability of a strict finite past record, for every pre-Brownian
realization, equals the canonical finite Gaussian positive-survival probability. -/
theorem past_record_probability
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : NNReal → Ω → ℝ} (hB : IsPreBrownianReal B P) (d : ℝ) (n : ℕ) :
    P.real {ω | ∀ k : Fin n,
      B (k.val : NNReal) ω - d * (k.val : ℝ) < B (n : NNReal) ω - d * (n : ℝ)} =
      (Measure.pi (fun _ : Fin n => gaussianReal (-d) 1)).real
        {x : Fin n → ℝ | ∀ k : Fin n,
          0 < ∑ i ∈ Finset.univ.filter (fun j => j ≤ k), x i} := by
  have hevent :
      {ω | ∀ k : Fin n,
        B (k.val : NNReal) ω - d * (k.val : ℝ) < B (n : NNReal) ω - d * (n : ℝ)} =
      {ω | ∀ k : Fin n,
        0 < ∑ i ∈ Finset.univ.filter (fun j : Fin n => j ≤ k),
          (B ((i.rev.val + 1 : ℕ) : NNReal) ω - B (i.rev.val : NNReal) ω - d)} := by
    ext ω
    exact (positive_reversed_prefixes_iff_past_record (fun j => B (j : NNReal) ω) n d).symm
  rw [hevent]
  exact (reversed_drifted_unit_increments_hasLaw_pi hB d n).measureReal_eq
    (measurableSet_positive_prefixes n)

end ArgmaxPastRecord


/-! Actual Brownian event factorization for sampled argmax lower bounds.
The finite past, shifted infinite future and opposite arm are factored using
the existing Brownian weak Markov and original half-path independence APIs. -/

open MeasureTheory ProbabilityTheory

namespace ArgmaxRecordFactorization

lemma measurableSet_past_record_path (n : ℕ) (d : ℝ) :
    MeasurableSet {f : NNReal → ℝ | ∀ k : Fin n,
      f (k.val : NNReal) - d * (k.val : ℝ) < f (n : NNReal) - d * (n : ℝ)} := by
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  exact measurableSet_lt (by fun_prop) (by fun_prop)

lemma measurableSet_strict_future_path (n : ℕ) (d : ℝ) :
    MeasurableSet {f : NNReal → ℝ | ∀ m : ℕ,
      f ((n : NNReal) + ((m + 1 : ℕ) : NNReal)) - f (n : NNReal) -
        d * (m + 1 : ℕ) < 0} := by
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro m
  exact measurableSet_lt (by fun_prop) measurable_const

lemma measurableSet_weak_survival_path (d : ℝ) :
    MeasurableSet {f : NNReal → ℝ | ∀ m : ℕ,
      f ((m + 1 : ℕ) : NNReal) - d * (m + 1 : ℕ) ≤ 0} := by
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro m
  exact measurableSet_le (by fun_prop) measurable_const

/-- A finite past record is independent of all strict future nonincrease
inequalities, for the actual pre-Brownian process on its given space. -/
theorem past_record_strict_future_factorization
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : NNReal → Ω → ℝ} (hB : IsPreBrownianReal B P) (n : ℕ) (d : ℝ) :
    P.real
      ({ω | ∀ k : Fin n,
        B (k.val : NNReal) ω - d * (k.val : ℝ) < B (n : NNReal) ω - d * (n : ℝ)} ∩
      {ω | ∀ m : ℕ,
        B ((n : NNReal) + ((m + 1 : ℕ) : NNReal)) ω - B (n : NNReal) ω -
          d * (m + 1 : ℕ) < 0}) =
      P.real {ω | ∀ k : Fin n,
        B (k.val : NNReal) ω - d * (k.val : ℝ) < B (n : NNReal) ω - d * (n : ℝ)} *
      P.real {ω | ∀ m : ℕ,
        B ((n : NNReal) + ((m + 1 : ℕ) : NNReal)) ω - B (n : NNReal) ω -
          d * (m + 1 : ℕ) < 0} := by
  let F : Set (NNReal → ℝ) := {f | ∀ m : ℕ,
    f ((m + 1 : ℕ) : NNReal) - d * (m + 1 : ℕ) < 0}
  let E : Set (Set.Iic (n : NNReal) → ℝ) := {g | ∀ k : Fin n,
    g ⟨(k.val : NNReal), by
      change (k.val : NNReal) ≤ (n : NNReal)
      exact Nat.cast_le.mpr k.isLt.le⟩ - d * (k.val : ℝ) <
      g ⟨(n : NNReal), by simp⟩ - d * (n : ℝ)}
  have hF : MeasurableSet F := by
    simp only [F, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro m
    exact measurableSet_lt (by fun_prop) measurable_const
  have hE : MeasurableSet E := by
    simp only [E, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro k
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  have h := (hB.indepFun_shift (n : NNReal)).measure_inter_preimage_eq_mul F E hF hE
  have hr := congrArg ENNReal.toReal h
  simpa only [F, E, Set.preimage_ofPred_eq, measureReal_def, ENNReal.toReal_mul, Set.inter_comm, mul_comm] using hr

/-- Two binary independence statements give the full record/future/opposite-arm
factorization. No inference of joint independence from pairwise independence is used. -/
theorem two_arm_record_event_factorization
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : NNReal → Ω → ℝ} (hU : IsPreBrownianReal U P)
    (hUV : IndepFun (fun ω t => U t ω) (fun ω t => V t ω) P)
    (n : ℕ) (d : ℝ) :
    P.real
      (({ω | ∀ k : Fin n,
        U (k.val : NNReal) ω - d * (k.val : ℝ) < U (n : NNReal) ω - d * (n : ℝ)} ∩
      {ω | ∀ m : ℕ,
        U ((n : NNReal) + ((m + 1 : ℕ) : NNReal)) ω - U (n : NNReal) ω -
          d * (m + 1 : ℕ) < 0}) ∩
      {ω | ∀ m : ℕ, V ((m + 1 : ℕ) : NNReal) ω - d * (m + 1 : ℕ) ≤ 0}) =
      P.real {ω | ∀ k : Fin n,
        U (k.val : NNReal) ω - d * (k.val : ℝ) < U (n : NNReal) ω - d * (n : ℝ)} *
      P.real {ω | ∀ m : ℕ,
        U ((n : NNReal) + ((m + 1 : ℕ) : NNReal)) ω - U (n : NNReal) ω -
          d * (m + 1 : ℕ) < 0} *
      P.real {ω | ∀ m : ℕ, V ((m + 1 : ℕ) : NNReal) ω - d * (m + 1 : ℕ) ≤ 0} := by
  let E : Set (NNReal → ℝ) := {f | ∀ k : Fin n,
    f (k.val : NNReal) - d * (k.val : ℝ) < f (n : NNReal) - d * (n : ℝ)}
  let F : Set (NNReal → ℝ) := {f | ∀ m : ℕ,
    f ((n : NNReal) + ((m + 1 : ℕ) : NNReal)) - f (n : NNReal) - d * (m + 1 : ℕ) < 0}
  let L : Set (NNReal → ℝ) := {f | ∀ m : ℕ,
    f ((m + 1 : ℕ) : NNReal) - d * (m + 1 : ℕ) ≤ 0}
  have h := hUV.measure_inter_preimage_eq_mul (E ∩ F) L
    ((measurableSet_past_record_path n d).inter (measurableSet_strict_future_path n d))
    (measurableSet_weak_survival_path d)
  have hr := congrArg ENNReal.toReal h
  have hreal :
      P.real
        (({ω | ∀ k : Fin n,
          U (k.val : NNReal) ω - d * (k.val : ℝ) < U (n : NNReal) ω - d * (n : ℝ)} ∩
        {ω | ∀ m : ℕ,
          U ((n : NNReal) + ((m + 1 : ℕ) : NNReal)) ω - U (n : NNReal) ω -
            d * (m + 1 : ℕ) < 0}) ∩
        {ω | ∀ m : ℕ, V ((m + 1 : ℕ) : NNReal) ω - d * (m + 1 : ℕ) ≤ 0}) =
        P.real
          ({ω | ∀ k : Fin n,
            U (k.val : NNReal) ω - d * (k.val : ℝ) < U (n : NNReal) ω - d * (n : ℝ)} ∩
          {ω | ∀ m : ℕ,
            U ((n : NNReal) + ((m + 1 : ℕ) : NNReal)) ω - U (n : NNReal) ω -
              d * (m + 1 : ℕ) < 0}) *
        P.real {ω | ∀ m : ℕ, V ((m + 1 : ℕ) : NNReal) ω - d * (m + 1 : ℕ) ≤ 0} := by
    simpa only [E, F, L, Set.preimage_ofPred_eq, measureReal_def, ENNReal.toReal_mul, Set.preimage_inter] using hr
  rw [hreal, past_record_strict_future_factorization hU n d]

end ArgmaxRecordFactorization


/-!
A deterministic record argument for an integer-indexed real function.
The positive record at natural time n dominates the finite past, its entire
future, and the nonpositive opposite half-line. No probabilistic assumptions
or replacement target predicates are introduced.
-/

namespace ArgmaxRecordDeterministic

/-- A strict record at positive natural time n is the unique global record
under the stated future and opposite-half-line bounds. -/
theorem strict_global_record (H : ℤ → ℝ) (n : ℕ) (hn : 0 < n)
    (hzero : H 0 = 0)
    (hpast : ∀ k : ℕ, k < n → H (k : ℤ) < H (n : ℤ))
    (hfuture : ∀ m : ℕ, H ((n : ℤ) + (m : ℤ) + 1) < H (n : ℤ))
    (hopposite : ∀ m : ℕ, H (-((m : ℤ) + 1)) ≤ 0) :
    ∀ z : ℤ, z ≠ (n : ℤ) → H z < H (n : ℤ) := by
  have hpositive : 0 < H (n : ℤ) := by
    simpa only [Nat.cast_zero, hzero] using hpast 0 hn
  intro z hzn
  cases z with
  | ofNat k =>
      simp only [Int.ofNat_eq_natCast] at hzn ⊢
      by_cases hkn : k < n
      · exact hpast k hkn
      · have hnk : n < k := by omega
        obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = n + m + 1 :=
          ⟨k - n - 1, by omega⟩
        simpa only [Nat.cast_add, Nat.cast_one] using hfuture m
  | negSucc m =>
      have hnonpositive : H (Int.negSucc m) ≤ 0 := by
        simpa only [Int.negSucc_eq] using hopposite m
      exact lt_of_le_of_lt hnonpositive hpositive

/-- Any maximizer must equal the positive record time. -/
theorem maximizer_eq_record (H : ℤ → ℝ) (n : ℕ) (hn : 0 < n)
    (hzero : H 0 = 0)
    (hpast : ∀ k : ℕ, k < n → H (k : ℤ) < H (n : ℤ))
    (hfuture : ∀ m : ℕ, H ((n : ℤ) + (m : ℤ) + 1) < H (n : ℤ))
    (hopposite : ∀ m : ℕ, H (-((m : ℤ) + 1)) ≤ 0)
    (D : ℤ) (hmax : ∀ z : ℤ, H z ≤ H D) : D = (n : ℤ) := by
  by_contra hDn
  have hstrict := strict_global_record H n hn hzero hpast hfuture hopposite D hDn
  exact (not_lt_of_ge (hmax (n : ℤ))) hstrict


end ArgmaxRecordDeterministic

namespace ArgmaxAtomLower

/-- A uniform positive atom comparison for every signed Brownian realization
and every a.e. maximizer of its drifted samples. No survival upper estimate
or full argmax conjecture is asserted. -/
theorem exists_uniform_positive_atom_lower (d : ℝ) (hd : 0 < d) :
    ∃ r : ℝ, 0 < r ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B : ℝ → Ω → ℝ),
        IsPreBrownianReal (fun t : NNReal => B (t : ℝ)) P →
        IsPreBrownianReal (fun t : NNReal => B (-(t : ℝ))) P →
        IndepFun (fun ω (t : NNReal) => B (t : ℝ) ω)
          (fun ω (t : NNReal) => B (-(t : ℝ)) ω) P →
        ∀ D : Ω → ℤ,
          (∀ᵐ ω ∂P, ∀ z : ℤ,
            B (z : ℝ) ω - d * |(z : ℝ)| ≤
              B (D ω : ℝ) ω - d * |(D ω : ℝ)|) →
          ∀ n : ℕ, 0 < n →
            r ^ 2 * (Measure.pi (fun _ : Fin n => gaussianReal (-d) 1)).real
              {x : Fin n → ℝ | ∀ k : Fin n,
                0 < ∑ i ∈ Finset.univ.filter (fun j => j ≤ k), x i} ≤
              P.real {ω | D ω = (n : ℤ)} := by
  obtain ⟨r, hr, hstay⟩ :=
    ArgmaxStrictSurvival.exists_uniform_strict_negative_walk_survival d hd
  refine ⟨r, hr, ?_⟩
  intro Ω _ P _ B hplus hminus hInd D hmax n hn
  let U : NNReal → Ω → ℝ := fun t ω => B (t : ℝ) ω
  let V : NNReal → Ω → ℝ := fun t ω => B (-(t : ℝ)) ω
  let E : Set Ω := {ω | ∀ k : Fin n,
    U (k.val : NNReal) ω - d * (k.val : ℝ) < U (n : NNReal) ω - d * (n : ℝ)}
  let F : Set Ω := {ω | ∀ m : ℕ,
    U ((n : NNReal) + ((m + 1 : ℕ) : NNReal)) ω - U (n : NNReal) ω -
      d * (m + 1 : ℕ) < 0}
  let L : Set Ω := {ω | ∀ m : ℕ,
    V ((m + 1 : ℕ) : NNReal) ω - d * (m + 1 : ℕ) ≤ 0}
  have hF : r ≤ P.real F := hstay Ω P
    (fun t ω => U ((n : NNReal) + t) ω - U (n : NNReal) ω) (hplus.shift n)
  have hL : r ≤ P.real L := by
    have h := hstay Ω P V hminus
    refine h.trans (measureReal_mono ?_)
    intro ω hω
    change (∀ m : ℕ, V ((m + 1 : ℕ) : NNReal) ω - d * (m + 1 : ℕ) < 0) at hω
    exact fun m => (hω m).le
  have hpast := ArgmaxPastRecord.past_record_probability hplus d n
  change P.real E =
    (Measure.pi (fun _ : Fin n => gaussianReal (-d) 1)).real
      {x : Fin n → ℝ | ∀ k : Fin n,
        0 < ∑ i ∈ Finset.univ.filter (fun j => j ≤ k), x i} at hpast
  have hfactor := ArgmaxRecordFactorization.two_arm_record_event_factorization hplus hInd n d
  change P.real ((E ∩ F) ∩ L) = P.real E * P.real F * P.real L at hfactor
  have hAE : ∀ᵐ ω ∂P, ω ∈ ((E ∩ F) ∩ L) → D ω = (n : ℤ) := by
    filter_upwards [hmax, hplus.eval_zero_ae_eq_zero] with ω hmaxω hzeroω
    intro hω
    rcases hω with ⟨⟨hp, hf⟩, hl⟩
    change (∀ k : Fin n,
      U (k.val : NNReal) ω - d * (k.val : ℝ) < U (n : NNReal) ω - d * (n : ℝ)) at hp
    change (∀ m : ℕ,
      U ((n : NNReal) + ((m + 1 : ℕ) : NNReal)) ω - U (n : NNReal) ω -
        d * (m + 1 : ℕ) < 0) at hf
    change (∀ m : ℕ, V ((m + 1 : ℕ) : NNReal) ω - d * (m + 1 : ℕ) ≤ 0) at hl
    let H : ℤ → ℝ := fun z => B (z : ℝ) ω - d * |(z : ℝ)|
    have hnat (k : ℕ) : H (k : ℤ) = U (k : NNReal) ω - d * (k : ℝ) := by
      simp [H, U, NNReal.coe_natCast]
    have hnegative (k : ℕ) : H (-((k : ℤ) + 1)) =
        V ((k + 1 : ℕ) : NNReal) ω - d * (k + 1 : ℕ) := by
      dsimp only [H, V]
      simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
        NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one, Nat.cast_add, Nat.cast_one]
      rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    have hzero : H 0 = 0 := by simpa [H] using hzeroω
    have hpastω : ∀ k : ℕ, k < n → H (k : ℤ) < H (n : ℤ) := by
      intro k hk
      rw [hnat k, hnat n]
      exact hp ⟨k, hk⟩
    have hfutureω : ∀ m : ℕ, H ((n : ℤ) + (m : ℤ) + 1) < H (n : ℤ) := by
      intro m
      have h := hf m
      have hidx : ((n : NNReal) + ((m + 1 : ℕ) : NNReal)) =
          ((n + m + 1 : ℕ) : NNReal) := by push_cast; ring
      rw [hidx] at h
      have hz : (n : ℤ) + (m : ℤ) + 1 = ((n + m + 1 : ℕ) : ℤ) := by omega
      rw [hz, hnat (n + m + 1), hnat n]
      push_cast at h ⊢
      nlinarith
    have hoppositeω : ∀ m : ℕ, H (-((m : ℤ) + 1)) ≤ 0 := by
      intro m
      rw [hnegative m]
      exact hl m
    exact ArgmaxRecordDeterministic.maximizer_eq_record H n hn hzero hpastω
      hfutureω hoppositeω (D ω) hmaxω
  have hsubset : P.real ((E ∩ F) ∩ L) ≤ P.real {ω | D ω = (n : ℤ)} := by
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hAE)
  have hprod : r ^ 2 * P.real E ≤ P.real E * P.real F * P.real L := by
    have hFL : r * r ≤ P.real F * P.real L :=
      mul_le_mul hF hL hr.le (measureReal_nonneg (μ := P) (s := F))
    calc
      _ = P.real E * (r * r) := by ring
      _ ≤ P.real E * (P.real F * P.real L) :=
        mul_le_mul_of_nonneg_left hFL (measureReal_nonneg (μ := P) (s := E))
      _ = _ := by ring
  calc
    _ = r ^ 2 * P.real E := by rw [hpast]
    _ ≤ P.real E * P.real F * P.real L := hprod
    _ = P.real ((E ∩ F) ∩ L) := hfactor.symm
    _ ≤ _ := hsubset

end ArgmaxAtomLower
