import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Intervals

/-! Tensorization of nonnegative real density factors on finite products.
This is a generic measure identity, not an argmax probability estimate. -/

open scoped BigOperators ENNReal
open MeasureTheory

namespace FiniteProductDensity

theorem pi_eq_withDensity_ofReal_prod
    {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)]
    (μ ν : (i : ι) → Measure (X i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (f : (i : ι) → X i → ℝ)
    (hf : ∀ i, Integrable (f i) (μ i))
    (hnonneg : ∀ i x, 0 ≤ f i x)
    (hν : ∀ i, ν i = (μ i).withDensity (fun x => ENNReal.ofReal (f i x))) :
    Measure.pi ν = (Measure.pi μ).withDensity
      (fun x => ENNReal.ofReal (∏ i, f i (x i))) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hprod : Integrable (fun x : (i : ι) → X i => ∏ i, f i (x i))
      ((Measure.pi μ).restrict (Set.univ.pi s)) := by
    rw [Measure.restrict_pi_pi]
    exact Integrable.fintype_prod_dep (fun i => (hf i).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hprod
    (Filter.Eventually.of_forall (fun x => Finset.prod_nonneg (fun i _ => hnonneg i (x i))))]
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hnonneg i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [hν i, withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (hf i).restrict
    (Filter.Eventually.of_forall (hnonneg i))

end FiniteProductDensity

/- Gaussian change of measure for the discrete argmax roadmap.
This file does not assert the random-walk survival or generating identity. -/
open MeasureTheory ProbabilityTheory

namespace ArgmaxGaussianTilt

lemma pdf_real_unit_shift (μ t x : ℝ) :
    gaussianPDFReal (μ + t) 1 x =
      Real.exp (t * x - t * μ - t ^ 2 / 2) * gaussianPDFReal μ 1 x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

lemma pdf_unit_shift (μ t x : ℝ) :
    gaussianPDF (μ + t) 1 x = gaussianPDF μ 1 x *
      ENNReal.ofReal (Real.exp (t * x - t * μ - t ^ 2 / 2)) := by
  simp only [gaussianPDF, pdf_real_unit_shift]
  rw [mul_comm, ENNReal.ofReal_mul (gaussianPDFReal_nonneg μ 1 x)]

theorem gaussian_unit_shift (μ t : ℝ) :
    gaussianReal (μ + t) 1 =
      (gaussianReal μ 1).withDensity
        (fun x => ENNReal.ofReal (Real.exp (t * x - t * μ - t ^ 2 / 2))) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul volume (measurable_gaussianPDF μ 1) (by fun_prop)]
  congr 1
  funext x
  exact pdf_unit_shift μ t x

theorem integral_gaussian_unit_shift (μ t : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂gaussianReal (μ + t) 1) =
      ∫ x, Real.exp (t * x - t * μ - t ^ 2 / 2) * f x ∂gaussianReal μ 1 := by
  rw [gaussian_unit_shift]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

end ArgmaxGaussianTilt

open scoped BigOperators

namespace ArgmaxGaussianTilt

lemma integrable_unit_weight (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t * x - t ^ 2 / 2)) (gaussianReal 0 1) := by
  simp_rw [sub_eq_add_neg, Real.exp_add]
  exact (integrable_exp_mul_gaussianReal t).mul_const _

lemma prod_unit_weight {ι : Type*} [Fintype ι] (t : ℝ) (x : ι → ℝ) :
    (∏ i, Real.exp (t * x i - t ^ 2 / 2)) =
      Real.exp (t * (∑ i, x i) - (Fintype.card ι : ℝ) * t ^ 2 / 2) := by
  rw [← Real.exp_sum]
  congr 1
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

theorem pi_gaussian_unit_shift {ι : Type*} [Fintype ι] (t : ℝ) :
    Measure.pi (fun _ : ι => gaussianReal t 1) =
      (Measure.pi (fun _ : ι => gaussianReal 0 1)).withDensity
        (fun x : ι → ℝ => ENNReal.ofReal
          (Real.exp (t * (∑ i, x i) - (Fintype.card ι : ℝ) * t ^ 2 / 2))) := by
  have h := FiniteProductDensity.pi_eq_withDensity_ofReal_prod
    (fun _ : ι => gaussianReal 0 1) (fun _ : ι => gaussianReal t 1)
    (fun _ x => Real.exp (t * x - t ^ 2 / 2))
    (fun _ => integrable_unit_weight t)
    (fun _ _ => (Real.exp_pos _).le)
    (fun _ => by simpa using gaussian_unit_shift 0 t)
  rw [h]
  congr 1
  funext x
  rw [prod_unit_weight]

theorem integral_pi_gaussian_unit_shift {ι : Type*} [Fintype ι]
    (t : ℝ) (f : (ι → ℝ) → ℝ) :
    (∫ x, f x ∂Measure.pi (fun _ : ι => gaussianReal t 1)) =
      ∫ x, Real.exp (t * (∑ i, x i) - (Fintype.card ι : ℝ) * t ^ 2 / 2) * f x
        ∂Measure.pi (fun _ : ι => gaussianReal 0 1) := by
  rw [pi_gaussian_unit_shift]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

theorem event_pi_gaussian_negative_shift {ι : Type*} [Fintype ι]
    (d : ℝ) (A : Set (ι → ℝ)) (hA : MeasurableSet A) :
    (Measure.pi (fun _ : ι => gaussianReal (-d) 1)).real A =
      Real.exp (-(Fintype.card ι : ℝ) * d ^ 2 / 2) *
        ∫ x in A, Real.exp (-d * (∑ i, x i))
          ∂Measure.pi (fun _ : ι => gaussianReal 0 1) := by
  calc
    _ = ∫ _ in A, (1 : ℝ) ∂Measure.pi (fun _ : ι => gaussianReal (-d) 1) := by simp
    _ = ∫ x in A, Real.exp ((-d) * (∑ i, x i) - (Fintype.card ι : ℝ) * (-d) ^ 2 / 2)
        ∂Measure.pi (fun _ : ι => gaussianReal 0 1) := by
      rw [pi_gaussian_unit_shift]
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _ hA]
      simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_one]
    _ = _ := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun hA
      intro x _
      dsimp only
      rw [← Real.exp_add]
      congr 1
      ring

lemma integrable_exp_sum {ι : Type*} [Fintype ι] (t : ℝ) :
    Integrable (fun x : ι → ℝ => Real.exp (t * ∑ i, x i))
      (Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
  have h := Integrable.fintype_prod
    (μ := fun _ : ι => gaussianReal 0 1)
    (fun _ : ι => integrable_exp_mul_gaussianReal t)
  simpa only [← Real.exp_sum, ← Finset.mul_sum] using h

lemma measurableSet_positive_prefixes (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | ∀ k : Fin n,
      0 < ∑ i ∈ Finset.univ.filter (fun j => j ≤ k), x i} := by
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  exact (isOpen_lt continuous_const (by fun_prop)).measurableSet

/-- Finite negative-drift Gaussian path survival as a weighted centered-path integral.
No Wiener--Hopf or survival generating identity is assumed here. -/
theorem positive_prefixes_negative_shift (n : ℕ) (d : ℝ) :
    (Measure.pi (fun _ : Fin n => gaussianReal (-d) 1)).real
      {x : Fin n → ℝ | ∀ k : Fin n,
        0 < ∑ i ∈ Finset.univ.filter (fun j => j ≤ k), x i} =
      Real.exp (-(n : ℝ) * d ^ 2 / 2) *
        ∫ x in {x : Fin n → ℝ | ∀ k : Fin n,
          0 < ∑ i ∈ Finset.univ.filter (fun j => j ≤ k), x i},
          Real.exp (-d * ∑ i, x i)
          ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
  simpa only [Fintype.card_fin] using
    event_pi_gaussian_negative_shift d _ (measurableSet_positive_prefixes n)

end ArgmaxGaussianTilt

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

namespace ArgmaxBrownianTilt

lemma prefix_sum_drifted_increments (f : ℕ → ℝ) (n : ℕ) (k : Fin n) (d : ℝ) :
    (∑ i ∈ Finset.univ.filter (fun j : Fin n => j ≤ k),
      (f (i.val + 1) - f i.val - d)) =
      f (k.val + 1) - d * (k.val + 1 : ℕ) - f 0 := by
  have hfilter : Finset.univ.filter (fun j : Fin n => j ≤ k) = Finset.Iic k := by
    ext i
    simp
  rw [hfilter]
  calc
    _ = ∑ i ∈ Finset.Iic k,
        ((f (i.val + 1) - d * (i.val + 1 : ℕ)) - (f i.val - d * (i.val : ℝ))) := by
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring
    _ = _ := by
      have h := Fin.sum_Iic_sub k (fun j : Fin (n + 1) => f j.val - d * (j.val : ℝ))
      simpa only [Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Nat.cast_zero,
        mul_zero, sub_zero] using h

/-- The finite survival tilt identity on any probability-space version of a
pre-Brownian process. This does not assert an infinite-horizon tail estimate. -/
theorem positive_drifted_increments_survival
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : NNReal → Ω → ℝ} (hB : IsPreBrownianReal B P) (n : ℕ) (d : ℝ) :
    P.real {ω | ∀ k : Fin n,
      0 < ∑ i ∈ Finset.univ.filter (fun j => j ≤ k),
        (B ((i.val + 1 : ℕ) : NNReal) ω - B (i.val : NNReal) ω - d)} =
      Real.exp (-(n : ℝ) * d ^ 2 / 2) *
        ∫ x in {x : Fin n → ℝ | ∀ k : Fin n,
          0 < ∑ i ∈ Finset.univ.filter (fun j => j ≤ k), x i},
          Real.exp (-d * ∑ i, x i)
          ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
  calc
    _ = (Measure.pi (fun _ : Fin n => gaussianReal (-d) 1)).real
        {x : Fin n → ℝ | ∀ k : Fin n,
          0 < ∑ i ∈ Finset.univ.filter (fun j => j ≤ k), x i} :=
      (ArgmaxBrownianIncrements.drifted_unit_increments_hasLaw_pi hB d n).measureReal_eq
        (ArgmaxGaussianTilt.measurableSet_positive_prefixes n)
    _ = _ := ArgmaxGaussianTilt.positive_prefixes_negative_shift n d

/-- The actual drifted Brownian values at times 1,...,n, uniformly over all
pre-Brownian process versions. Only the standard a.e. value at time zero is used. -/
theorem positive_brownian_values_survival
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : NNReal → Ω → ℝ} (hB : IsPreBrownianReal B P) (n : ℕ) (d : ℝ) :
    P.real {ω | ∀ k : Fin n,
      0 < B ((k.val + 1 : ℕ) : NNReal) ω - d * (k.val + 1 : ℕ)} =
      Real.exp (-(n : ℝ) * d ^ 2 / 2) *
        ∫ x in {x : Fin n → ℝ | ∀ k : Fin n,
          0 < ∑ i ∈ Finset.univ.filter (fun j => j ≤ k), x i},
          Real.exp (-d * ∑ i, x i)
          ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
  have hevent :
      {ω | ∀ k : Fin n,
        0 < B ((k.val + 1 : ℕ) : NNReal) ω - d * (k.val + 1 : ℕ)} =ᵐ[P]
      {ω | ∀ k : Fin n,
        0 < ∑ i ∈ Finset.univ.filter (fun j => j ≤ k),
          (B ((i.val + 1 : ℕ) : NNReal) ω - B (i.val : NNReal) ω - d)} := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hzero
    change (∀ k : Fin n,
      0 < B ((k.val + 1 : ℕ) : NNReal) ω - d * (k.val + 1 : ℕ)) =
      (∀ k : Fin n,
        0 < ∑ i ∈ Finset.univ.filter (fun j => j ≤ k),
          (B ((i.val + 1 : ℕ) : NNReal) ω - B (i.val : NNReal) ω - d))
    apply propext
    simp_rw [prefix_sum_drifted_increments (fun j => B (j : NNReal) ω)]
    simp only [Nat.cast_zero, hzero, sub_zero]
  have heq := congrArg ENNReal.toReal (measure_congr hevent)
  exact heq.trans (positive_drifted_increments_survival hB n d)

end ArgmaxBrownianTilt
