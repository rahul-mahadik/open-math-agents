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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.List.Rotate
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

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


/- A finite deterministic cyclic-minimum lemma. No distinctness assumption is made
on the increments or their partial sums. No probability bound is asserted here. -/
namespace ArgmaxPositiveRotation

lemma exists_last_min_on_range (f : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ r < n, (∀ j < n, f r ≤ f j) ∧
      (∀ j, r < j → j < n → f r < f j) := by
  classical
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.range n) f
    ⟨0, Finset.mem_range.mpr hn⟩
  let I := (Finset.range n).filter (fun j => f j = f i)
  have hI : I.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  let r := I.max' hI
  have hrmem : r ∈ I := Finset.max'_mem I hI
  have hrlt : r < n := Finset.mem_range.mp (Finset.mem_filter.mp hrmem).1
  have hreq : f r = f i := (Finset.mem_filter.mp hrmem).2
  refine ⟨r, hrlt, ?_, ?_⟩
  · intro j hj
    rw [hreq]
    exact hmin j (Finset.mem_range.mpr hj)
  · intro j hrj hj
    have hle : f r ≤ f j := by
      rw [hreq]
      exact hmin j (Finset.mem_range.mpr hj)
    apply lt_of_le_of_ne hle
    intro heq
    have hjI : j ∈ I := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hj, heq.symm.trans hreq⟩
    have hjr : j ≤ r := Finset.le_max' I j hjI
    omega

lemma sum_take_rotate_no_wrap (l : List ℝ) (r k : ℕ)
    (hr : r ≤ l.length) (hk : r + k ≤ l.length) :
    ((l.rotate r).take k).sum + (l.take r).sum = (l.take (r + k)).sum := by
  rw [List.rotate_eq_drop_append_take hr,
    List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
  have hs := congrArg List.sum (List.take_add (l := l) (i := r) (j := k))
  simpa only [List.sum_append, add_comm] using hs.symm

lemma sum_take_rotate_wrap (l : List ℝ) (r k : ℕ)
    (hr : r ≤ l.length) (hwrap : l.length - r ≤ k) (hk : k ≤ l.length) :
    ((l.rotate r).take k).sum + (l.take r).sum =
      l.sum + (l.take (k - (l.length - r))).sum := by
  have hj : k - (l.length - r) ≤ r := by omega
  have htake : ((l.drop r ++ l.take r).take k) =
      l.drop r ++ l.take (k - (l.length - r)) := by
    rw [List.take_append, List.take_of_length_le (by simpa only [List.length_drop] using hwrap),
      List.length_drop, List.take_take, Nat.min_eq_left hj]
  rw [List.rotate_eq_drop_append_take hr, htake, List.sum_append]
  have hs := List.sum_take_add_sum_drop l r
  linarith

lemma exists_rotate_strictly_positive_prefixes (l : List ℝ) (hsum : 0 < l.sum) :
    ∃ r < l.length, ∀ k, 0 < k → k ≤ l.length →
      0 < ((l.rotate r).take k).sum := by
  have hn : 0 < l.length := by
    by_contra h
    have hempty : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hempty] at hsum
  obtain ⟨r, hr, hmin, hlast⟩ :=
    exists_last_min_on_range (fun j => (l.take j).sum) l.length hn
  have hrzero : (l.take r).sum ≤ 0 := by
    simpa using hmin 0 hn
  have hafter : ∀ j, r < j → j ≤ l.length → (l.take r).sum < (l.take j).sum := by
    intro j hrj hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact hlast j hrj hj
    · simpa using lt_of_le_of_lt hrzero hsum
  refine ⟨r, hr, ?_⟩
  intro k hkpos hk
  by_cases hnowrap : r + k ≤ l.length
  · have heq := sum_take_rotate_no_wrap l r k hr.le hnowrap
    have hstrict := hafter (r + k) (by omega) hnowrap
    linarith
  · have hwrap : l.length - r ≤ k := by omega
    have heq := sum_take_rotate_wrap l r k hr.le hwrap hk
    have hj : k - (l.length - r) < l.length := by omega
    have hlow := hmin (k - (l.length - r)) hj
    linarith

end ArgmaxPositiveRotation

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace ArgmaxCyclicSurvival

lemma ofFn_rotate_eq {n : ℕ} (x : Fin n → ℝ) (r : Fin n) :
    (List.ofFn x).rotate r.val = List.ofFn (fun i => x (i + r)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_rotate, List.length_ofFn, List.getElem_ofFn]
    congr 1

lemma exists_positive_prefix_rotation {n : ℕ} (x : Fin n → ℝ)
    (hx : 0 < ∑ i, x i) :
    ∃ r : Fin n, ∀ k : Fin n,
      0 < ∑ i ∈ Finset.univ.filter (fun j => j ≤ k), x (i + r) := by
  obtain ⟨r, hr, hp⟩ := ArgmaxPositiveRotation.exists_rotate_strictly_positive_prefixes
    (List.ofFn x) (by simpa only [List.sum_ofFn] using hx)
  have hrn : r < n := by simpa only [List.length_ofFn] using hr
  let r' : Fin n := ⟨r, hrn⟩
  refine ⟨r', ?_⟩
  intro k
  have h := hp (k.val + 1) (Nat.succ_pos _) (by simpa only [List.length_ofFn] using Nat.succ_le_of_lt k.isLt)
  rw [show r = r'.val from rfl, ofFn_rotate_eq, List.sum_take_ofFn] at h
  simpa only [Fin.le_def, Nat.lt_succ_iff] using h

lemma measurableSet_positive_prefixes (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | ∀ k : Fin n,
      0 < ∑ i ∈ Finset.univ.filter (fun j => j ≤ k), x i} := by
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  exact (isOpen_lt continuous_const (by fun_prop)).measurableSet

lemma measurePreserving_pi_precomp {n : ℕ} (μ : Measure ℝ) [SigmaFinite μ]
    (e : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun (x : Fin n → ℝ) i => x (e i))
      (Measure.pi (fun _ : Fin n => μ)) (Measure.pi (fun _ : Fin n => μ)) := by
  convert measurePreserving_piCongrLeft (α := fun _ : Fin n => ℝ)
    (fun _ : Fin n => μ) e.symm using 1
  ext x i
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

theorem total_positive_le_card_mul_survival (n : ℕ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (Measure.pi (fun _ : Fin n => μ)).real {x : Fin n → ℝ | 0 < ∑ i, x i} ≤
      (n : ℝ) * (Measure.pi (fun _ : Fin n => μ)).real
        {x : Fin n → ℝ | ∀ k : Fin n,
          0 < ∑ i ∈ Finset.univ.filter (fun j => j ≤ k), x i} := by
  let A : Set (Fin n → ℝ) := {x | ∀ k : Fin n,
    0 < ∑ i ∈ Finset.univ.filter (fun j => j ≤ k), x i}
  let rot (r : Fin n) (x : Fin n → ℝ) : Fin n → ℝ := fun i => x (i + r)
  have hsub : {x : Fin n → ℝ | 0 < ∑ i, x i} ⊆ ⋃ r : Fin n, rot r ⁻¹' A := by
    intro x hx
    obtain ⟨r, hr⟩ := exists_positive_prefix_rotation x hx
    exact Set.mem_iUnion.mpr ⟨r, hr⟩
  have hmeasure (r : Fin n) :
      (Measure.pi (fun _ : Fin n => μ)).real (rot r ⁻¹' A) =
        (Measure.pi (fun _ : Fin n => μ)).real A := by
    exact (measurePreserving_pi_precomp μ (finCycle r)).measureReal_preimage
      (measurableSet_positive_prefixes n).nullMeasurableSet
  calc
    _ ≤ (Measure.pi (fun _ : Fin n => μ)).real (⋃ r : Fin n, rot r ⁻¹' A) :=
      measureReal_mono hsub
    _ ≤ ∑ r : Fin n, (Measure.pi (fun _ : Fin n => μ)).real (rot r ⁻¹' A) :=
      measureReal_iUnion_fintype_le _
    _ = _ := by simp_rw [hmeasure]; simp [A]

/-- In particular, the finite Gaussian random-walk survival probability is at
least the endpoint-positive probability divided by the number of steps. -/
theorem gaussian_survival_ge_endpoint_div (n : ℕ) (hn : 0 < n) (d : ℝ) :
    (Measure.pi (fun _ : Fin n => gaussianReal (-d) 1)).real
        {x : Fin n → ℝ | 0 < ∑ i, x i} / (n : ℝ) ≤
      (Measure.pi (fun _ : Fin n => gaussianReal (-d) 1)).real
        {x : Fin n → ℝ | ∀ k : Fin n,
          0 < ∑ i ∈ Finset.univ.filter (fun j => j ≤ k), x i} := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  apply (div_le_iff₀ hn').mpr
  simpa only [mul_comm] using total_positive_le_card_mul_survival n (gaussianReal (-d) 1)

end ArgmaxCyclicSurvival

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory

namespace ArgmaxGaussianEndpointLaw

lemma gaussian_endpoint_hasLaw (n : ℕ) (d : ℝ) :
    HasLaw (fun x : Fin n → ℝ => ∑ i, x i)
      (gaussianReal (-(n : ℝ) * d) (n : ℝ≥0))
      (Measure.pi (fun _ : Fin n => gaussianReal (-d) 1)) := by
  refine ⟨by fun_prop, ?_⟩
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_sum_pi_eq_prod]
  simp only [Finset.prod_apply, charFun_gaussianReal, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

end ArgmaxGaussianEndpointLaw

/-! An explicit scalar Gaussian endpoint lower bound. This uses the density
only on (0,1], and does not assert a survival upper bound or an argmax law. -/

open MeasureTheory ProbabilityTheory

namespace ArgmaxGaussianEndpoint

lemma unit_interval_exponent_bound (d v x : ℝ) (hd : 0 ≤ d) (hv : 1 ≤ v)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    -(v * d) ^ 2 / (2 * v) - d - 1 / 2 ≤ -(x + v * d) ^ 2 / (2 * v) := by
  have hvpos : 0 < v := by linarith
  have hdx : d * x ≤ d := by nlinarith
  have hdxv : v * (d * x) ≤ v * d := mul_le_mul_of_nonneg_left hdx hvpos.le
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  apply (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * v)).2
    at hx2
  field_simp
  nlinarith

lemma pdf_lower_on_unit_interval (n : ℕ) (hn : 1 ≤ n) (d : ℝ) (hd : 0 ≤ d)
    (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    (Real.exp (-d - 1 / 2) / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(d ^ 2 / 2) * (n : ℝ)) / Real.sqrt (n : ℝ) ≤
      gaussianPDFReal (-(n : ℝ) * d) (n : NNReal) x := by
  have hnreal : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hexp : -(d ^ 2 / 2) * (n : ℝ) - d - 1 / 2 ≤
      -(x + (n : ℝ) * d) ^ 2 / (2 * (n : ℝ)) := by
    have h := unit_interval_exponent_bound d n x hd hnreal hx.1.le hx.2
    have heq : -((n : ℝ) * d) ^ 2 / (2 * (n : ℝ)) =
        -(d ^ 2 / 2) * (n : ℝ) := by field_simp
    simpa only [heq] using h
  have hfactor :
      (Real.exp (-d - 1 / 2) / Real.sqrt (2 * Real.pi)) *
          Real.exp (-(d ^ 2 / 2) * (n : ℝ)) / Real.sqrt (n : ℝ) =
        (Real.sqrt (2 * Real.pi * (n : ℝ)))⁻¹ *
          Real.exp (-(d ^ 2 / 2) * (n : ℝ) - d - 1 / 2) := by
    rw [Real.sqrt_mul (show (0 : ℝ) ≤ 2 * Real.pi by positivity) (n : ℝ)]
    rw [show -(d ^ 2 / 2) * (n : ℝ) - d - 1 / 2 =
      (-d - 1 / 2) + (-(d ^ 2 / 2) * (n : ℝ)) by ring, Real.exp_add]
    ring
  rw [hfactor]
  simp only [gaussianPDFReal, NNReal.coe_natCast]
  rw [show x - (-(n : ℝ) * d) = x + (n : ℝ) * d by ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)

theorem gaussian_endpoint_lower (n : ℕ) (hn : 1 ≤ n) (d : ℝ) (hd : 0 ≤ d) :
    (Real.exp (-d - 1 / 2) / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(d ^ 2 / 2) * (n : ℝ)) / Real.sqrt (n : ℝ) ≤
      (gaussianReal (-(n : ℝ) * d) (n : NNReal)).real (Set.Ioi 0) := by
  have hn0 : (n : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpdf := integrable_gaussianPDFReal (-(n : ℝ) * d) (n : NNReal)
  have hlow := setIntegral_ge_of_const_le_real
    (μ := volume) measurableSet_Ioc (by simp)
    (pdf_lower_on_unit_interval n hn d hd) hpdf.integrableOn
  have hlow' :
      (Real.exp (-d - 1 / 2) / Real.sqrt (2 * Real.pi)) *
          Real.exp (-(d ^ 2 / 2) * (n : ℝ)) / Real.sqrt (n : ℝ) ≤
        ∫ x in Set.Ioc (0 : ℝ) 1, gaussianPDFReal (-(n : ℝ) * d) (n : NNReal) x := by
    simpa only [Real.volume_real_Ioc, sub_zero, max_eq_left zero_le_one, mul_one] using hlow
  calc
    _ ≤ ∫ x in Set.Ioc (0 : ℝ) 1, gaussianPDFReal (-(n : ℝ) * d) (n : NNReal) x := hlow'
    _ = (gaussianReal (-(n : ℝ) * d) (n : NNReal)).real (Set.Ioc 0 1) := by
      rw [measureReal_def, gaussianReal_apply_eq_integral _ hn0]
      rw [ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
    _ ≤ _ := measureReal_mono (fun _ hx => hx.1)

end ArgmaxGaussianEndpoint

namespace ArgmaxSurvivalLower

/-- A finite negative-drift Gaussian walk has the expected exponential/polynomial
survival lower bound, obtained without a survival generating identity. -/
theorem gaussian_survival_lower (n : ℕ) (hn : 1 ≤ n) (d : ℝ) (hd : 0 ≤ d) :
    (Real.exp (-d - 1 / 2) / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(d ^ 2 / 2) * (n : ℝ)) /
          ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
      (Measure.pi (fun _ : Fin n => gaussianReal (-d) 1)).real
        {x : Fin n → ℝ | ∀ k : Fin n,
          0 < ∑ i ∈ Finset.univ.filter (fun j => j ≤ k), x i} := by
  have hendpoint := ArgmaxGaussianEndpoint.gaussian_endpoint_lower n hn d hd
  have hlaw := (ArgmaxGaussianEndpointLaw.gaussian_endpoint_hasLaw n d).measureReal_eq
    (p := fun x : ℝ => 0 < x) measurableSet_Ioi
  have hendpoint' :
      (Real.exp (-d - 1 / 2) / Real.sqrt (2 * Real.pi)) *
          Real.exp (-(d ^ 2 / 2) * (n : ℝ)) / Real.sqrt (n : ℝ) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal (-d) 1)).real
          {x : Fin n → ℝ | 0 < ∑ i, x i} := by
    rw [hlaw]
    exact hendpoint
  calc
    _ = ((Real.exp (-d - 1 / 2) / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(d ^ 2 / 2) * (n : ℝ)) / Real.sqrt (n : ℝ)) / (n : ℝ) := by
      rw [div_div, mul_comm (n : ℝ) (Real.sqrt (n : ℝ))]
    _ ≤ _ := (div_le_div_of_nonneg_right hendpoint' (Nat.cast_nonneg n)).trans
      (ArgmaxCyclicSurvival.gaussian_survival_ge_endpoint_div n (by omega) d)

theorem gaussian_survival_profile_lower (n : ℕ) (hn : 1 ≤ n) (d : ℝ) (hd : 0 ≤ d) :
    (Real.exp (-d - 1 / 2) / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(d ^ 2 / 2) * (n : ℝ)) / (1 + (n : ℝ)) ^ ((3 : ℝ) / 2) ≤
      (Measure.pi (fun _ : Fin n => gaussianReal (-d) 1)).real
        {x : Fin n → ℝ | ∀ k : Fin n,
          0 < ∑ i ∈ Finset.univ.filter (fun j => j ≤ k), x i} := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have heq : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add hnpos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hden : (n : ℝ) * Real.sqrt (n : ℝ) ≤ (1 + (n : ℝ)) ^ ((3 : ℝ) / 2) := by
    rw [← heq]
    exact Real.rpow_le_rpow hnpos.le (by linarith) (by norm_num)
  have hdenpos : 0 < (n : ℝ) * Real.sqrt (n : ℝ) :=
    mul_pos hnpos (Real.sqrt_pos.mpr hnpos)
  exact (div_le_div_of_nonneg_left (by positivity) hdenpos hden).trans
    (gaussian_survival_lower n hn d hd)

theorem brownian_survival_profile_lower
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : NNReal → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (n : ℕ) (hn : 1 ≤ n) (d : ℝ) (hd : 0 ≤ d) :
    (Real.exp (-d - 1 / 2) / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(d ^ 2 / 2) * (n : ℝ)) / (1 + (n : ℝ)) ^ ((3 : ℝ) / 2) ≤
      P.real {ω | ∀ k : Fin n,
        0 < B ((k.val + 1 : ℕ) : NNReal) ω - d * (k.val + 1 : ℕ)} := by
  have heq := (ArgmaxBrownianTilt.positive_brownian_values_survival hB n d).trans
    (ArgmaxGaussianTilt.positive_prefixes_negative_shift n d).symm
  rw [heq]
  exact gaussian_survival_profile_lower n hn d hd

end ArgmaxSurvivalLower
