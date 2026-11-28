import OMAStatements.S_mo_433629
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.CDF
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.NormNum

/-!
# A Hoeffding inequality for independent random measures

Tyler6 asked whether averaging random probability measures on a bounded
interval admits the scalar Hoeffding tail bound for Wasserstein distance.
https://mathoverflow.net/questions/433629/

For first-order Wasserstein distance and independent random measures the
bound holds with the stated constants. At each real threshold the independent
CDF values lie in [0,1] and have a common mean. Exponential Hoeffding at each
threshold, Jensen over the interval, and the one-dimensional CDF bound
on the Kantorovich–Rubinstein distance give the result. The product law
allows different marginal laws and support restrictions up to null sets.
-/

open OMA.S_mo_433629

namespace MO433629Bernoulli
open Real Set

private theorem minimum_of_monotone_derivative (F G : ℝ → ℝ)
    (hF : ∀ t, HasDerivAt F (G t) t) (hm : Monotone G) (hz : G 0 = 0) (t : ℝ) :
    F 0 ≤ F t := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hF x).continuousAt)
  rcases le_total 0 t with ht | ht
  · have h := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
      hc.continuousOn (fun x _ => (hF x).hasDerivWithinAt)
      (fun x hx => hz ▸ hm (Set.mem_Ici.mp (interior_subset hx)))
    exact h (by simp) (Set.mem_Ici.mpr ht) ht
  · have h := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic (0 : ℝ))
      hc.continuousOn (fun x _ => (hF x).hasDerivWithinAt)
      (fun x hx => hz ▸ hm (Set.mem_Iic.mp (interior_subset hx)))
    exact h (Set.mem_Iic.mpr ht) (by simp) ht

/-- The Bernoulli exponential moment bound for arbitrary success probability. -/
theorem mgf_bound (p t : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    1 - p + p * Real.exp t ≤ Real.exp (p*t + t^2/8) := by
  let A (x : ℝ) := p * exp x
  let B (x : ℝ) := 1 - p + A x
  let F (x : ℝ) := p*x + x^2/8 - log (B x)
  let G (x : ℝ) := p + x/4 - A x / B x
  have hB (x : ℝ) : 0 < B x := by
    by_cases hpz : p = 0
    · simp [B,A,hpz]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp') (mul_pos (lt_of_le_of_ne hp (Ne.symm hpz)) (exp_pos _))
  have hA' (x : ℝ) : HasDerivAt A (A x) x := (hasDerivAt_exp x).const_mul p
  have hB' (x : ℝ) : HasDerivAt B (A x) x := (hA' x).const_add (1-p)
  have hF (x : ℝ) : HasDerivAt F (G x) x := by
    have h := (((hasDerivAt_id x).const_mul p).add (((hasDerivAt_id x).pow 2).div_const 8)).sub
      ((hB' x).log (hB x).ne')
    exact h.congr_deriv (by dsimp [G]; ring)
  have hm : Monotone G := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun x => 1/4 - (A x * B x - A x * A x) / (B x)^2)
    · intro x
      have h := (((hasDerivAt_id x).div_const 4).const_add p).sub
        ((hA' x).div (hB' x) (hB x).ne')
      exact h
    · intro x
      have hx := hB x
      have hpos : 0 < (B x)^2 := sq_pos_of_pos hx
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hpos).mpr
      nlinarith [sq_nonneg (B x - 2 * A x)]
  have hz : G 0 = 0 := by simp [G,A,B]
  have hfz : F 0 = 0 := by simp [F,A,B]
  have hmain := minimum_of_monotone_derivative F G hF hm hz t
  rw [hfz] at hmain
  have ht : log (B t) ≤ p*t + t^2/8 := sub_nonneg.mp hmain
  simpa only [exp_log (hB t)] using exp_le_exp.mpr ht
end MO433629Bernoulli


namespace IntegratedScalar
open MeasureTheory Real
open scoped BigOperators

theorem chord_exp {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    exp (u*x) ≤ 1 + (exp u - 1) * x := by
  calc
    _ = exp ((1-x) * 0 + x * u) := by congr 1; ring
    _ ≤ (1-x) * exp 0 + x * exp u :=
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr hx.2) hx.1 (by ring)
    _ = _ := by rw [exp_zero]; ring

theorem scalar_mgf
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hm : Measurable X) (hb : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    (∫ ω, exp (u * (X ω - ∫ z, X z ∂μ)) ∂μ) ≤ exp (u^2/8) := by
  let p := ∫ z, X z ∂μ
  have hi : Integrable X μ :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all μ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]; exact (hb ω).2)
  have h0 : 0 ≤ p := integral_nonneg fun ω => (hb ω).1
  have h1 : p ≤ 1 := by
    simpa [p] using integral_mono hi (integrable_const (1 : ℝ)) (fun ω => (hb ω).2)
  have hexp : Integrable (fun ω => exp (u*X ω)) μ := by
    apply (integrable_const (exp |u|)).mono' (by fun_prop)
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    calc
      _ ≤ |u * X ω| := le_abs_self _
      _ = |u| * X ω := by rw [abs_mul, abs_of_nonneg (hb ω).1]
      _ ≤ |u| * 1 := mul_le_mul_of_nonneg_left (hb ω).2 (abs_nonneg _)
      _ = _ := mul_one _
  have hlin : Integrable (fun ω => (exp u - 1) * X ω) μ := hi.const_mul _
  have hupper : (∫ ω, exp (u * X ω) ∂μ) ≤ 1 + (exp u - 1) * p := by
    have h := integral_mono hexp ((integrable_const (1 : ℝ)).add hlin) (fun ω => chord_exp (hb ω) u)
    change _ ≤ ∫ ω, 1 + (exp u - 1) * X ω ∂μ at h
    rw [integral_add (integrable_const (1 : ℝ)) hlin, integral_const_mul] at h
    simpa [p] using h
  have hpt : ∀ ω, exp (u * (X ω - p)) = exp (-(u*p)) * exp (u*X ω) := by
    intro ω; rw [← exp_add]; congr 1; ring
  change (∫ ω, exp (u * (X ω - p)) ∂μ) ≤ _
  simp_rw [hpt, integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hupper (exp_pos _).le).trans
  calc
    _ = exp (-(u*p)) * (1-p+p*exp u) := by ring
    _ ≤ exp (-(u*p)) * exp (p*u+u^2/8) :=
      mul_le_mul_of_nonneg_left (MO433629Bernoulli.mgf_bound p u h0 h1) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem product_mgf
    {n : ℕ} (hn : 0 < n) {E : Fin n → Type*} [mE : ∀ i, MeasurableSpace (E i)]
    (μ : (i : Fin n) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (X : (i : Fin n) → E i → ℝ) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    (∫ ω, exp (u * ((∑ i : Fin n, (X i (ω i) - ∫ z, X i z ∂μ i)) / n))
      ∂Measure.pi μ) ≤ exp (u^2/(8*n)) := by
  let Y (i : Fin n) (ω : E i) := X i ω - ∫ z, X i z ∂μ i
  let t := u / n
  have hpt (ω : (i : Fin n) → E i) :
      exp (u * ((∑ i, Y i (ω i)) / n)) = ∏ i, exp (t*Y i (ω i)) := by
    rw [← Real.exp_sum]; congr 1; rw [← Finset.mul_sum]; dsimp [t]; ring
  change (∫ ω, exp (u * ((∑ i, Y i (ω i)) / n)) ∂Measure.pi μ) ≤ _
  simp_rw [hpt]
  rw [integral_fin_nat_prod_eq_prod (μ := μ) (fun i z => exp (t*Y i z))]
  calc
    _ ≤ ∏ _i : Fin n, exp (t^2/8) :=
      Finset.prod_le_prod (fun i _ => integral_nonneg (fun _ => (exp_pos _).le))
        (fun i _ => scalar_mgf (μ i) (X i) (hm i) (hb i) t)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      congr 1; dsimp [t]; have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp <;> ring

end IntegratedScalar

/-! Integrated concentration for one-dimensional CDF errors. -/
namespace IntegratedConcentration
open MeasureTheory Real

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]

theorem exp_mean_le_mean_exp (ν : Measure S) [IsProbabilityMeasure ν]
    (f : S → ℝ) (hf : Integrable f ν) (he : Integrable (fun s => exp (f s)) ν) :
    exp (∫ s, f s ∂ν) ≤ ∫ s, exp (f s) ∂ν := by
  let a := ∫ s, f s ∂ν
  have pointwise (s : S) : exp a * (f s - a + 1) ≤ exp (f s) := by
    calc
      _ ≤ exp a * exp (f s - a) :=
        mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
      _ = exp (f s) := by rw [← exp_add]; congr 1; ring
  have h := integral_mono (((hf.sub (integrable_const a)).add (integrable_const 1)).const_mul (exp a))
    he pointwise
  simp only [Pi.sub_apply, Pi.add_apply] at h
  have hsub : Integrable (fun s => f s - a) ν := hf.sub (integrable_const a)
  rw [integral_const_mul, integral_add hsub (integrable_const 1),
    integral_sub hf (integrable_const a)] at h
  simpa [a] using h

theorem exp_abs_le_pair (z : ℝ) : exp |z| ≤ exp z + exp (-z) := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]; linarith [exp_pos (-z)]
  · rw [abs_of_nonpos hz]; linarith [exp_pos z]

/-- An arbitrary family of two-sided exponential moment bounds yields an
exponential moment bound for its integrated absolute value. No independence
across the index s is needed. -/
theorem integral_mgf (μ : Measure Ω) (ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D : Ω → S → ℝ) (θ K : ℝ) (hθ : 0 ≤ θ)
    (habs : ∀ ω, Integrable (fun s => |D ω s|) ν)
    (hexp : ∀ ω, Integrable (fun s => exp (θ * |D ω s|)) ν)
    (hpos : Integrable (fun z : Ω × S => exp (θ * D z.1 z.2)) (μ.prod ν))
    (hneg : Integrable (fun z : Ω × S => exp (-(θ * D z.1 z.2))) (μ.prod ν))
    (hleft : Integrable (fun ω => exp (θ * ∫ s, |D ω s| ∂ν)) μ)
    (hK : ∀ s, (∫ ω, exp (θ * D ω s) ∂μ) ≤ K ∧
       (∫ ω, exp (-(θ * D ω s)) ∂μ) ≤ K) :
    (∫ ω, exp (θ * ∫ s, |D ω s| ∂ν) ∂μ) ≤ 2*K := by
  have hpair : Integrable (fun z : Ω × S => exp (θ * D z.1 z.2) + exp (-(θ * D z.1 z.2))) (μ.prod ν) := hpos.add hneg
  calc
    _ ≤ ∫ ω, ∫ s, exp (θ * D ω s) + exp (-(θ * D ω s)) ∂ν ∂μ := by
      apply integral_mono_ae hleft hpair.integral_prod_left
      filter_upwards [hpos.prod_right_ae, hneg.prod_right_ae] with ω hp hn
      rw [← integral_const_mul]
      exact (exp_mean_le_mean_exp ν _ ((habs ω).const_mul θ) (hexp ω)).trans
        (integral_mono (hexp ω) (hp.add hn) (fun s => by
          change exp (θ * |D ω s|) ≤ exp (θ * D ω s) + exp (-(θ * D ω s))
          simpa only [abs_mul, abs_of_nonneg hθ] using exp_abs_le_pair (θ * D ω s)))
    _ = ∫ s, ∫ ω, exp (θ * D ω s) + exp (-(θ * D ω s)) ∂μ ∂ν :=
      integral_integral_swap hpair
    _ ≤ ∫ _ : S, 2*K ∂ν := by
      apply integral_mono_ae hpair.integral_prod_right (integrable_const _)
      filter_upwards [hpos.prod_left_ae, hneg.prod_left_ae] with s hp hn
      rw [integral_add hp hn]
      linarith [(hK s).1, (hK s).2]
    _ = _ := by simp

theorem hoeffding_tail_from_mgf (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t)
    (hi : ∀ θ : ℝ, 0 ≤ θ → Integrable (fun ω => exp (θ * Z ω)) μ)
    (hm : ∀ θ : ℝ, 0 ≤ θ →
      (∫ ω, exp (θ * Z ω) ∂μ) ≤ 2 * exp (θ^2 / (8 * n))) :
    μ.real {ω | t ≤ Z ω} ≤ 2 * exp (-2 * n * t^2) := by
  let θ : ℝ := 4 * n * t
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl : 0 < θ := by dsimp [θ]; positivity
  have hset : {ω | exp (θ*t) ≤ exp (θ * Z ω)} = {ω | t ≤ Z ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, exp_le_exp, mul_le_mul_iff_right₀ hl]
  have h := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun ω => exp (θ * Z ω))
    (ae_of_all μ (fun _ => (exp_pos _).le)) (hi _ hl.le) (exp (θ*t))
  rw [hset] at h
  have hcoeff : θ^2 / (8 * n) = -2 * n * t^2 + θ*t := by
    dsimp [θ]; field_simp; ring
  have hb := h.trans (hm _ hl.le)
  rw [hcoeff, exp_add] at hb
  apply (mul_le_mul_iff_left₀ (exp_pos (θ*t))).mp
  simpa only [mul_comm (exp (θ*t)), mul_assoc] using hb

end IntegratedConcentration

namespace IntegratedConcentration
open MeasureTheory Real
variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]

private theorem integrable_absBound {A : Type*} [MeasurableSpace A] (m : Measure A)
    [IsFiniteMeasure m] (g : A → ℝ) (C : ℝ) (hg : Measurable g) (hb : ∀ z, |g z| ≤ C) :
    Integrable g m :=
  (integrable_const C).mono' hg.aestronglyMeasurable
    (ae_of_all m (fun z => by simpa [Real.norm_eq_abs] using hb z))

theorem bounded_field_tail (μ : Measure Ω) (ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D : Ω × S → ℝ) (hD : Measurable D) (hb : ∀ z, |D z| ≤ 1)
    (n : ℕ) (hn : 0 < n)
    (hscalar : ∀ (s : S) (u : ℝ),
      (∫ ω, exp (u * D (ω,s)) ∂μ) ≤ exp (u^2 / (8*n)))
    (t : ℝ) (ht : 0 < t) :
    μ.real {ω | t ≤ ∫ s, |D (ω,s)| ∂ν} ≤ 2 * exp (-2 * n * t^2) := by
  have absInt (ω : Ω) : Integrable (fun s => |D (ω,s)|) ν :=
    integrable_absBound ν _ 1 (by fun_prop) (fun s => by simpa only [abs_abs] using hb (ω,s))
  have aveBound (ω : Ω) : |∫ s, |D (ω,s)| ∂ν| ≤ 1 := by
    rw [abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (absInt ω) (integrable_const (1 : ℝ)) (fun s => hb (ω,s))
  have exponentBound (g u : ℝ) (hg : |g| ≤ 1) : |exp (u*g)| ≤ exp |u| := by
    rw [abs_of_pos (exp_pos _), exp_le_exp]
    calc
      _ ≤ |u*g| := le_abs_self _
      _ = |u| * |g| := abs_mul _ _
      _ ≤ |u| * 1 := mul_le_mul_of_nonneg_left hg (abs_nonneg _)
      _ = _ := mul_one _
  have aveMeas : Measurable (fun ω => ∫ s, |D (ω,s)| ∂ν) :=
    (show Measurable (fun z : Ω × S => |D z|) by fun_prop).stronglyMeasurable.integral_prod_right'.measurable
  have aveInt (u : ℝ) : Integrable (fun ω => exp (u * ∫ s, |D (ω,s)| ∂ν)) μ :=
    integrable_absBound μ _ (exp |u|) (by fun_prop) (fun ω => exponentBound _ u (aveBound ω))
  apply hoeffding_tail_from_mgf μ _ n hn t ht (fun u _ => aveInt u)
  intro u hu
  apply integral_mgf μ ν (fun ω s => D (ω,s)) u _ hu absInt
  · intro ω
    exact integrable_absBound ν _ (exp |u|) (by fun_prop)
      (fun s => exponentBound _ u (by simpa only [abs_abs] using hb (ω,s)))
  · exact integrable_absBound _ _ (exp |u|) (by fun_prop) (fun z => exponentBound _ u (hb z))
  · exact integrable_absBound _ _ (exp |-u|) (by fun_prop) (fun z => by
      simpa only [neg_mul] using exponentBound _ (-u) (hb z))
  · exact aveInt u
  · intro s
    exact ⟨hscalar s u, by simpa only [neg_mul, neg_sq] using hscalar s (-u)⟩

end IntegratedConcentration

namespace IntegratedConcentration
open MeasureTheory Real Set
open scoped ENNReal

/-- Uniform probability on the interval used for the CDF distance integral. -/
noncomputable def intervalLaw (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b-a))⁻¹ • volume.restrict (Icc a b)

theorem intervalLaw_probability (a b : ℝ) (hab : a < b) :
    IsProbabilityMeasure (intervalLaw a b) := by
  constructor
  simp [intervalLaw, Measure.smul_apply, Real.volume_Icc]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)) ENNReal.ofReal_ne_top

theorem intervalLaw_integral (a b : ℝ) (hab : a < b) (g : ℝ → ℝ) :
    (∫ s, g s ∂intervalLaw a b) = (∫ s in Icc a b, g s) / (b-a) := by
  rw [intervalLaw, integral_smul_measure]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_pos.mpr hab).le, smul_eq_mul,
    div_eq_mul_inv, mul_comm]

/-- Transfer the bounded-field concentration bound to any error dominated
by the integral of the absolute field on the support interval. -/
theorem interval_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n)
    (D : Ω × ℝ → ℝ) (hD : Measurable D) (hb : ∀ z, |D z| ≤ 1)
    (hscalar : ∀ (s u : ℝ), (∫ ω, exp (u * D (ω,s)) ∂μ) ≤ exp (u^2 / (8*n)))
    (Z : Ω → ℝ) (hZ : ∀ᵐ ω ∂μ, Z ω ≤ ∫ s in Icc a b, |D (ω,s)|)
    (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ Z ω} ≤ 2 * exp (-2 * n * t^2 / (b-a)^2) := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa using (show μ.real {ω | 0 ≤ Z ω} ≤ 2 by
      linarith [show μ.real {ω | 0 ≤ Z ω} ≤ 1 from measureReal_le_one])
  have hd := sub_pos.mpr hab
  letI := intervalLaw_probability a b hab
  have hg := bounded_field_tail μ (intervalLaw a b) D hD hb n hn hscalar _ (div_pos ht hd)
  have hset : {ω | t ≤ Z ω} ≤ᵐ[μ] {ω | t/(b-a) ≤ ∫ s, |D (ω,s)| ∂intervalLaw a b} := by
    filter_upwards [hZ] with ω hz
    intro hω
    change t/(b-a) ≤ ∫ s, |D (ω,s)| ∂intervalLaw a b
    rw [intervalLaw_integral a b hab, div_le_div_iff_of_pos_right hd]
    exact hω.trans hz
  calc
    _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hset)
    _ ≤ _ := hg
    _ = _ := by rw [div_pow]; ring

end IntegratedConcentration

/-! Independent random probability measures on the real line.
The individual random measures are arbitrary Markov kernels on the marginal
outcome space. The outcomes have their product law. The mean measure is the
ordinary mixture of the kernel against its marginal law. -/
namespace RandomMeasureConcentration
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

theorem empirical_probability (κ : Fin n → Kernel Ω ℝ) [∀ i, IsMarkovKernel (κ i)]
    (hn : 0 < n) (w : Fin n → Ω) : IsProbabilityMeasure (empirical κ w) := by
  refine ⟨?_⟩
  simp [empirical, Measure.smul_apply, Measure.finsetSum_apply]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (by simp)

theorem empirical_cdf (κ : Fin n → Kernel Ω ℝ) [∀ i, IsMarkovKernel (κ i)]
    (hn : 0 < n) (w : Fin n → Ω) (s : ℝ) :
    cdf (empirical κ w) s = (∑ i, cdf (κ i (w i)) s) / n := by
  letI := empirical_probability κ hn w
  rw [cdf_eq_real (empirical κ w)]
  simp only [cdf_eq_real, measureReal_def, empirical, Measure.smul_apply,
    Measure.finsetSum_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum (fun i _ => measure_ne_top (κ i (w i)) _)]
  ring

/-- Joint measurability permits Fubini in the CDF parameter. -/
theorem cdf_joint (κ : Kernel Ω ℝ) [IsMarkovKernel κ] :
    Measurable (fun z : Ω × ℝ => cdf (κ z.1) z.2) := by
  let k : Kernel (Ω × ℝ) ℝ := ⟨fun z => κ z.1, κ.measurable.comp measurable_fst⟩
  letI : IsMarkovKernel k := ⟨fun z => by change IsProbabilityMeasure (κ z.1); infer_instance⟩
  have h : MeasurableSet {q : (Ω × ℝ) × ℝ | q.2 ≤ q.1.2} :=
    measurableSet_le measurable_snd measurable_fst.snd
  have hj := (Kernel.measurable_kernel_prodMk_left (κ := k) h).ennreal_toReal
  have he (z : Ω × ℝ) : k z (Prod.mk z ⁻¹' {q : (Ω × ℝ) × ℝ | q.2 ≤ q.1.2}) = κ z.1 (Iic z.2) := rfl
  simp only [he] at hj
  simpa only [cdf_eq_real, measureReal_def] using hj

theorem cdf_mean (p : Measure Ω) (κ : Kernel Ω ℝ) [IsMarkovKernel κ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hmean : p.bind κ = ν) (s : ℝ) :
    (∫ z, cdf (κ z) s ∂p) = cdf ν s := by
  simp only [cdf_eq_real, measureReal_def]
  rw [← hmean, Measure.bind_apply measurableSet_Iic κ.measurable.aemeasurable]
  exact integral_toReal ((Measure.measurable_coe measurableSet_Iic).comp κ.measurable).aemeasurable
    (ae_of_all _ fun z => measure_lt_top (κ z) _)

/-- The CDF error is a jointly measurable scalar field, uniformly in [-1,1]. -/
noncomputable def field (κ : Fin n → Kernel Ω ℝ) (ν : Measure ℝ) (z : (Fin n → Ω) × ℝ) : ℝ :=
  cdf (empirical κ z.1) z.2 - cdf ν z.2

theorem measurable_field (κ : Fin n → Kernel Ω ℝ) [∀ i, IsMarkovKernel (κ i)]
    (ν : Measure ℝ) (hn : 0 < n) : Measurable (field κ ν) := by
  have hi (i : Fin n) : Measurable (fun z : (Fin n → Ω) × ℝ => cdf (κ i (z.1 i)) z.2) := by
    let g : ((Fin n → Ω) × ℝ) → Ω × ℝ := fun z => (z.1 i, z.2)
    have hg : Measurable g := by dsimp [g]; fun_prop
    exact (cdf_joint (κ i)).comp hg
  change Measurable (fun z : (Fin n → Ω) × ℝ => cdf (empirical κ z.1) z.2 - cdf ν z.2)
  simp only [empirical_cdf κ hn]
  apply Measurable.sub
  · exact (Finset.measurable_fun_sum _ fun i _ => hi i).div_const _
  · exact (monotone_cdf ν).measurable.comp measurable_snd

theorem field_bound (κ : Fin n → Kernel Ω ℝ) (ν : Measure ℝ) (z : (Fin n → Ω) × ℝ) :
    |field κ ν z| ≤ 1 := by
  unfold field
  rw [abs_le]
  constructor <;> linarith [cdf_nonneg (empirical κ z.1) z.2, cdf_le_one (empirical κ z.1) z.2,
    cdf_nonneg ν z.2, cdf_le_one ν z.2]

theorem field_centered_sum (p : Fin n → Measure Ω) (κ : Fin n → Kernel Ω ℝ)
    [∀ i, IsMarkovKernel (κ i)] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hn : 0 < n) (hmean : ∀ i, (p i).bind (κ i) = ν) (w : Fin n → Ω) (s : ℝ) :
    field κ ν (w,s) =
      (∑ i, (cdf (κ i (w i)) s - ∫ z, cdf (κ i z) s ∂(p i))) / n := by
  simp only [field, empirical_cdf κ hn, cdf_mean _ _ _ (hmean _) _, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h : (n : ℝ) ≠ 0 := by positivity
  field_simp

theorem empirical_support (κ : Fin n → Kernel Ω ℝ) (w : Fin n → Ω) (s : Set ℝ)
    (hs : ∀ i, ∀ᵐ x ∂κ i (w i), x ∈ s) :
    ∀ᵐ x ∂empirical κ w, x ∈ s := by
  change s ∈ ae (empirical κ w)
  rw [mem_ae_iff]
  have hs' (i : Fin n) : κ i (w i) sᶜ = 0 := mem_ae_iff.mp (hs i)
  simp only [empirical, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  simp [hs']

theorem empirical_support_ae (p : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (p i)]
    (κ : Fin n → Kernel Ω ℝ) (s : Set ℝ)
    (hs : ∀ i, ∀ᵐ z ∂p i, ∀ᵐ x ∂κ i z, x ∈ s) :
    ∀ᵐ w ∂Measure.pi p, ∀ᵐ x ∂empirical κ w, x ∈ s := by
  have hi (i : Fin n) : ∀ᵐ w ∂Measure.pi p, ∀ᵐ x ∂κ i (w i), x ∈ s :=
    Measure.tendsto_eval_ae_ae (μ := p) (hs i)
  filter_upwards [ae_all_iff.mpr hi] with w hw
  exact empirical_support κ w s hw

theorem mean_support (p : Measure Ω) (κ : Kernel Ω ℝ) (ν : Measure ℝ)
    (hmean : p.bind κ = ν) (s : Set ℝ) (hsm : MeasurableSet s)
    (hs : ∀ᵐ z ∂p, ∀ᵐ x ∂κ z, x ∈ s) : ∀ᵐ x ∂ν, x ∈ s := by
  change s ∈ ae ν
  rw [mem_ae_iff, ← hmean, Measure.bind_apply hsm.compl κ.measurable.aemeasurable]
  exact (lintegral_congr_ae (hs.mono fun z hz => mem_ae_iff.mp hz)).trans (lintegral_zero)

end RandomMeasureConcentration

section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace MO433629W1CDF

lemma integrable_lipschitz_of_ae_mem_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a b : ℝ) (hs : ∀ᵐ x ∂μ, x ∈ Icc a b) (φ : ℝ → ℝ)
    (hφ : LipschitzWith 1 φ) : Integrable φ μ := by
  have hi : IntegrableOn φ (Icc a b) μ := hφ.continuous.integrableOn_Icc
  simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] using hi

/-- Fubini for the bounded lower-CDF kernel. -/
lemma integral_cdf_kernel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a b : ℝ) (g : ℝ → ℝ) (hg : Measurable g) (hgb : ∀ t, ‖g t‖ ≤ 1) :
    (∫ x, (∫ t in Icc a b, if x ≤ t then g t else 0) ∂μ) =
      ∫ t in Icc a b, cdf μ t * g t := by
  have hm : Measurable (fun z : ℝ × ℝ => if z.1 ≤ z.2 then g z.2 else 0) :=
    Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      (hg.comp measurable_snd) measurable_const
  have hi : Integrable (fun z : ℝ × ℝ => if z.1 ≤ z.2 then g z.2 else 0)
      (μ.prod (volume.restrict (Icc a b))) := by
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun z => by
      split_ifs
      · exact hgb z.2
      · simp
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    change (∫ x, (Iic t).indicator (fun _ : ℝ => g t) x ∂μ) = cdf μ t * g t
    rw [integral_indicator measurableSet_Iic, setIntegral_const, cdf_eq_real,
      smul_eq_mul]

lemma integral_deriv_cdf_kernel_eq (a b x : ℝ) (hx : x ∈ Icc a b)
    (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) :
    (∫ t in Icc a b, if x ≤ t then deriv φ t else 0) = φ b - φ x := by
  have hset : Icc a b ∩ Ici x = Icc x b := by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_Ici]
    constructor
    · exact fun h => ⟨h.2, h.1.2⟩
    · exact fun h => ⟨⟨hx.1.trans h.1, h.2⟩, h.1⟩
  calc
    _ = ∫ t in Icc a b, (Ici x).indicator (deriv φ) t := by rfl
    _ = ∫ t in Icc x b, deriv φ t := by
      rw [setIntegral_indicator measurableSet_Ici, hset]
    _ = ∫ t in x..b, deriv φ t := by
      rw [intervalIntegral.integral_of_le hx.2, integral_Icc_eq_integral_Ioc]
    _ = φ b - φ x :=
      (hφ.lipschitzOnWith.absolutelyContinuousOnInterval).integral_deriv_eq_sub

/-- The actual test integral, including atomic measures, is represented by its CDF. -/
lemma integral_lipschitz_eq_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a b : ℝ) (hs : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) :
    (∫ x, φ x ∂μ) = φ b - ∫ t in Icc a b, cdf μ t * deriv φ t := by
  have hi := integrable_lipschitz_of_ae_mem_Icc μ a b hs φ hφ
  have hrep := integral_cdf_kernel μ a b (deriv φ) (measurable_deriv φ)
    (fun t => by simpa using norm_deriv_le_of_lipschitz hφ (x₀ := t))
  have heq : (fun x => ∫ t in Icc a b, if x ≤ t then deriv φ t else 0) =ᵐ[μ]
      (fun x => φ b - φ x) := by
    filter_upwards [hs] with x hx
    exact integral_deriv_cdf_kernel_eq a b x hx φ hφ
  rw [integral_congr_ae heq, integral_sub (integrable_const _) hi] at hrep
  simp only [integral_const, probReal_univ, one_smul] at hrep
  linarith

lemma integrable_cdf_mul_deriv (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a b : ℝ) (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) :
    IntegrableOn (fun t => cdf μ t * deriv φ t) (Icc a b) := by
  refine (integrable_const (1 : ℝ)).mono' ?_ ?_
  · exact (((monotone_cdf μ).measurable).mul (measurable_deriv φ)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => by
      calc
        ‖cdf μ t * deriv φ t‖ = |cdf μ t| * ‖deriv φ t‖ := norm_mul _ _
        _ ≤ 1 * 1 := mul_le_mul
          (by simpa [abs_of_nonneg (cdf_nonneg μ t)] using cdf_le_one μ t)
          (by simpa using norm_deriv_le_of_lipschitz hφ (x₀ := t))
          (norm_nonneg _) (by norm_num)
        _ = 1 := one_mul _

lemma integrable_abs_cdf_sub (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (a b : ℝ) :
    IntegrableOn (fun t => |cdf μ t - cdf ν t|) (Icc a b) := by
  refine (integrable_const (1 : ℝ)).mono' ?_ ?_
  · exact (continuous_abs.measurable.comp
      ((monotone_cdf μ).measurable.sub (monotone_cdf ν).measurable)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_abs]
      apply abs_le.mpr
      constructor <;> linarith [cdf_nonneg μ t, cdf_nonneg ν t, cdf_le_one μ t,
        cdf_le_one ν t]

lemma lipschitz_integral_sub_le_cdf (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (a b : ℝ)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) (hν : ∀ᵐ x ∂ν, x ∈ Icc a b)
    (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) :
    |(∫ x, φ x ∂μ) - ∫ x, φ x ∂ν| ≤
      ∫ t in Icc a b, |cdf μ t - cdf ν t| := by
  have hμi := integrable_cdf_mul_deriv μ a b φ hφ
  have hνi := integrable_cdf_mul_deriv ν a b φ hφ
  rw [integral_lipschitz_eq_cdf μ a b hμ φ hφ,
    integral_lipschitz_eq_cdf ν a b hν φ hφ]
  have heq : (φ b - ∫ t in Icc a b, cdf μ t * deriv φ t) -
      (φ b - ∫ t in Icc a b, cdf ν t * deriv φ t) =
      -(∫ t in Icc a b, (cdf μ t - cdf ν t) * deriv φ t) := by
    simp_rw [sub_mul]
    rw [integral_sub hμi hνi]
    ring
  rw [heq, abs_neg]
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (f := fun t => (cdf μ t - cdf ν t) * deriv φ t)
    (integrable_abs_cdf_sub μ ν a b)
  exact Filter.Eventually.of_forall fun t => by
    calc
      ‖(cdf μ t - cdf ν t) * deriv φ t‖ =
          |cdf μ t - cdf ν t| * ‖deriv φ t‖ := norm_mul _ _
      _ ≤ |cdf μ t - cdf ν t| * 1 := mul_le_mul_of_nonneg_left
        (by simpa using norm_deriv_le_of_lipschitz hφ (x₀ := t)) (abs_nonneg _)
      _ = |cdf μ t - cdf ν t| := mul_one _

/-- The requested actual W1 bridge. No density, atomlessness, or supplied analytic bound. -/
theorem w1_le_integral_abs_cdf_sub (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (a b : ℝ)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) (hν : ∀ᵐ x ∂ν, x ∈ Icc a b) :
    w1 μ ν ≤ ∫ t in Icc a b, |cdf μ t - cdf ν t| := by
  apply csSup_le
  · refine ⟨0, ?_⟩
    exact ⟨fun _ => 0, (LipschitzWith.const _).weaken (by norm_num), by simp⟩
  · rintro z ⟨φ, hφ, rfl⟩
    exact lipschitz_integral_sub_le_cdf μ ν a b hμ hν φ hφ

end MO433629W1CDF
end

namespace RandomMeasureConcentration
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- Scalar MGF of the empirical CDF error under the full random-measure model. -/
theorem field_mgf (p : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (p i)]
    (κ : Fin n → Kernel Ω ℝ) [∀ i, IsMarkovKernel (κ i)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hn : 0 < n)
    (hmean : ∀ i, (p i).bind (κ i) = ν) (s u : ℝ) :
    (∫ w, exp (u * field κ ν (w,s)) ∂Measure.pi p) ≤ exp (u^2 / (8*n)) := by
  let X (i : Fin n) (z : Ω) := cdf (κ i z) s
  have hm (i : Fin n) : Measurable (X i) := by
    simpa only [X, cdf_eq_real, measureReal_def, Function.comp_apply] using
      ((Measure.measurable_coe (measurableSet_Iic (a := s))).comp (κ i).measurable).ennreal_toReal
  have hb (i : Fin n) (z : Ω) : X i z ∈ Icc (0 : ℝ) 1 :=
    ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  simpa only [field_centered_sum p κ ν hn hmean] using IntegratedScalar.product_mgf hn p X hm hb u
end RandomMeasureConcentration

namespace CompactRandomMeasures
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal BigOperators
open RandomMeasureConcentration MO433629W1CDF

/-- The Hoeffding tail bound for independent random probability measures on [a,b].
The marginal laws may differ. Each random measure has mean ν. -/
theorem sharp_w1_hoeffding {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (p : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (p i)]
    (κ : Fin n → Kernel Ω ℝ) [∀ i, IsMarkovKernel (κ i)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hmean : ∀ i, (p i).bind (κ i) = ν)
    (a b : ℝ) (hab : a < b)
    (hcompact : ∀ i, ∀ᵐ z ∂p i, ∀ᵐ x ∂κ i z, x ∈ Icc a b)
    (t : ℝ) (ht : 0 ≤ t) :
    (Measure.pi p).real {w | t ≤ w1 ν (empirical κ w)}
      ≤ 2 * exp (-2 * n * t^2 / (b-a)^2) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hν := mean_support (p i₀) (κ i₀) ν (hmean i₀) (Icc a b) measurableSet_Icc (hcompact i₀)
  apply IntegratedConcentration.interval_tail (Measure.pi p) a b hab n hn (field κ ν)
    (measurable_field κ ν hn) (field_bound κ ν) (field_mgf p κ ν hn hmean)
    (fun w => w1 ν (empirical κ w)) _ t ht
  filter_upwards [empirical_support_ae p κ (Icc a b) hcompact] with w hw
  letI := empirical_probability κ hn w
  simpa only [field, abs_sub_comm] using w1_le_integral_abs_cdf_sub ν (empirical κ w) a b hν hw

end CompactRandomMeasures

namespace CompactRandomMeasures
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal BigOperators
open RandomMeasureConcentration MO433629W1CDF

/-- Independent outcomes may be realized on any common probability space:
their joint law is the product of their marginals. -/
theorem sharp_w1_hoeffding_on_space {Θ E : Type*} [MeasurableSpace Θ] [MeasurableSpace E]
    {n : ℕ} (hn : 0 < n) (μ : Measure Θ) [IsProbabilityMeasure μ]
    (Y : Θ → Fin n → E) (hY : Measurable Y)
    (p : Fin n → Measure E) [∀ i, IsProbabilityMeasure (p i)]
    (hjoint : μ.map Y = Measure.pi p)
    (κ : Fin n → Kernel E ℝ) [∀ i, IsMarkovKernel (κ i)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hmean : ∀ i, (p i).bind (κ i) = ν)
    (a b : ℝ) (hab : a < b)
    (hcompact : ∀ i, ∀ᵐ z ∂p i, ∀ᵐ x ∂κ i z, x ∈ Icc a b)
    (t : ℝ) (ht : 0 ≤ t) :
    μ.real {z | t ≤ w1 ν (empirical κ (Y z))}
      ≤ 2 * exp (-2 * n * t^2 / (b-a)^2) := by
  let A : Set (Fin n → E) := {w | t ≤ w1 ν (empirical κ w)}
  have hm := Measure.le_map_apply (μ := μ) hY.aemeasurable A
  rw [hjoint] at hm
  have hpre : μ.real (Y ⁻¹' A) ≤ (Measure.pi p).real A :=
    ENNReal.toReal_mono (measure_ne_top _ _) hm
  exact hpre.trans (sharp_w1_hoeffding hn p κ ν hmean a b hab hcompact t ht)

end CompactRandomMeasures

namespace MO433629Dependent
open MeasureTheory Set MO433629W1CDF
open scoped ENNReal BigOperators

/-- The hidden variable is a fair coin, realized as zero or one on the real line. -/
noncomputable def coin : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

instance : IsProbabilityMeasure coin := by
  refine ⟨?_⟩
  norm_num [coin, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
    ← one_add_one_eq_two, ENNReal.inv_mul_cancel]
  rw [← two_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by simp)

/-- Both reported measures use the same outcome. -/
noncomputable def draw (_ : Fin 2) (x : ℝ) : Measure ℝ := Measure.dirac x

theorem common_mean (i : Fin 2) : coin.bind (draw i) = coin := Measure.bind_dirac

theorem draw_measurable (i : Fin 2) : Measurable (draw i) := Measure.measurable_dirac

theorem endpoints : ∀ᵐ x ∂coin, x = 0 ∨ x = 1 := by
  unfold coin
  apply Measure.ae_smul_measure
  rw [ae_add_measure_iff]
  simp [ae_dirac_eq]

theorem supported (i : Fin 2) : ∀ᵐ x ∂coin, ∀ᵐ z ∂draw i x, z ∈ Icc 0 1 := by
  filter_upwards [endpoints] with x hx
  rcases hx with rfl | rfl <;> simp [draw, ae_dirac_eq]

noncomputable def average (x : ℝ) : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • ∑ i : Fin 2, draw i x

theorem average_eq (x : ℝ) : average x = Measure.dirac x := by
  rw [average, Fin.sum_univ_two]
  change (2 : ℝ≥0∞)⁻¹ • (Measure.dirac x + Measure.dirac x) = _
  rw [← two_smul ℝ≥0∞ (Measure.dirac x), smul_smul, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_smul]

theorem coin_integral (φ : ℝ → ℝ) : (∫ x, φ x ∂coin) = (φ 0 + φ 1)/2 := by
  rw [coin, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp))]
  simp [integral_dirac, smul_eq_mul]
  ring

theorem test_at_endpoint (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) (x : ℝ) (hx : x = 0 ∨ x = 1) :
    |(∫ t, φ t ∂coin) - ∫ t, φ t ∂average x| ≤ 1/2 := by
  rw [coin_integral, average_eq, integral_dirac]
  have h : |φ 0 - φ 1| ≤ 1 := by
    simpa [Real.dist_eq, abs_of_nonpos (show (0:ℝ) - 1 ≤ 0 by norm_num)] using hφ.dist_le_mul (0:ℝ) 1
  rw [abs_le] at h ⊢
  rcases hx with rfl | rfl <;> constructor <;> linarith

theorem distance_at_endpoint (x : ℝ) (hx : x = 0 ∨ x = 1) : w1 coin (average x) = 1/2 := by
  let tests := {z : ℝ | ∃ φ : ℝ → ℝ, LipschitzWith 1 φ ∧
    z = |(∫ t, φ t ∂coin) - ∫ t, φ t ∂average x|}
  have hu : (1/2 : ℝ) ∈ upperBounds tests := by
    intro z hz
    obtain ⟨φ,hφ,rfl⟩ := hz
    exact test_at_endpoint φ hφ x hx
  have hm : (1/2 : ℝ) ∈ tests := by
    refine ⟨id, LipschitzWith.id, ?_⟩
    rw [coin_integral, average_eq, integral_dirac]
    rcases hx with rfl | rfl <;> norm_num
  exact le_antisymm (csSup_le ⟨_,hm⟩ hu) (le_csSup ⟨_,hu⟩ hm)

theorem event_probability :
    coin.real {x | (1/2 : ℝ) ≤ w1 coin (average x)} = 1 := by
  calc
    _ = coin.real Set.univ := by
      apply measureReal_congr
      filter_upwards [endpoints] with x hx
      apply propext
      change ((1/2 : ℝ) ≤ w1 coin (average x)) ↔ True
      simp [distance_at_endpoint x hx]
    _ = 1 := probReal_univ

/-- The proposed right-hand side with n=2, t=1/2, and endpoints 0 and 1 is 2/e. -/
theorem violates_literal_bound :
    2 * Real.exp (-2 * 2 * (1/2 : ℝ)^2 / (1-0)^2) <
      coin.real {x | (1/2 : ℝ) ≤ w1 coin (average x)} := by
  rw [event_probability]
  norm_num
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  linarith [Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)]

end MO433629Dependent

theorem OMA.solution : type_of% @OMA.S_mo_433629.main := by
  intro Ω _ n p _ κ _ ν _ a b t hn hab ht hmean hsupport
  exact CompactRandomMeasures.sharp_w1_hoeffding hn p κ ν hmean a b hab hsupport t ht
