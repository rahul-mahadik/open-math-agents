import OMAStatements.S_mo_446585
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Positivity

/-!
Complete proof for MO446585 against a proposed, not-yet-approved statement.
The theorem uses the original finite-supremum parameter and treats the
log-likelihood integral in the finite or positive-infinite sense.
-/

/-! Scalar estimates. The affine dual integrates using only two linear moments. -/

namespace LogLikelihoodMomentBounds

lemma log_variance_pointwise (p M : ℝ) (hp : 0 < p) (hpM : p ≤ M) (hM : 1 ≤ M) :
    (p - 1) ^ 2 / M ≤ (p - 1) * Real.log p := by
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hM
  by_cases hp1 : 1 ≤ p
  · have hlog := Real.one_sub_inv_le_log_of_pos hp
    have hmul := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hp1)
    have heq : (p - 1) * (1 - p⁻¹) = (p - 1) ^ 2 / p := by
      field_simp [hp.ne']
      <;> ring
    rw [heq] at hmul
    exact (div_le_div_of_nonneg_left (sq_nonneg (p - 1)) hp hpM).trans hmul
  · have hp1' : p ≤ 1 := le_of_not_ge hp1
    have hmul := mul_le_mul_of_nonpos_left (Real.log_le_sub_one_of_pos hp)
      (sub_nonpos.mpr hp1')
    have hdiv : (p - 1) ^ 2 / M ≤ (p - 1) ^ 2 := by
      calc
        _ ≤ (p - 1) ^ 2 / 1 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hM
        _ = _ := div_one _
    calc
      (p - 1) ^ 2 / M ≤ (p - 1) ^ 2 := hdiv
      _ = (p - 1) * (p - 1) := pow_two _
      _ ≤ (p - 1) * Real.log p := hmul

lemma reciprocal_pointwise (p r B N : ℝ) (hp : 0 < p) (hr : 0 < r)
    (hB : 0 < B) (hBp : B * p ≤ r) (hrN : r ≤ N) :
    p * r + B * N * (p ^ 2 / r) ≤ N * p + B * p ^ 2 := by
  have hprod : 0 ≤ p * (N - r) * (r - B * p) :=
    mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hrN)) (sub_nonneg.mpr hBp)
  have hnum : p * r ^ 2 + B * N * p ^ 2 ≤ (N * p + B * p ^ 2) * r := by
    nlinarith [hprod]
  have heq : p * r + B * N * (p ^ 2 / r) = (p * r ^ 2 + B * N * p ^ 2) / r := by
    field_simp [hr.ne']
    <;> ring
  rw [heq]
  exact (div_le_iff₀ hr).mpr hnum

lemma log_tangent (x c : ℝ) (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ Real.log c + x / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hc)
  rw [Real.log_div hx.ne' hc.ne'] at h
  linarith

lemma weighted_log_ratio_tangent (p r M N : ℝ)
    (hp : 0 < p) (hr : 0 < r) (hM : 0 < M) (hN : 0 < N) :
    p * Real.log (p / r) ≤
      p * Real.log (M / N) + (N / M) * (p ^ 2 / r) - p := by
  have h := mul_le_mul_of_nonneg_left
    (log_tangent (p / r) (M / N) (div_pos hp hr) (div_pos hM hN)) hp.le
  have heq : p * (Real.log (M / N) + (p / r) / (M / N) - 1) =
      p * Real.log (M / N) + (N / M) * (p ^ 2 / r) - p := by
    field_simp [hr.ne', hM.ne', hN.ne']
    <;> ring
  rwa [heq] at h

lemma reciprocal_scaled_pointwise (p r B M N : ℝ)
    (hp : 0 < p) (hr : 0 < r) (hB : 0 < B) (hM : 0 < M)
    (hBp : B * p ≤ r) (hrN : r ≤ N) :
    (N / M) * (p ^ 2 / r) ≤ (N * p + B * p ^ 2 - p * r) / (B * M) := by
  have h := reciprocal_pointwise p r B N hp hr hB hBp hrN
  have hsub : B * N * (p ^ 2 / r) ≤ N * p + B * p ^ 2 - p * r := by linarith
  have heq : (N / M) * (p ^ 2 / r) * (B * M) = B * N * (p ^ 2 / r) := by
    field_simp [hr.ne', hM.ne']
    <;> ring
  apply (le_div_iff₀ (mul_pos hB hM)).mpr
  rwa [heq]

/-- A genuine pointwise affine dual, with no integral/Jensen premise. Its
linear correction terms vanish when E p=E(pr)=1 under a probability measure. -/
theorem pointwise_dual (p r B M N : ℝ)
    (hp : 0 < p) (hr : 0 < r) (hpM : p ≤ M) (hM : 1 ≤ M)
    (hB : 0 < B) (hN : 0 < N) (hBp : B * p ≤ r) (hrN : r ≤ N)
    (hrel : N - 1 + B = B * M) :
    Real.log (N / M) +
        (Real.log (N / M) - (1 + B) / (B * M)) * (p - 1) +
          (1 / (B * M)) * (p * r - 1) ≤
      p * Real.log r - Real.log p := by
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have hD := log_variance_pointwise p M hp hpM hM
  have htan := weighted_log_ratio_tangent p r M N hp hr hMpos hN
  have hend := reciprocal_scaled_pointwise p r B M N hp hr hB hMpos hBp hrN
  have hdec : p * Real.log r - Real.log p =
      (p - 1) * Real.log p - p * Real.log (p / r) := by
    rw [Real.log_div hp.ne' hr.ne']
    ring
  have hfirst : (p - 1) ^ 2 / M -
      (p * Real.log (M / N) + (N / M) * (p ^ 2 / r) - p) ≤
      p * Real.log r - Real.log p := by
    rw [hdec]
    exact sub_le_sub hD htan
  have hbound : (p - 1) ^ 2 / M - p * Real.log (M / N) -
      (N * p + B * p ^ 2 - p * r) / (B * M) + p ≤
      p * Real.log r - Real.log p := by
    calc
      _ = (p - 1) ^ 2 / M -
          (p * Real.log (M / N) + (N * p + B * p ^ 2 - p * r) / (B * M) - p) := by ring
      _ ≤ (p - 1) ^ 2 / M -
          (p * Real.log (M / N) + (N / M) * (p ^ 2 / r) - p) :=
        sub_le_sub_left
          (sub_le_sub_right (add_le_add (le_refl (p * Real.log (M / N))) hend) p)
          ((p - 1) ^ 2 / M)
      _ ≤ _ := hfirst
  have hlog : Real.log (M / N) = -Real.log (N / M) := by
    rw [Real.log_div hMpos.ne' hN.ne', Real.log_div hN.ne' hMpos.ne']
    ring
  have halg : (p - 1) ^ 2 / M - p * Real.log (M / N) -
      (N * p + B * p ^ 2 - p * r) / (B * M) + p =
      Real.log (N / M) +
        (Real.log (N / M) - (1 + B) / (B * M)) * (p - 1) +
          (1 / (B * M)) * (p * r - 1) := by
    rw [hlog]
    apply sub_eq_zero.mp
    calc
      _ = (p / (B * M)) * (B * M - (N - 1 + B)) := by
        field_simp [hB.ne', hMpos.ne']
        <;> ring
      _ = 0 := by rw [hrel, sub_self, mul_zero]
  rwa [halg] at hbound

end LogLikelihoodMomentBounds


/-! Integration of the pointwise affine dual. The density model below
discharges every explicit integrability and moment hypothesis. -/
namespace MO446585DualIntegration

open MeasureTheory

variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α) [IsProbabilityMeasure μ]

lemma affine_integrable (p r : α → ℝ) (L lam eta : ℝ)
    (hp : Integrable p μ) (hpr : Integrable (fun x => p x * r x) μ) :
    Integrable (fun x => L + lam * (p x - 1) + eta * (p x * r x - 1)) μ := by
  exact ((integrable_const L).add ((hp.sub (integrable_const 1)).const_mul lam)).add
    ((hpr.sub (integrable_const 1)).const_mul eta)

lemma integral_affine_eq (p r : α → ℝ) (L lam eta : ℝ)
    (hp : Integrable p μ) (hpr : Integrable (fun x => p x * r x) μ)
    (hpmean : ∫ x, p x ∂μ = 1) (hprmean : ∫ x, p x * r x ∂μ = 1) :
    (∫ x, L + lam * (p x - 1) + eta * (p x * r x - 1) ∂μ) = L := by
  have hlam : Integrable (fun x => lam * (p x - 1)) μ :=
    (hp.sub (integrable_const 1)).const_mul lam
  have heta : Integrable (fun x => eta * (p x * r x - 1)) μ :=
    (hpr.sub (integrable_const 1)).const_mul eta
  have hsum : Integrable (fun x => L + lam * (p x - 1)) μ :=
    (integrable_const L).add hlam
  rw [integral_add hsum heta,
    integral_add (integrable_const L) hlam, integral_const_mul, integral_const_mul,
    integral_sub hp (integrable_const 1), integral_sub hpr (integrable_const 1),
    hpmean, hprmean]
  simp

/-- Integrating the scalar dual under the two linear moments
gives the desired finite transformed objective bound. The hypotheses list
every integrability fact that the actual density model must establish. -/
theorem integral_pointwise_dual (p r : α → ℝ) (B M N : ℝ)
    (hB : 0 < B) (hM : 1 ≤ M) (hN : 0 < N) (hrel : N - 1 + B = B * M)
    (hp : Integrable p μ) (hpr : Integrable (fun x => p x * r x) μ)
    (hlogp : Integrable (fun x => Real.log (p x)) μ)
    (hplogr : Integrable (fun x => p x * Real.log (r x)) μ)
    (hpmean : ∫ x, p x ∂μ = 1) (hprmean : ∫ x, p x * r x ∂μ = 1)
    (hp0 : ∀ᵐ x ∂μ, 0 < p x) (hpM : ∀ᵐ x ∂μ, p x ≤ M)
    (hBp : ∀ᵐ x ∂μ, B * p x ≤ r x) (hrN : ∀ᵐ x ∂μ, r x ≤ N) :
    Real.log (N / M) ≤ ∫ x, p x * Real.log (r x) - Real.log (p x) ∂μ := by
  have hleft := affine_integrable μ p r (Real.log (N / M))
    (Real.log (N / M) - (1 + B) / (B * M)) (1 / (B * M)) hp hpr
  have hright : Integrable (fun x => p x * Real.log (r x) - Real.log (p x)) μ :=
    hplogr.sub hlogp
  have hpoint : ∀ᵐ x ∂μ,
      Real.log (N / M) +
        (Real.log (N / M) - (1 + B) / (B * M)) * (p x - 1) +
          (1 / (B * M)) * (p x * r x - 1) ≤
        p x * Real.log (r x) - Real.log (p x) := by
    filter_upwards [hp0, hpM, hBp, hrN] with x hx0 hxM hxBp hxN
    exact LogLikelihoodMomentBounds.pointwise_dual (p x) (r x) B M N
      hx0 ((mul_pos hB hx0).trans_le hxBp) hxM hM hB hN hxBp hxN hrel
  have h := integral_mono_ae hleft hright hpoint
  rwa [integral_affine_eq μ p r (Real.log (N / M))
    (Real.log (N / M) - (1 + B) / (B * M)) (1 / (B * M)) hp hpr hpmean hprmean] at h

end MO446585DualIntegration


/-! Logarithmic bounds and lossless signed-integral assembly. -/

namespace LogLikelihoodIntegrability
open MeasureTheory
open scoped ENNReal

lemma abs_mul_log_le (p M : ℝ) (hp : 0 < p) (hpM : p ≤ M) (hM : 1 ≤ M) :
    |p * Real.log p| ≤ M ^ 2 + 1 := by
  have hM0 : 0 ≤ M := le_trans (by norm_num) hM
  have hlo := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hp) hp.le
  have heq : p * (1 - p⁻¹) = p - 1 := by field_simp [hp.ne']
  rw [heq] at hlo
  have hhi := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hp.le
  have hs : p ^ 2 ≤ M ^ 2 := sq_le_sq₀ hp.le hM0 |>.mpr hpM
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg M]

lemma abs_weighted_log_le (p r B M N : ℝ)
    (hp : 0 < p) (hr : 0 < r) (hpM : p ≤ M) (hM : 1 ≤ M)
    (hB : 0 < B) (hN : 0 < N) (hBp : B * p ≤ r) (hrN : r ≤ N) :
    |p * Real.log r| ≤ M ^ 2 + 1 + M * (|Real.log B| + |Real.log N|) := by
  have hM0 : 0 ≤ M := le_trans (by norm_num) hM
  have hlp := abs_mul_log_le p M hp hpM hM
  have hlo : Real.log B + Real.log p ≤ Real.log r := by
    rw [← Real.log_mul hB.ne' hp.ne']
    exact Real.log_le_log (mul_pos hB hp) hBp
  have hlo' := mul_le_mul_of_nonneg_left hlo hp.le
  have hb : -(M * |Real.log B|) ≤ p * Real.log B := by
    have h1 := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log B)) hp.le
    have h2 := mul_le_mul_of_nonneg_right hpM (abs_nonneg (Real.log B))
    nlinarith
  have hhi := mul_le_mul_of_nonneg_left (Real.log_le_log hr hrN) hp.le
  have hn : p * Real.log N ≤ M * |Real.log N| := by
    exact (mul_le_mul_of_nonneg_left (le_abs_self (Real.log N)) hp.le).trans
      (mul_le_mul_of_nonneg_right hpM (abs_nonneg (Real.log N)))
  have hmb : 0 ≤ M * |Real.log B| := mul_nonneg hM0 (abs_nonneg _)
  have hmn : 0 ≤ M * |Real.log N| := mul_nonneg hM0 (abs_nonneg _)
  rcases abs_le.mp hlp with ⟨hlplo, hlphi⟩
  apply abs_le.mpr
  constructor <;> nlinarith

section FiniteMeasure
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

lemma integrable_density {p : α → ℝ} {M : ℝ} (hp : AEMeasurable p μ)
    (hp0 : ∀ᵐ x ∂μ, 0 ≤ p x) (hpM : ∀ᵐ x ∂μ, p x ≤ M) : Integrable p μ := by
  apply Integrable.of_bound hp.aestronglyMeasurable M
  filter_upwards [hp0, hpM] with x hx0 hxM
  simpa only [Real.norm_eq_abs, abs_of_nonneg hx0] using hxM

lemma integrable_density_mul_log {p : α → ℝ} {M : ℝ}
    (hp : AEMeasurable p μ) (hp0 : ∀ᵐ x ∂μ, 0 < p x)
    (hpM : ∀ᵐ x ∂μ, p x ≤ M) (hM : 1 ≤ M) :
    Integrable (fun x => p x * Real.log (p x)) μ := by
  apply Integrable.of_bound (hp.mul hp.log).aestronglyMeasurable (M ^ 2 + 1)
  filter_upwards [hp0, hpM] with x hx0 hxM
  simpa only [Real.norm_eq_abs, Pi.mul_apply] using abs_mul_log_le (p x) M hx0 hxM hM

lemma integrable_density_mul_log_other {p r : α → ℝ} {B M N : ℝ}
    (hp : AEMeasurable p μ) (hr : AEMeasurable r μ)
    (hp0 : ∀ᵐ x ∂μ, 0 < p x) (hr0 : ∀ᵐ x ∂μ, 0 < r x)
    (hpM : ∀ᵐ x ∂μ, p x ≤ M) (hM : 1 ≤ M)
    (hB : 0 < B) (hN : 0 < N)
    (hBp : ∀ᵐ x ∂μ, B * p x ≤ r x) (hrN : ∀ᵐ x ∂μ, r x ≤ N) :
    Integrable (fun x => p x * Real.log (r x)) μ := by
  apply Integrable.of_bound (hp.mul hr.log).aestronglyMeasurable
    (M ^ 2 + 1 + M * (|Real.log B| + |Real.log N|))
  filter_upwards [hp0, hr0, hpM, hBp, hrN] with x hx0 hy0 hxM hxB hyN
  simpa only [Real.norm_eq_abs, Pi.mul_apply] using
    abs_weighted_log_le (p x) (r x) B M N hx0 hy0 hxM hM hB hN hxB hyN

lemma neg_log_ratio_le (p q M : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hpM : p ≤ M) (hM : 1 ≤ M) :
    -Real.log (q / p) ≤ |Real.log q| + M := by
  have hlp := Real.log_le_sub_one_of_pos hp
  rw [Real.log_div hq.ne' hp.ne']
  have hq' := neg_le_abs (Real.log q)
  linarith

lemma negative_part_lintegral_lt_top {p q : α → ℝ} {M : ℝ}
    (hp0 : ∀ᵐ x ∂μ, 0 < p x) (hq0 : ∀ᵐ x ∂μ, 0 < q x)
    (hpM : ∀ᵐ x ∂μ, p x ≤ M) (hM : 1 ≤ M)
    (hqlog : Integrable (fun x => Real.log (q x)) μ) :
    (∫⁻ x, ENNReal.ofReal (-Real.log (q x / p x)) ∂μ) < ∞ := by
  have hdom : Integrable (fun x => |Real.log (q x)| + M) μ :=
    hqlog.abs.add (integrable_const M)
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (|Real.log (q x)| + M) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hp0, hq0, hpM] with x hx0 hy0 hxM
      exact ENNReal.ofReal_le_ofReal (neg_log_ratio_le (p x) (q x) M hx0 hy0 hxM hM)
    _ ≤ ∫⁻ x, ‖|Real.log (q x)| + M‖ₑ ∂μ :=
      lintegral_ofReal_le_lintegral_enorm _
    _ < ∞ := hdom.hasFiniteIntegral

end FiniteMeasure

lemma ofReal_norm_eq_parts (x : ℝ) :
    ENNReal.ofReal ‖x‖ = ENNReal.ofReal x + ENNReal.ofReal (-x) := by
  by_cases hx : 0 ≤ x
  · simp [Real.norm_eq_abs, abs_of_nonneg hx, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hx)]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    simp [Real.norm_eq_abs, abs_of_nonpos hx', ENNReal.ofReal_eq_zero.mpr hx']

lemma integrable_of_parts_lt_top {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) (hg : AEMeasurable g μ)
    (hpos : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) < ∞)
    (hneg : (∫⁻ x, ENNReal.ofReal (-g x) ∂μ) < ∞) : Integrable g μ := by
  refine ⟨hg.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [ofReal_norm_eq_parts]
  rw [lintegral_add_left' hg.ennreal_ofReal]
  exact ENNReal.add_lt_top.mpr ⟨hpos, hneg⟩

/-- The finite or positive-infinite conclusion uses no convention for an
undefined Bochner integral. -/
theorem finite_or_positive_infinite {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) (L : ℝ) (hg : AEMeasurable g μ)
    (hneg : (∫⁻ x, ENNReal.ofReal (-g x) ∂μ) < ∞)
    (hfinite : Integrable g μ → L ≤ ∫ x, g x ∂μ) :
    (Integrable g μ ∧ L ≤ ∫ x, g x ∂μ) ∨
      ((∫⁻ x, ENNReal.ofReal (g x) ∂μ) = ∞ ∧
        (∫⁻ x, ENNReal.ofReal (-g x) ∂μ) < ∞) := by
  by_cases hgi : Integrable g μ
  · exact Or.inl ⟨hgi, hfinite hgi⟩
  · right
    refine ⟨?_, hneg⟩
    by_contra hpos
    exact hgi (integrable_of_parts_lt_top μ g hg (lt_top_iff_ne_top.mpr hpos) hneg)

/-- A lossless extended-real lower bound: the negative part is finite, and
the positive/negative lintegrals encode the finite or positive-infinite value.
The finite case is supplied by an ordinary integral inequality. -/
theorem signed_lintegral_lower_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) (L : ℝ) (hg : AEMeasurable g μ)
    (hL : L ≤ 0) (hneg : (∫⁻ x, ENNReal.ofReal (-g x) ∂μ) < ∞)
    (hfinite : Integrable g μ → L ≤ ∫ x, g x ∂μ) :
    (∫⁻ x, ENNReal.ofReal (-g x) ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (g x) ∂μ) + ENNReal.ofReal (-L) := by
  by_cases hpos : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) = ∞
  · simp only [hpos, top_add, le_top]
  have hfi : Integrable g μ :=
    integrable_of_parts_lt_top μ g hg (lt_top_iff_ne_top.mpr hpos) hneg
  have hi := hfinite hfi
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfi] at hi
  have hsum : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) + ENNReal.ofReal (-L) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hpos, ENNReal.ofReal_ne_top⟩
  apply (ENNReal.toReal_le_toReal (ne_of_lt hneg) hsum).mp
  rw [ENNReal.toReal_add hpos ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (neg_nonneg.mpr hL)]
  linarith

end LogLikelihoodIntegrability


/-! Density-model definitions for the finite-real MO446585 claim. -/
namespace LogLikelihoodDensityModel
open MeasureTheory Set

noncomputable def unit : Measure ℝ := volume.restrict (Icc 0 1)

noncomputable def cumulative (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Icc 0 x, p t

noncomputable def densityMeasure (p : ℝ → ℝ) : Measure ℝ :=
  unit.withDensity (fun x => ENNReal.ofReal (p x))

end LogLikelihoodDensityModel


namespace MO446585DensityCDF
open MeasureTheory Set LogLikelihoodDensityModel

/-- A real Bochner integral equal to one already implies integrability. -/
lemma integrable_of_mass_one {p : ℝ → ℝ}
    (hmass : (∫ x, p x ∂unit) = 1) : Integrable p unit := by
  apply Integrable.of_integral_ne_zero
  rw [hmass]
  exact one_ne_zero

lemma unit_isProbabilityMeasure : IsProbabilityMeasure unit := by
  constructor
  simp [unit]

lemma densityMeasure_absolutelyContinuous (p : ℝ → ℝ) :
    densityMeasure p ≪ unit := by
  exact withDensity_absolutelyContinuous unit (fun x => ENNReal.ofReal (p x))

/-- Strict ae positivity makes the base and density measures equivalent.
Only ae measurability is used, with no Borel-representative restriction. -/
lemma unit_absolutelyContinuous_densityMeasure {p : ℝ → ℝ}
    (hp : AEMeasurable p unit) (hpos : ∀ᵐ x ∂unit, 0 < p x) :
    unit ≪ densityMeasure p := by
  change unit ≪ unit.withDensity (fun x => ENNReal.ofReal (p x))
  exact withDensity_absolutelyContinuous' hp.ennreal_ofReal
    (hpos.mono fun _ hx => ENNReal.ofReal_ne_zero_iff.mpr hx)

lemma densityMeasure_nullSingletonClass (p : ℝ → ℝ) :
    NullSingletonClass (densityMeasure p) := by
  unfold densityMeasure unit
  infer_instance

/-- No integrability hypothesis is hidden: it follows from the mass equation. -/
lemma densityMeasure_isProbabilityMeasure {p : ℝ → ℝ}
    (hnonneg : ∀ᵐ x ∂unit, 0 ≤ p x)
    (hmass : (∫ x, p x ∂unit) = 1) :
    IsProbabilityMeasure (densityMeasure p) := by
  have hp : Integrable p unit := integrable_of_mass_one hmass
  constructor
  change (unit.withDensity (fun x => ENNReal.ofReal (p x))) univ = 1
  calc
    _ = ∫⁻ x, ENNReal.ofReal (p x) ∂unit := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    _ = ENNReal.ofReal (∫ x, p x ∂unit) :=
      (ofReal_integral_eq_lintegral_ofReal hp hnonneg).symm
    _ = 1 := by rw [hmass]; simp

lemma unit_restrict_Iic_eq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    unit.restrict (Iic x) = volume.restrict (Icc 0 x) := by
  change (volume.restrict (Icc (0 : ℝ) 1)).restrict (Iic x) =
    volume.restrict (Icc 0 x)
  have hset : Iic x ∩ Icc (0 : ℝ) 1 = Icc 0 x := by
    ext t
    constructor
    · rintro ⟨htx, ht⟩
      exact ⟨ht.1, htx⟩
    · rintro ⟨ht0, htx⟩
      exact ⟨htx, ht0, le_trans htx hx.2⟩
  rw [Measure.restrict_restrict measurableSet_Iic, hset]

/-- The actual distribution CDF agrees with the source's cumulative integral. -/
lemma cdf_densityMeasure_eq_cumulative {p : ℝ → ℝ}
    (hnonneg : ∀ᵐ x ∂unit, 0 ≤ p x)
    (hmass : (∫ x, p x ∂unit) = 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ProbabilityTheory.cdf (densityMeasure p) x = cumulative p x := by
  letI : IsProbabilityMeasure (densityMeasure p) :=
    densityMeasure_isProbabilityMeasure hnonneg hmass
  have hp : Integrable p unit := integrable_of_mass_one hmass
  have hpr : Integrable p (unit.restrict (Iic x)) := hp.restrict
  have hnn : ∀ᵐ t ∂unit.restrict (Iic x), 0 ≤ p t :=
    ae_restrict_of_ae hnonneg
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, densityMeasure,
    withDensity_apply _ measurableSet_Iic]
  calc
    _ = ∫ t in Iic x, p t ∂unit :=
      (integral_eq_lintegral_of_nonneg_ae hnn hpr.aestronglyMeasurable).symm
    _ = cumulative p x := by
      rw [unit_restrict_Iic_eq x hx]
      rfl

lemma cdf_densityMeasure_ae_eq_cumulative {p : ℝ → ℝ}
    (hnonneg : ∀ᵐ x ∂unit, 0 ≤ p x)
    (hmass : (∫ x, p x ∂unit) = 1) :
    (fun x => ProbabilityTheory.cdf (densityMeasure p) x) =ᵐ[unit] cumulative p := by
  change ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
    ProbabilityTheory.cdf (densityMeasure p) x = cumulative p x
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact cdf_densityMeasure_eq_cumulative hnonneg hmass hx

end MO446585DensityCDF


namespace MO446585DensityCDF
open MeasureTheory Set LogLikelihoodDensityModel

lemma integral_densityMeasure_eq (p : ℝ → ℝ)
    (hp : AEMeasurable p unit) (hpnonneg : ∀ᵐ x ∂unit, 0 ≤ p x)
    (g : ℝ → ℝ) :
    (∫ x, g x ∂densityMeasure p) = ∫ x, p x * g x ∂unit := by
  have htop : ∀ᵐ x ∂unit, ENNReal.ofReal (p x) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hconv :
      (fun x => (ENNReal.ofReal (p x)).toReal • g x) =ᵐ[unit]
        (fun x => p x * g x) :=
    hpnonneg.mono fun _ hx => by
      simp only [ENNReal.toReal_ofReal hx, smul_eq_mul]
  calc
    (∫ x, g x ∂densityMeasure p) =
        ∫ x, (ENNReal.ofReal (p x)).toReal • g x ∂unit :=
      integral_withDensity_eq_integral_toReal_smul₀ hp.ennreal_ofReal htop g
    _ = ∫ x, p x * g x ∂unit := integral_congr_ae hconv

lemma integrable_densityMeasure_iff (p : ℝ → ℝ)
    (hp : AEMeasurable p unit) (hpnonneg : ∀ᵐ x ∂unit, 0 ≤ p x)
    (g : ℝ → ℝ) :
    Integrable g (densityMeasure p) ↔
      Integrable (fun x => p x * g x) unit := by
  have htop : ∀ᵐ x ∂unit, ENNReal.ofReal (p x) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hconv :
      (fun x => (ENNReal.ofReal (p x)).toReal • g x) =ᵐ[unit]
        (fun x => p x * g x) :=
    hpnonneg.mono fun _ hx => by
      simp only [ENNReal.toReal_ofReal hx, smul_eq_mul]
  change Integrable g (unit.withDensity (fun x => ENNReal.ofReal (p x))) ↔
    Integrable (fun x => p x * g x) unit
  exact (integrable_withDensity_iff_integrable_smul₀' hp.ennreal_ofReal htop).trans
    (integrable_congr hconv)

end MO446585DensityCDF


/-! Probability integral transform. An atomless probability measure
supplies every CDF hypothesis in the final theorem. -/
namespace MO446585CDFTransport

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

lemma continuous_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : Continuous (cdf μ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim.mpr
  rw [(cdf μ).rightLim_eq x]
  have hzero : (cdf μ).measure {x} = 0 := by
    rw [measure_cdf μ]
    simp
  rw [(cdf μ).measure_singleton x, ENNReal.ofReal_eq_zero] at hzero
  have hle : Function.leftLim (cdf μ) x ≤ cdf μ x :=
    (cdf μ).mono.leftLim_le le_rfl
  linarith

lemma uniform_unit_Iic (t : ℝ) :
    (volume.restrict (Icc (0 : ℝ) 1)) (Iic t) = ENNReal.ofReal (min 1 t) := by
  have heq : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 (min 1 t) := by
    ext x
    constructor
    · rintro ⟨hxt, hx0, hx1⟩
      exact ⟨hx0, le_min hx1 hxt⟩
    · rintro ⟨hx0, hx⟩
      exact ⟨(le_min_iff.mp hx).2, hx0, (le_min_iff.mp hx).1⟩
  rw [Measure.restrict_apply measurableSet_Iic, heq, Real.volume_Icc]
  simp only [sub_zero]

/-- A nonempty bounded sublevel set of a continuous monotone function has a
right endpoint. Its value is the requested level when a larger value exists. -/
lemma sublevel_Iic (f : ℝ → ℝ) (hcont : Continuous f) (hmono : Monotone f)
    (t : ℝ) (hupper : ∃ u, t < f u)
    (hne : (f ⁻¹' Iic t).Nonempty) :
    ∃ z, f z = t ∧ f ⁻¹' Iic t = Iic z := by
  classical
  obtain ⟨u, hu⟩ := hupper
  let A : Set ℝ := f ⁻¹' Iic t
  have hclosed : IsClosed A := isClosed_Iic.preimage hcont
  have hbound : ∀ x ∈ A, x ≤ u := by
    intro x hx
    by_contra hxu
    have hux : u ≤ x := (lt_of_not_ge hxu).le
    have hfx : f x ≤ t := hx
    exact (not_lt_of_ge ((hmono hux).trans hfx)) hu
  have hbounded : BddAbove A := ⟨u, hbound⟩
  let z : ℝ := sSup A
  have hzA : z ∈ A := hclosed.csSup_mem hne hbounded
  have hzu : z ≤ u := csSup_le hne hbound
  have hzt : f z ≤ t := hzA
  obtain ⟨w, hw, hwt⟩ :=
    intermediate_value_Icc hzu hcont.continuousOn ⟨hzt, hu.le⟩
  have hwA : w ∈ A := hwt.le
  have hwz : w ≤ z := le_csSup hbounded hwA
  have hw_eq : w = z := le_antisymm hwz hw.1
  have hzeq : f z = t := by rw [← hw_eq]; exact hwt
  refine ⟨z, hzeq, ?_⟩
  ext x
  constructor
  · intro hx
    exact le_csSup hbounded hx
  · intro hx
    exact (hmono hx).trans hzeq.le

/-- Generic CDF characterization proof, avoiding any regularity assumption
on a density or on its pointwise derivative. -/
theorem map_eq_uniform_of_continuous_cdf
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hcont : Continuous f) (hmono : Monotone f)
    (hone : ∀ x, f x ≤ 1)
    (hbot : Tendsto f atBot (𝓝 0)) (htop : Tendsto f atTop (𝓝 1))
    (hcdf : ∀ x, μ (Iic x) = ENNReal.ofReal (f x)) :
    μ.map f = volume.restrict (Icc (0 : ℝ) 1) := by
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hcont.measurable measurableSet_Iic, uniform_unit_Iic]
  by_cases ht1 : 1 ≤ t
  · have hpre : f ⁻¹' Iic t = univ := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (hone x).trans ht1
    rw [hpre, measure_univ, min_eq_left ht1]
    simp
  · have ht : t < 1 := lt_of_not_ge ht1
    by_cases hne : (f ⁻¹' Iic t).Nonempty
    · have hu : ∃ u, t < f u :=
        (htop.eventually (eventually_gt_nhds ht)).exists
      obtain ⟨z, hz, hpre⟩ := sublevel_Iic f hcont hmono t hu hne
      rw [hpre, hcdf z, hz, min_eq_right ht.le]
    · have ht0 : t ≤ 0 := by
        by_contra ht0
        have hpos : 0 < t := lt_of_not_ge ht0
        obtain ⟨x, hx⟩ : ∃ x, f x < t :=
          (hbot.eventually (eventually_lt_nhds hpos)).exists
        exact hne ⟨x, hx.le⟩
      have hpre : f ⁻¹' Iic t = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hpre, measure_empty, min_eq_right ht.le, ENNReal.ofReal_eq_zero.mpr ht0]

/-- Actual probability integral transform for every atomless real probability
measure. No CDF continuity, inverse, or transport identity remains assumed. -/
theorem map_cdf_eq_uniform (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    μ.map (cdf μ) = volume.restrict (Icc (0 : ℝ) 1) := by
  exact map_eq_uniform_of_continuous_cdf μ (cdf μ) (continuous_cdf μ)
    (monotone_cdf μ) (cdf_le_one μ) (tendsto_cdf_atBot μ) (tendsto_cdf_atTop μ)
    (fun x => (ofReal_cdf μ x).symm)

theorem measurePreserving_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    MeasurePreserving (cdf μ) μ (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨(monotone_cdf μ).measurable, map_cdf_eq_uniform μ⟩

end MO446585CDFTransport


/-! Density-model assembly. Every analytic input is derived from the
density hypotheses. -/
namespace MO446585DensityInequality
open MeasureTheory ProbabilityTheory Set LogLikelihoodDensityModel
open scoped ENNReal

lemma pullback_data (p q : ℝ → ℝ) (B M N : ℝ)
    (hp : AEMeasurable p unit) (hq : AEMeasurable q unit)
    (hp0 : ∀ᵐ x ∂unit, 0 < p x)
    (hpmass : (∫ x, p x ∂unit) = 1) (hqmass : (∫ x, q x ∂unit) = 1)
    (hpM : ∀ᵐ x ∂unit, p x ≤ M) (hqN : ∀ᵐ x ∂unit, q x ≤ N)
    (hM : 1 ≤ M) (hB : 0 < B) (hN : 0 < N)
    (hBp : ∀ᵐ x ∂unit, B * p x ≤ q (cumulative p x)) :
    let r := fun x => q (cdf (densityMeasure p) x)
    AEMeasurable r unit ∧ (∀ᵐ x ∂unit, B * p x ≤ r x) ∧
      (∀ᵐ x ∂unit, r x ≤ N) ∧
      Integrable (fun x => p x * r x) unit ∧ (∫ x, p x * r x ∂unit) = 1 ∧
      Integrable (fun x => p x * Real.log (r x)) unit ∧
      Integrable (fun x => Real.log (q x)) unit ∧
      (∫ x, p x * Real.log (r x) ∂unit) = ∫ x, Real.log (q x) ∂unit := by
  letI : IsProbabilityMeasure unit := MO446585DensityCDF.unit_isProbabilityMeasure
  let μ := densityMeasure p
  have hpnn : ∀ᵐ x ∂unit, 0 ≤ p x := hp0.mono fun _ hx => hx.le
  letI : IsProbabilityMeasure μ := MO446585DensityCDF.densityMeasure_isProbabilityMeasure hpnn hpmass
  letI : NullSingletonClass μ := MO446585DensityCDF.densityMeasure_nullSingletonClass p
  have hac : unit ≪ μ := MO446585DensityCDF.unit_absolutelyContinuous_densityMeasure hp hp0
  have hmap : μ.map (cdf μ) = unit := MO446585CDFTransport.map_cdf_eq_uniform μ
  have hcdf : Measurable (cdf μ) := (monotone_cdf μ).measurable
  have hqmap : AEMeasurable q (μ.map (cdf μ)) := by rw [hmap]; exact hq
  let r := fun x => q (cdf μ x)
  have hrμ : AEMeasurable r μ := hqmap.comp_measurable hcdf
  have hr : AEMeasurable r unit := hrμ.mono_ac hac
  have hratio : ∀ᵐ x ∂unit, B * p x ≤ r x := by
    filter_upwards [hBp, MO446585DensityCDF.cdf_densityMeasure_ae_eq_cumulative hpnn hpmass]
      with x hx heq
    simpa only [r, μ, heq] using hx
  have hrN : ∀ᵐ x ∂unit, r x ≤ N := by
    have hqNmap : ∀ᵐ y ∂μ.map (cdf μ), q y ≤ N := by rw [hmap]; exact hqN
    exact hac.ae_le (ae_of_ae_map hcdf.aemeasurable hqNmap)
  have hr0 : ∀ᵐ x ∂unit, 0 < r x := by
    filter_upwards [hp0, hratio] with x hx hy
    exact lt_of_lt_of_le (mul_pos hB hx) hy
  have hqint : Integrable q (μ.map (cdf μ)) := by
    rw [hmap]
    exact MO446585DensityCDF.integrable_of_mass_one hqmass
  have hrintμ : Integrable r μ := hqint.comp_measurable hcdf
  have hprint : Integrable (fun x => p x * r x) unit :=
    (MO446585DensityCDF.integrable_densityMeasure_iff p hp hpnn r).mp hrintμ
  have hprmass : (∫ x, p x * r x ∂unit) = 1 := by
    rw [← MO446585DensityCDF.integral_densityMeasure_eq p hp hpnn r]
    have heq := integral_map hcdf.aemeasurable hqmap.aestronglyMeasurable
    rw [hmap] at heq
    exact heq.symm.trans hqmass
  have hplogr : Integrable (fun x => p x * Real.log (r x)) unit :=
    LogLikelihoodIntegrability.integrable_density_mul_log_other
      hp hr hp0 hr0 hpM hM hB hN hratio hrN
  have hlogrμ : Integrable (fun x => Real.log (r x)) μ :=
    (MO446585DensityCDF.integrable_densityMeasure_iff p hp hpnn
      (fun x => Real.log (r x))).mpr hplogr
  have hqlogmap : AEStronglyMeasurable (fun x => Real.log (q x)) (μ.map (cdf μ)) :=
    hqmap.log.aestronglyMeasurable
  have hlogq : Integrable (fun x => Real.log (q x)) unit := by
    rw [← hmap]
    exact (integrable_map_measure hqlogmap hcdf.aemeasurable).mpr hlogrμ
  refine ⟨hr, hratio, hrN, hprint, hprmass, hplogr, hlogq, ?_⟩
  rw [← MO446585DensityCDF.integral_densityMeasure_eq p hp hpnn]
  have heq := integral_map hcdf.aemeasurable hqlogmap
  rw [hmap] at heq
  exact heq.symm

/-- Complete source-model inequality in the finite or positive-infinite
sense. The source's p_max/q_max expression instantiates M and N. -/
theorem density_inequality (p q : ℝ → ℝ) (B M N : ℝ)
    (hp : AEMeasurable p unit) (hq : AEMeasurable q unit)
    (hp0 : ∀ᵐ x ∂unit, 0 < p x) (hq0 : ∀ᵐ x ∂unit, 0 < q x)
    (hpmass : (∫ x, p x ∂unit) = 1) (hqmass : (∫ x, q x ∂unit) = 1)
    (hpM : ∀ᵐ x ∂unit, p x ≤ M) (hqN : ∀ᵐ x ∂unit, q x ≤ N)
    (hM : 1 ≤ M) (hB : 0 < B) (hN : 0 < N)
    (hrel : N - 1 + B = B * M)
    (hBp : ∀ᵐ x ∂unit, B * p x ≤ q (cumulative p x)) :
    (Integrable (fun x => Real.log (q x / p x)) unit ∧
      Real.log (N / M) ≤ ∫ x, Real.log (q x / p x) ∂unit) ∨
      ((∫⁻ x, ENNReal.ofReal (Real.log (q x / p x)) ∂unit) = ∞ ∧
        (∫⁻ x, ENNReal.ofReal (-Real.log (q x / p x)) ∂unit) < ∞) := by
  letI : IsProbabilityMeasure unit := MO446585DensityCDF.unit_isProbabilityMeasure
  let r := fun x => q (cdf (densityMeasure p) x)
  obtain ⟨hr, hratio, hrN, hpr, hprmean, hplogr, hlogq, hmeanlog⟩ :=
    pullback_data p q B M N hp hq hp0 hpmass hqmass hpM hqN hM hB hN hBp
  have hneg := LogLikelihoodIntegrability.negative_part_lintegral_lt_top
    hp0 hq0 hpM hM hlogq
  apply LogLikelihoodIntegrability.finite_or_positive_infinite unit
    (fun x => Real.log (q x / p x)) (Real.log (N / M)) (hq.div hp).log hneg
  intro hg
  have heq : (fun x => Real.log (q x) - Real.log (q x / p x)) =ᵐ[unit]
      (fun x => Real.log (p x)) := by
    filter_upwards [hp0, hq0] with x hx hy
    rw [Real.log_div hy.ne' hx.ne']
    ring
  have hlogp : Integrable (fun x => Real.log (p x)) unit := (hlogq.sub hg).congr heq
  have hpint : Integrable p unit := MO446585DensityCDF.integrable_of_mass_one hpmass
  have hdual := MO446585DualIntegration.integral_pointwise_dual unit p r B M N
    hB hM hN hrel hpint hpr hlogp hplogr hpmass hprmean hp0 hpM hratio hrN
  have hg_eq : (fun x => Real.log (q x / p x)) =ᵐ[unit]
      (fun x => Real.log (q x) - Real.log (p x)) := by
    filter_upwards [hp0, hq0] with x hx hy
    exact Real.log_div hy.ne' hx.ne'
  rw [integral_congr_ae hg_eq, integral_sub hlogq hlogp]
  rw [integral_sub hplogr hlogp, hmeanlog] at hdual
  exact hdual

/-- Parameterized finite-bound form of the source inequality. In the source,
a=max(b*(sup p-1),(sup q-1)/b), which gives exactly these two bounds. -/
theorem parameterized_density_inequality (p q : ℝ → ℝ) (a b : ℝ)
    (hp : AEMeasurable p unit) (hq : AEMeasurable q unit)
    (hp0 : ∀ᵐ x ∂unit, 0 < p x) (hq0 : ∀ᵐ x ∂unit, 0 < q x)
    (hpmass : (∫ x, p x ∂unit) = 1) (hqmass : (∫ x, q x ∂unit) = 1)
    (ha : 0 ≤ a) (hb : 0 < b) (hb1 : b ≤ 1)
    (hpM : ∀ᵐ x ∂unit, p x ≤ 1 + a / b)
    (hqN : ∀ᵐ x ∂unit, q x ≤ 1 + a * b)
    (hBp : ∀ᵐ x ∂unit, b ^ 2 * p x ≤ q (cumulative p x)) :
    (Integrable (fun x => Real.log (q x / p x)) unit ∧
      Real.log ((1 + a * b) / (1 + a / b)) ≤
        ∫ x, Real.log (q x / p x) ∂unit) ∨
      ((∫⁻ x, ENNReal.ofReal (Real.log (q x / p x)) ∂unit) = ∞ ∧
        (∫⁻ x, ENNReal.ofReal (-Real.log (q x / p x)) ∂unit) < ∞) := by
  have hM : 1 ≤ 1 + a / b := le_add_of_nonneg_right (div_nonneg ha hb.le)
  have hN : 0 < 1 + a * b := by positivity
  have hrel : (1 + a * b) - 1 + b ^ 2 = b ^ 2 * (1 + a / b) := by
    field_simp [hb.ne'] <;> ring
  exact density_inequality p q (b ^ 2) (1 + a / b) (1 + a * b)
    hp hq hp0 hq0 hpmass hqmass hpM hqN hM (sq_pos_of_pos hb) hN hrel hBp

lemma ae_mem_unit_interior : ∀ᵐ x ∂unit, x ∈ Ioo (0 : ℝ) 1 := by
  have heq : (volume.restrict (Ioo (0 : ℝ) 1)) = unit :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [← heq]
  exact ae_restrict_mem measurableSet_Ioo

/-- Pointwise density hypotheses as in the original question. Endpoints do
not affect the integral; the ratio assumption is therefore needed only on
the open interval where the source requires strict positivity. -/
theorem original_pointwise_inequality (p q : ℝ → ℝ) (a b : ℝ)
    (hp : AEMeasurable p unit) (hq : AEMeasurable q unit)
    (hp0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < p x)
    (hq0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < q x)
    (hpmass : (∫ x, p x ∂unit) = 1) (hqmass : (∫ x, q x ∂unit) = 1)
    (ha : 0 ≤ a) (hb : 0 < b) (hb1 : b ≤ 1)
    (hpM : ∀ x ∈ Icc (0 : ℝ) 1, p x ≤ 1 + a / b)
    (hqN : ∀ x ∈ Icc (0 : ℝ) 1, q x ≤ 1 + a * b)
    (hBp : ∀ x ∈ Ioo (0 : ℝ) 1, b ^ 2 ≤ q (cumulative p x) / p x) :
    (Integrable (fun x => Real.log (q x / p x)) unit ∧
      Real.log ((1 + a * b) / (1 + a / b)) ≤
        ∫ x, Real.log (q x / p x) ∂unit) ∨
      ((∫⁻ x, ENNReal.ofReal (Real.log (q x / p x)) ∂unit) = ∞ ∧
        (∫⁻ x, ENNReal.ofReal (-Real.log (q x / p x)) ∂unit) < ∞) := by
  apply parameterized_density_inequality p q a b hp hq
    (ae_mem_unit_interior.mono fun x hx => hp0 x hx)
    (ae_mem_unit_interior.mono fun x hx => hq0 x hx)
    hpmass hqmass ha hb hb1
  · exact (ae_restrict_mem measurableSet_Icc).mono fun x hx => hpM x hx
  · exact (ae_restrict_mem measurableSet_Icc).mono fun x hx => hqN x hx
  · filter_upwards [ae_mem_unit_interior] with x hx
    exact (le_div_iff₀ (hp0 x hx)).mp (hBp x hx)

end MO446585DensityInequality


/-! Literal finite-supremum specialization. -/
namespace MO446585DensityInequality
open MeasureTheory Set LogLikelihoodDensityModel
open scoped ENNReal

/-- The original supremum-defined parameter is derived rather than supplied.
BddAbove expresses precisely the source's finite-real supremum regime. -/
theorem original_supremum_inequality (p q : ℝ → ℝ) (b : ℝ)
    (hp : AEMeasurable p unit) (hq : AEMeasurable q unit)
    (hp0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < p x)
    (hq0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < q x)
    (hpmass : (∫ x, p x ∂unit) = 1) (hqmass : (∫ x, q x ∂unit) = 1)
    (hpbdd : BddAbove (p '' Icc (0 : ℝ) 1))
    (hqbdd : BddAbove (q '' Icc (0 : ℝ) 1))
    (hb : 0 < b) (hb1 : b ≤ 1)
    (hBp : ∀ x ∈ Ioo (0 : ℝ) 1, b ^ 2 ≤ q (cumulative p x) / p x) :
    let a := max (b * (sSup (p '' Icc (0 : ℝ) 1) - 1))
      ((sSup (q '' Icc (0 : ℝ) 1) - 1) / b)
    (Integrable (fun x => Real.log (q x / p x)) unit ∧
      Real.log ((1 + a * b) / (1 + a / b)) ≤
        ∫ x, Real.log (q x / p x) ∂unit) ∨
      ((∫⁻ x, ENNReal.ofReal (Real.log (q x / p x)) ∂unit) = ∞ ∧
        (∫⁻ x, ENNReal.ofReal (-Real.log (q x / p x)) ∂unit) < ∞) := by
  letI : IsProbabilityMeasure unit := MO446585DensityCDF.unit_isProbabilityMeasure
  let P := sSup (p '' Icc (0 : ℝ) 1)
  let Q := sSup (q '' Icc (0 : ℝ) 1)
  let a := max (b * (P - 1)) ((Q - 1) / b)
  have hpP : ∀ x ∈ Icc (0 : ℝ) 1, p x ≤ P := by
    intro x hx
    exact le_csSup hpbdd ⟨x, hx, rfl⟩
  have hqQ : ∀ x ∈ Icc (0 : ℝ) 1, q x ≤ Q := by
    intro x hx
    exact le_csSup hqbdd ⟨x, hx, rfl⟩
  have hP : 1 ≤ P := by
    have hle : ∀ᵐ x ∂unit, p x ≤ P :=
      (ae_restrict_mem measurableSet_Icc).mono fun x hx => hpP x hx
    have h := integral_mono_ae (MO446585DensityCDF.integrable_of_mass_one hpmass)
      (integrable_const P) hle
    simpa [hpmass] using h
  have ha : 0 ≤ a :=
    (mul_nonneg hb.le (sub_nonneg.mpr hP)).trans (le_max_left _ _)
  have hpbound : ∀ x ∈ Icc (0 : ℝ) 1, p x ≤ 1 + a / b := by
    intro x hx
    have hleft : (P - 1) * b ≤ a := by
      simpa only [a, mul_comm] using le_max_left (b * (P - 1)) ((Q - 1) / b)
    have hdiv : P - 1 ≤ a / b := (le_div_iff₀ hb).mpr hleft
    linarith [hpP x hx]
  have hqbound : ∀ x ∈ Icc (0 : ℝ) 1, q x ≤ 1 + a * b := by
    intro x hx
    have hright : (Q - 1) / b ≤ a := le_max_right _ _
    have hmul : Q - 1 ≤ a * b := (div_le_iff₀ hb).mp hright
    linarith [hqQ x hx]
  exact original_pointwise_inequality p q a b hp hq hp0 hq0 hpmass hqmass
    ha hb hb1 hpbound hqbound hBp

end MO446585DensityInequality


theorem OMA.solution : type_of% @OMA.S_mo_446585.main := by
  intro p q b hp hq hp0 hq0 hpmass hqmass hpbdd hqbdd hb hb1 hBp
  exact MO446585DensityInequality.original_supremum_inequality p q b
    hp hq hp0 hq0 hpmass hqmass hpbdd hqbdd hb hb1 hBp
