/-
Complete exact-type counterexample to the affirmative MathOverflow 505921 claim.
Source: https://mathoverflow.net/questions/505921
The exact proposed statement is PR22108 of lefttosolve2/open-math-agents.

The fixed pair gY=gZ=1 fails to stochastically dominate every positive-
parameter single Gaussian after the specified tanh transformations. The
complete theorem below disproves exactly the proposed quantified statement.
Its full mathematical source body is copied unchanged. OMA.disproof uses
the imported statement only for its type and applies disproof_original.

PR22108 is unmerged: these checks validate a proposed-statement adapter,
not acceptance of an approved or registered upstream target. See the adapter
audit metadata for pins, source hashes and actual validation receipts.
-/

import OMAStatements.S_mo_505921

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Private exact-law helpers for MathOverflow 505921.
The symmetry calculation is standard in the theory of symmetric likelihood densities.
No stochastic-order conclusion is assumed here. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TanhGaussianNishimori

lemma measurable_tanh : Measurable Real.tanh := by
  change Measurable (fun x : ℝ => Real.tanh x)
  simp_rw [Real.tanh_eq]
  fun_prop

lemma measurable_ratio : Measurable (fun t : ℝ => (1 - t) / (1 + t)) :=
  (measurable_const.sub measurable_id).div (measurable_const.add measurable_id)

lemma ratio_tanh (x : ℝ) :
    (1 - Real.tanh x) / (1 + Real.tanh x) = Real.exp (-2 * x) := by
  have hp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have hm : Real.exp (-x) ≠ 0 := (Real.exp_pos (-x)).ne'
  have hs : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  calc
    (1 - Real.tanh x) / (1 + Real.tanh x) = Real.exp (-x) / Real.exp x := by
      rw [Real.tanh_eq]
      field_simp
      ring
    _ = Real.exp (-x - x) := (Real.exp_sub _ _).symm
    _ = Real.exp (-2 * x) := by congr 1; ring

lemma ratio_product_tanh (y z : ℝ) :
    (1 - Real.tanh y * Real.tanh z) / (1 + Real.tanh y * Real.tanh z) =
      (Real.exp (-2 * y) + Real.exp (-2 * z)) /
        (1 + Real.exp (-2 * y) * Real.exp (-2 * z)) := by
  apply (eq_div_iff (by positivity :
    1 + Real.exp (-2 * y) * Real.exp (-2 * z) ≠ 0)).mpr
  rw [← ratio_tanh y, ← ratio_tanh z]
  have hy : 1 + Real.tanh y ≠ 0 := by linarith [Real.neg_one_lt_tanh y]
  have hz : 1 + Real.tanh z ≠ 0 := by linarith [Real.neg_one_lt_tanh z]
  have hyp : 1 + Real.tanh y * Real.tanh z ≠ 0 := by
    have h : |Real.tanh y * Real.tanh z| < 1 := by
      rw [abs_mul]
      calc
        |Real.tanh y| * |Real.tanh z| ≤ |Real.tanh y| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_tanh_lt_one z).le (abs_nonneg _)
        _ < 1 := by simpa using Real.abs_tanh_lt_one y
    linarith [(abs_lt.mp h).1]
  field_simp
  ring

lemma gaussian_density_reflection (g : ℝ≥0) (hg : 0 < g) (x : ℝ) :
    gaussianPDFReal g g (-x) = Real.exp (-2 * x) * gaussianPDFReal g g x := by
  have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [gaussianPDFReal, gaussianPDFReal, mul_left_comm, ← Real.exp_add]
  congr 1
  congr 1
  field_simp
  ring

lemma gaussian_integral_reflection (g : ℝ≥0) (hg : 0 < g) (f : ℝ → ℝ) :
    (∫ x, Real.exp (-2 * x) * f x ∂gaussianReal g g) =
      ∫ x, f (-x) ∂gaussianReal g g := by
  rw [integral_gaussianReal_eq_integral_smul hg.ne',
    integral_gaussianReal_eq_integral_smul hg.ne']
  simp only [smul_eq_mul]
  calc
    (∫ x, gaussianPDFReal g g x * (Real.exp (-2 * x) * f x)) =
        ∫ x, gaussianPDFReal g g (-x) * f x := by
      congr 1
      funext x
      rw [gaussian_density_reflection g hg]
      ring
    _ = ∫ x, gaussianPDFReal g g x * f (-x) := by
      simpa only [neg_neg] using
        (integral_neg_eq_self (fun x => gaussianPDFReal g g x * f (-x)) volume)

lemma integral_exp_neg_two (g : ℝ≥0) :
    (∫ x, Real.exp (-2 * x) ∂gaussianReal g g) = 1 := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ := (g : ℝ)) (v := g)) (-2)
  simpa only [mgf, show (g : ℝ) * (-2) + (g : ℝ) * (-2) ^ 2 / 2 = 0 by ring,
    Real.exp_zero] using h

theorem integrable_single (g : ℝ≥0) :
    Integrable (fun t : ℝ => (1 - t) / (1 + t))
      ((gaussianReal g g).map Real.tanh) := by
  apply (integrable_map_measure measurable_ratio.aestronglyMeasurable
    measurable_tanh.aemeasurable).mpr
  change Integrable (fun x : ℝ => (1 - Real.tanh x) / (1 + Real.tanh x)) _
  simp_rw [ratio_tanh]
  exact integrable_exp_mul_gaussianReal (-2)

theorem integral_single (g : ℝ≥0) :
    (∫ t : ℝ, (1 - t) / (1 + t) ∂(gaussianReal g g).map Real.tanh) = 1 := by
  rw [integral_map measurable_tanh.aemeasurable measurable_ratio.aestronglyMeasurable]
  simp_rw [ratio_tanh]
  exact integral_exp_neg_two g

lemma integrable_raw_product :
    Integrable (fun p : ℝ × ℝ =>
      (1 - Real.tanh p.1 * Real.tanh p.2) / (1 + Real.tanh p.1 * Real.tanh p.2))
      ((gaussianReal 1 1).prod (gaussianReal 1 1)) := by
  have he := integrable_exp_mul_gaussianReal (μ := (1 : ℝ)) (v := 1) (-2)
  apply ((he.comp_fst (gaussianReal 1 1)).add (he.comp_snd (gaussianReal 1 1))).mono'
    ((measurable_ratio.comp ((measurable_tanh.comp measurable_fst).mul
      (measurable_tanh.comp measurable_snd))).aestronglyMeasurable)
  filter_upwards [] with p
  change ‖(1 - Real.tanh p.1 * Real.tanh p.2) / (1 + Real.tanh p.1 * Real.tanh p.2)‖ ≤
    Real.exp (-2 * p.1) + Real.exp (-2 * p.2)
  rw [ratio_product_tanh, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact div_le_self (by positivity) (by
    have h : 0 ≤ Real.exp (-2 * p.1) * Real.exp (-2 * p.2) := by positivity
    linarith)

lemma integrable_raw_weighted_product :
    Integrable (fun p : ℝ × ℝ =>
      (Real.exp (-2 * p.1) * Real.exp (-2 * p.2)) *
        ((1 - Real.tanh p.1 * Real.tanh p.2) / (1 + Real.tanh p.1 * Real.tanh p.2)))
      ((gaussianReal 1 1).prod (gaussianReal 1 1)) := by
  have he := integrable_exp_mul_gaussianReal (μ := (1 : ℝ)) (v := 1) (-2)
  apply ((he.comp_fst (gaussianReal 1 1)).add (he.comp_snd (gaussianReal 1 1))).mono'
    (by simp_rw [ratio_product_tanh]; fun_prop)
  filter_upwards [] with p
  rw [ratio_product_tanh, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have ha := Real.exp_pos (-2 * p.1)
  have hb := Real.exp_pos (-2 * p.2)
  change Real.exp (-2 * p.1) * Real.exp (-2 * p.2) *
    ((Real.exp (-2 * p.1) + Real.exp (-2 * p.2)) /
      (1 + Real.exp (-2 * p.1) * Real.exp (-2 * p.2))) ≤
    Real.exp (-2 * p.1) + Real.exp (-2 * p.2)
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity :
    0 < 1 + Real.exp (-2 * p.1) * Real.exp (-2 * p.2))).mpr
  nlinarith

lemma integral_weighted_product_eq :
    (∫ p : ℝ × ℝ, (Real.exp (-2 * p.1) * Real.exp (-2 * p.2)) *
      ((1 - Real.tanh p.1 * Real.tanh p.2) / (1 + Real.tanh p.1 * Real.tanh p.2))
      ∂((gaussianReal 1 1).prod (gaussianReal 1 1))) =
    ∫ p : ℝ × ℝ,
      (1 - Real.tanh p.1 * Real.tanh p.2) / (1 + Real.tanh p.1 * Real.tanh p.2)
      ∂((gaussianReal 1 1).prod (gaussianReal 1 1)) := by
  rw [integral_prod _ integrable_raw_weighted_product, integral_prod _ integrable_raw_product]
  calc
    (∫ y, ∫ z, (Real.exp (-2 * y) * Real.exp (-2 * z)) *
      ((1 - Real.tanh y * Real.tanh z) / (1 + Real.tanh y * Real.tanh z))
      ∂gaussianReal 1 1 ∂gaussianReal 1 1) =
      ∫ y, Real.exp (-2 * y) * (∫ z, Real.exp (-2 * z) *
        ((1 - Real.tanh y * Real.tanh z) / (1 + Real.tanh y * Real.tanh z))
        ∂gaussianReal 1 1) ∂gaussianReal 1 1 := by
          simp only [mul_assoc, integral_const_mul]
    _ = ∫ y, Real.exp (-2 * y) * (∫ z,
        (1 - Real.tanh y * Real.tanh (-z)) / (1 + Real.tanh y * Real.tanh (-z))
        ∂gaussianReal 1 1) ∂gaussianReal 1 1 := by
      congr 1
      funext y
      congr 1
      exact gaussian_integral_reflection 1 (by norm_num)
        (fun z => (1 - Real.tanh y * Real.tanh z) / (1 + Real.tanh y * Real.tanh z))
    _ = ∫ y, ∫ z,
        (1 - Real.tanh (-y) * Real.tanh (-z)) / (1 + Real.tanh (-y) * Real.tanh (-z))
        ∂gaussianReal 1 1 ∂gaussianReal 1 1 :=
      gaussian_integral_reflection 1 (by norm_num) (fun y => ∫ z,
        (1 - Real.tanh y * Real.tanh (-z)) / (1 + Real.tanh y * Real.tanh (-z))
        ∂gaussianReal 1 1)
    _ = _ := by simp only [Real.tanh_neg, neg_mul_neg]

lemma integral_raw_product :
    (∫ p : ℝ × ℝ,
      (1 - Real.tanh p.1 * Real.tanh p.2) / (1 + Real.tanh p.1 * Real.tanh p.2)
      ∂((gaussianReal 1 1).prod (gaussianReal 1 1))) = 1 := by
  have he := integrable_exp_mul_gaussianReal (μ := (1 : ℝ)) (v := 1) (-2)
  have h := integral_add integrable_raw_product integrable_raw_weighted_product
  have hpoint : (fun p : ℝ × ℝ =>
      (1 - Real.tanh p.1 * Real.tanh p.2) / (1 + Real.tanh p.1 * Real.tanh p.2) +
      (Real.exp (-2 * p.1) * Real.exp (-2 * p.2)) *
        ((1 - Real.tanh p.1 * Real.tanh p.2) / (1 + Real.tanh p.1 * Real.tanh p.2))) =
      (fun p => Real.exp (-2 * p.1) + Real.exp (-2 * p.2)) := by
    funext p
    rw [ratio_product_tanh]
    field_simp
  rw [hpoint, integral_add (he.comp_fst _) (he.comp_snd _), integral_weighted_product_eq] at h
  have hone : (∫ x : ℝ, Real.exp (-2 * x) ∂gaussianReal 1 1) = 1 := by
    simpa only [NNReal.coe_one] using integral_exp_neg_two (1 : ℝ≥0)
  have hfst : (∫ p : ℝ × ℝ, Real.exp (-2 * p.1)
      ∂((gaussianReal 1 1).prod (gaussianReal 1 1))) = 1 := by
    rw [integral_fun_fst (fun x : ℝ => Real.exp (-2 * x))]
    rw [hone]
    simp
  have hsnd : (∫ p : ℝ × ℝ, Real.exp (-2 * p.2)
      ∂((gaussianReal 1 1).prod (gaussianReal 1 1))) = 1 := by
    rw [integral_fun_snd (fun x : ℝ => Real.exp (-2 * x))]
    rw [hone]
    simp
  rw [hfst, hsnd] at h
  linarith

theorem integrable_product :
    Integrable (fun t : ℝ => (1 - t) / (1 + t))
      (((gaussianReal 1 1).prod (gaussianReal 1 1)).map
        (fun p : ℝ × ℝ => Real.tanh p.1 * Real.tanh p.2)) := by
  apply (integrable_map_measure measurable_ratio.aestronglyMeasurable ?_).mpr
    integrable_raw_product
  exact ((measurable_tanh.comp measurable_fst).mul
    (measurable_tanh.comp measurable_snd)).aemeasurable

theorem integral_product :
    (∫ t : ℝ, (1 - t) / (1 + t)
      ∂(((gaussianReal 1 1).prod (gaussianReal 1 1)).map
        (fun p : ℝ × ℝ => Real.tanh p.1 * Real.tanh p.2))) = 1 := by
  rw [integral_map ?_ measurable_ratio.aestronglyMeasurable]
  · exact integral_raw_product
  · exact ((measurable_tanh.comp measurable_fst).mul
      (measurable_tanh.comp measurable_snd)).aemeasurable

end TanhGaussianNishimori

/-! PRIVATE RESEARCH. The product of two independent tanh-transformed N(1,1)
variables has more mass near zero than a tanh-transformed nondegenerate Gaussian.
The proof uses actual Gaussian densities and a finite family of rectangles.
-/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace TanhGaussianSmallball

lemma tanh_exp_neg_two (x : ℝ) :
    Real.tanh x = (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) := by
  rw [Real.tanh_eq]
  have hmul : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  have hsquare : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsquare]
  have hp := Real.exp_pos x
  have hn := Real.exp_pos (-x)
  field_simp
  nlinarith

lemma tanh_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [tanh_exp_neg_two]
  apply div_nonneg
  · have h := Real.exp_le_exp.mpr (show -(2 * x) ≤ 0 by linarith)
    simpa using sub_nonneg.mpr h
  · positivity

lemma tanh_le_two_mul (x : ℝ) (hx : 0 ≤ x) : Real.tanh x ≤ 2 * x := by
  rw [tanh_exp_neg_two, div_le_iff₀ (by positivity)]
  have h := Real.add_one_le_exp (-(2 * x))
  have hpos := Real.exp_nonneg (-(2 * x))
  nlinarith [mul_nonneg hx hpos]

lemma artanh_le_two_mul (e : ℝ) (he : 0 ≤ e) (hehalf : e ≤ 1 / 2) :
    Real.artanh e ≤ 2 * e := by
  have hden : 0 < 1 - e := by linarith
  have hratio : 0 < (1 + e) / (1 - e) := div_pos (by linarith) hden
  rw [Real.artanh_eq_half_log (show e ∈ Icc (-1) 1 by constructor <;> linarith)]
  have hlog := Real.log_le_sub_one_of_pos hratio
  have hquot : (1 + e) / (1 - e) - 1 ≤ 4 * e := by
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ hden).mpr
    nlinarith
  nlinarith

lemma abs_le_two_mul_of_abs_tanh_le (x e : ℝ) (he : 0 ≤ e) (hehalf : e ≤ 1 / 2)
    (hx : |Real.tanh x| ≤ e) : |x| ≤ 2 * e := by
  have heone : e < 1 := by linarith
  have hupper := Real.artanh_le_artanh (Real.neg_one_lt_tanh x) heone (le_abs_self _ |>.trans hx)
  rw [Real.artanh_tanh] at hupper
  have hlower : -x ≤ Real.artanh e := by
    have hh := Real.artanh_le_artanh (Real.neg_one_lt_tanh (-x)) heone
      (show Real.tanh (-x) ≤ e by simpa only [Real.tanh_neg] using (neg_le_abs _).trans hx)
    simpa only [Real.artanh_tanh] using hh
  exact abs_le.mpr ⟨by linarith [artanh_le_two_mul e he hehalf],
    hupper.trans (artanh_le_two_mul e he hehalf)⟩

lemma gaussian_real_apply (μ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (s : Set ℝ) :
    (gaussianReal μ v).real s = ∫ x in s, gaussianPDFReal μ v x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral μ hv]
  exact ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg μ v))

lemma gaussian_one_density_lower (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    gaussianPDFReal 1 1 0 ≤ gaussianPDFReal 1 1 x := by
  unfold gaussianPDFReal
  norm_num only [NNReal.coe_one]
  apply mul_le_mul_of_nonneg_left
  · apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  · positivity

lemma gaussian_one_interval_lower (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaussianPDFReal 1 1 0 * (b - a) ≤ (gaussianReal 1 1).real (Ioc a b) := by
  rw [gaussian_real_apply 1 1 (by norm_num)]
  have h := setIntegral_ge_of_const_le_real (μ := volume)
    (s := Ioc a b) measurableSet_Ioc (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (fun x hx => gaussian_one_density_lower x (ha.trans hx.1.le) (hx.2.trans hb))
    (integrable_gaussianPDFReal 1 1).integrableOn
  simpa only [Real.volume_real_Ioc_of_le hab] using h

lemma gaussian_density_upper (μ : ℝ) (g : ℝ≥0) (x : ℝ) :
    gaussianPDFReal μ g x ≤ (Real.sqrt (2 * Real.pi * g))⁻¹ := by
  unfold gaussianPDFReal
  apply mul_le_of_le_one_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

lemma gaussian_interval_upper (g : ℝ≥0) (hg : 0 < g) (e : ℝ) (he : 0 ≤ e) :
    (gaussianReal g g).real (Icc (-2 * e) (2 * e)) ≤
      4 * (Real.sqrt (2 * Real.pi * g))⁻¹ * e := by
  rw [gaussian_real_apply g g (ne_of_gt hg)]
  have hab : -2 * e ≤ 2 * e := by linarith
  have h := setIntegral_mono_on (μ := volume)
    (s := Icc (-2 * e) (2 * e))
    (integrable_gaussianPDFReal g g).integrableOn
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) measurableSet_Icc
    (fun x _ => gaussian_density_upper g g x)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab] at h
  nlinarith

lemma gaussian_tanh_smallball_upper (g : ℝ≥0) (hg : 0 < g) (e : ℝ)
    (he : 0 ≤ e) (hehalf : e ≤ 1 / 2) :
    (gaussianReal g g).real {x : ℝ | |Real.tanh x| ≤ e} ≤
      4 * (Real.sqrt (2 * Real.pi * g))⁻¹ * e := by
  apply le_trans (measureReal_mono ?_) (gaussian_interval_upper g hg e he)
  intro x hx
  have h := abs_le.mp (abs_le_two_mul_of_abs_tanh_le x e he hehalf hx)
  constructor <;> linarith

lemma half_pow_antitone {i j : ℕ} (hij : i ≤ j) :
    (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) hij

lemma dyadic_rectangles_lower (m : ℕ) :
    (m : ℝ) * (gaussianPDFReal 1 1 0 ^ 2 / 8) * (1 / 2 : ℝ) ^ m ≤
      ((gaussianReal 1 1).prod (gaussianReal 1 1)).real
        {p : ℝ × ℝ | |Real.tanh p.1 * Real.tanh p.2| ≤ (1 / 2 : ℝ) ^ m} := by
  let e : ℝ := (1 / 2) ^ m
  let s : ℕ → ℝ := fun j => (1 / 2) ^ j
  let R : ℕ → Set (ℝ × ℝ) := fun j =>
    Ioc (s j / 2) (s j) ×ˢ Ioc 0 (e / (4 * s j))
  have he : 0 < e := by dsimp [e]; positivity
  have hs : ∀ j, 0 < s j := by intro j; dsimp [s]; positivity
  have hsone : ∀ j, s j ≤ 1 := by
    intro j
    exact (half_pow_antitone (Nat.zero_le j)).trans_eq (by norm_num)
  have hes : ∀ j ∈ Finset.range m, e ≤ s j := by
    intro j hj
    exact half_pow_antitone (Finset.mem_range.mp hj).le
  have hzbound : ∀ j ∈ Finset.range m, e / (4 * s j) ≤ 1 := by
    intro j hj
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [hes j hj, hs j]
  have hrect : ∀ j ∈ Finset.range m,
      (gaussianPDFReal 1 1 0 ^ 2 / 8) * e ≤
        ((gaussianReal 1 1).prod (gaussianReal 1 1)).real (R j) := by
    intro j hj
    have hsj := hs j
    have h1 := gaussian_one_interval_lower (s j / 2) (s j) (by positivity)
      (by linarith [hs j]) (hsone j)
    have h2 := gaussian_one_interval_lower 0 (e / (4 * s j)) le_rfl
      (by positivity) (hzbound j hj)
    have hnonneg : 0 ≤ gaussianPDFReal 1 1 0 := gaussianPDFReal_nonneg 1 1 0
    calc
      (gaussianPDFReal 1 1 0 ^ 2 / 8) * e =
          (gaussianPDFReal 1 1 0 * (s j - s j / 2)) *
            (gaussianPDFReal 1 1 0 * (e / (4 * s j) - 0)) := by
        field_simp [ne_of_gt hsj]; ring
      _ ≤ ((gaussianReal 1 1).prod (gaussianReal 1 1)).real (R j) := by
        change _ ≤ ((gaussianReal 1 1).prod (gaussianReal 1 1)).real
          (Ioc (s j / 2) (s j) ×ˢ Ioc 0 (e / (4 * s j)))
        rw [measureReal_prod_prod]
        exact mul_le_mul h1 h2
          (by simpa only [sub_zero] using
            mul_nonneg hnonneg (div_nonneg he.le (mul_nonneg (by norm_num) hsj.le)))
          measureReal_nonneg
  have hdis : Set.PairwiseDisjoint (↑(Finset.range m)) R := by
    intro i hi j hj hij
    have hstep : ∀ i j, i < j → s j ≤ s i / 2 := by
      intro i j hij
      calc
        s j ≤ s (i + 1) := half_pow_antitone hij
        _ = s i / 2 := by dsimp [s]; rw [pow_succ]; ring
    apply Set.disjoint_left.mpr
    intro p hpi hpj
    change p.1 ∈ Ioc (s i / 2) (s i) ∧ _ at hpi
    change p.1 ∈ Ioc (s j / 2) (s j) ∧ _ at hpj
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hh := hstep i j hij
      exact (not_lt_of_ge (hpj.1.2.trans hh)) hpi.1.1
    · have hh := hstep j i hji
      exact (not_lt_of_ge (hpi.1.2.trans hh)) hpj.1.1
  have hsubset : (⋃ j ∈ Finset.range m, R j) ⊆
      {p : ℝ × ℝ | |Real.tanh p.1 * Real.tanh p.2| ≤ e} := by
    intro p hp
    obtain ⟨j, hj, hp⟩ := Set.mem_iUnion₂.mp hp
    change (p.1 ∈ Ioc (s j / 2) (s j)) ∧ p.2 ∈ Ioc 0 (e / (4 * s j)) at hp
    have hy : 0 ≤ p.1 := (by positivity : 0 ≤ s j / 2).trans hp.1.1.le
    have hz : 0 ≤ p.2 := hp.2.1.le
    have hmul : p.1 * p.2 ≤ s j * (e / (4 * s j)) :=
      mul_le_mul hp.1.2 hp.2.2 hz (hs j).le
    have hval : s j * (e / (4 * s j)) = e / 4 := by
      field_simp [ne_of_gt (hs j)]
    rw [hval] at hmul
    have htan := mul_le_mul (tanh_le_two_mul p.1 hy) (tanh_le_two_mul p.2 hz)
      (tanh_nonneg p.2 hz) (by positivity : 0 ≤ 2 * p.1)
    change |Real.tanh p.1 * Real.tanh p.2| ≤ e
    rw [abs_of_nonneg (mul_nonneg (tanh_nonneg p.1 hy) (tanh_nonneg p.2 hz))]
    nlinarith
  calc
    (m : ℝ) * (gaussianPDFReal 1 1 0 ^ 2 / 8) * (1 / 2 : ℝ) ^ m =
        ∑ j ∈ Finset.range m, (gaussianPDFReal 1 1 0 ^ 2 / 8) * e := by
      dsimp only [e]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ ∑ j ∈ Finset.range m,
        ((gaussianReal 1 1).prod (gaussianReal 1 1)).real (R j) :=
      Finset.sum_le_sum hrect
    _ = ((gaussianReal 1 1).prod (gaussianReal 1 1)).real
        (⋃ j ∈ Finset.range m, R j) := by
      symm
      exact measureReal_biUnion_finset hdis (fun _ _ => measurableSet_Ioc.prod measurableSet_Ioc)
    _ ≤ _ := measureReal_mono hsubset

lemma measurable_tanh : Measurable Real.tanh := by
  have hf : Continuous (fun x : ℝ => Real.exp (-(2 * x))) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  have ht : Continuous (fun x : ℝ => Real.tanh x) := by
    simp_rw [tanh_exp_neg_two]
    exact (continuous_const.sub hf).div (continuous_const.add hf) (fun _ => by positivity)
  exact ht.measurable

theorem product_tanh_law_ne (g : ℝ≥0) (hg : 0 < g) :
    (((gaussianReal 1 1).prod (gaussianReal 1 1)).map
      (fun p : ℝ × ℝ => Real.tanh p.1 * Real.tanh p.2)) ≠
        (gaussianReal g g).map Real.tanh := by
  intro heq
  let a : ℝ := gaussianPDFReal 1 1 0
  let M : ℝ := (Real.sqrt (2 * Real.pi * g))⁻¹
  have ha : 0 < a := gaussianPDFReal_pos 1 1 0 (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (max (32 * M / a ^ 2) 1)
  have hmone : 1 ≤ m := by
    have hh := (le_max_right (32 * M / a ^ 2) 1).trans_lt hm
    exact_mod_cast hh.le
  have hcoeff : 32 * M < (m : ℝ) * a ^ 2 := by
    apply (div_lt_iff₀ (sq_pos_of_pos ha)).mp
    exact (le_max_left _ _).trans_lt hm
  let e : ℝ := (1 / 2) ^ m
  have he : 0 < e := by dsimp [e]; positivity
  have hehalf : e ≤ 1 / 2 := by
    simpa only [pow_one] using half_pow_antitone hmone
  have hmaps : ((gaussianReal 1 1).prod (gaussianReal 1 1)).real
      {p : ℝ × ℝ | |Real.tanh p.1 * Real.tanh p.2| ≤ e} =
        (gaussianReal g g).real {x : ℝ | |Real.tanh x| ≤ e} := by
    have hh := congrArg (fun ν : Measure ℝ => ν.real (Icc (-e) e)) heq
    have hprod : Measurable (fun p : ℝ × ℝ => Real.tanh p.1 * Real.tanh p.2) :=
      (measurable_tanh.comp measurable_fst).mul (measurable_tanh.comp measurable_snd)
    simpa only [measureReal_def, Measure.map_apply hprod measurableSet_Icc,
      Measure.map_apply measurable_tanh measurableSet_Icc, Set.preimage,
      Set.mem_Icc, abs_le] using hh
  have hlo := dyadic_rectangles_lower m
  change (m : ℝ) * (a ^ 2 / 8) * e ≤ _ at hlo
  rw [hmaps] at hlo
  have hhi := gaussian_tanh_smallball_upper g hg e he.le hehalf
  change _ ≤ 4 * M * e at hhi
  have hlt := mul_lt_mul_of_pos_right hcoeff he
  nlinarith

end TanhGaussianSmallball

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace TanhStochasticLaw

noncomputable section

def h (x : ℝ) : ℝ := (1-x)/(1+x)

theorem measurable_h : Measurable h := by unfold h; fun_prop

theorem h_pos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < h x := by
  exact div_pos (by linarith [hx.2]) (by linarith [hx.1])

theorem h_mem {t : ℝ} (ht : 0 < t) : h t ∈ Ioo (-1 : ℝ) 1 := by
  have hd : 0 < 1+t := by linarith
  constructor
  · apply (lt_div_iff₀ hd).2
    linarith
  · apply (div_lt_iff₀ hd).2
    linarith

theorem h_strictAnti : StrictAntiOn h (Ioi (-1 : ℝ)) := by
  intro a ha b hb hab
  unfold h
  apply (div_lt_div_iff₀ (by linarith [mem_Ioi.mp hb])
    (by linarith [mem_Ioi.mp ha])).2
  nlinarith

theorem h_ge_iff {x t : ℝ} (hx : -1 < x) (ht : 0 < t) :
    t ≤ h x ↔ x ≤ h t := by
  unfold h
  rw [le_div_iff₀ (by linarith : 0 < 1+x), le_div_iff₀ (by linarith : 0 < 1+t)]
  constructor <;> intro H <;> nlinarith

theorem h_gt_iff {x t : ℝ} (hx : -1 < x) (ht : 0 < t) :
    t < h x ↔ x < h t := by
  unfold h
  rw [lt_div_iff₀ (by linarith : 0 < 1+x), lt_div_iff₀ (by linarith : 0 < 1+t)]
  constructor <;> intro H <;> nlinarith

theorem ae_mem_interval (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : μ (Ioo (-1 : ℝ) 1) = 1) : ∀ᵐ x ∂μ, x ∈ Ioo (-1 : ℝ) 1 :=
  (mem_ae_iff_prob_eq_one measurableSet_Ioo).2 hs

theorem tail_h (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : μ (Ioo (-1 : ℝ) 1) = 1) {t : ℝ} (ht : 0 < t) :
    μ {x | t ≤ h x} = μ (Iic (h t)) := by
  apply measure_congr
  filter_upwards [ae_mem_interval μ hs] with x hx
  exact propext (h_ge_iff hx.1 ht)

theorem ae_cdf_h_eq (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (hμs : μ (Ioo (-1 : ℝ) 1) = 1) (hνs : ν (Ioo (-1 : ℝ) 1) = 1)
    (hcmp : ∀ a ∈ Ioo (-1 : ℝ) 1, μ (Iic a) ≤ ν (Iic a))
    (hμi : Integrable h μ) (hνi : Integrable h ν)
    (heq : ∫ x, h x ∂μ = ∫ x, h x ∂ν) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), μ (Iic (h t)) = ν (Iic (h t)) := by
  have hμnn : 0 ≤ᵐ[μ] h := (ae_mem_interval μ hμs).mono fun x hx => (h_pos hx).le
  have hνnn : 0 ≤ᵐ[ν] h := (ae_mem_interval ν hνs).mono fun x hx => (h_pos hx).le
  have lμ := lintegral_eq_lintegral_meas_le μ hμnn measurable_h.aemeasurable
  have lν := lintegral_eq_lintegral_meas_le ν hνnn measurable_h.aemeasurable
  have he : (∫⁻ t in Ioi (0 : ℝ), μ {x | t ≤ h x}) =
      ∫⁻ t in Ioi (0 : ℝ), ν {x | t ≤ h x} := by
    rw [← lμ, ← lν, ← ofReal_integral_eq_lintegral_ofReal hμi hμnn,
      ← ofReal_integral_eq_lintegral_ofReal hνi hνnn, heq]
  have hle : (fun t => μ {x | t ≤ h x}) ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t => ν {x | t ≤ h x}) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [tail_h μ hμs ht, tail_h ν hνs ht]
    exact hcmp (h t) (h_mem ht)
  have hfinite : (∫⁻ t in Ioi (0 : ℝ), μ {x | t ≤ h x}) ≠ ∞ := by
    rw [← lμ]
    exact hμi.lintegral_lt_top.ne
  have hm : AEMeasurable (fun t : ℝ => ν {x | t ≤ h x})
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hm' : Antitone (fun t : ℝ => ν {x | t ≤ h x}) := by
      intro a b hab
      exact measure_mono (fun x hx => hab.trans hx)
    exact hm'.measurable.aemeasurable
  have hae := ae_eq_of_ae_le_of_lintegral_le hle hfinite hm he.symm.le
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with t ht htp
  simpa only [tail_h μ hμs htp, tail_h ν hνs htp] using ht

theorem exists_eq_cdf_between (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (hae : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), μ (Iic (h t)) = ν (Iic (h t)))
    {a b : ℝ} (ha : -1 < a) (hb : b < 1) (hab : a < b) :
    ∃ x ∈ Ioo a b, μ (Iic x) = ν (Iic x) := by
  have ha' : a ∈ Ioo (-1 : ℝ) 1 := ⟨ha, hab.trans hb⟩
  have hb' : b ∈ Ioo (-1 : ℝ) 1 := ⟨ha.trans hab, hb⟩
  have hba : h b < h a := h_strictAnti ha hb'.1 hab
  have hz : volume (Ioo (h b) (h a)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hba))
  have hae' : ∀ᵐ t ∂volume.restrict (Ioo (h b) (h a)),
      μ (Iic (h t)) = ν (Iic (h t)) :=
    ae_restrict_of_ae_restrict_of_subset (fun t ht => (h_pos hb').trans ht.1) hae
  obtain ⟨t, ht, he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hz hae'
  have htp : 0 < t := (h_pos hb').trans ht.1
  refine ⟨h t, ⟨(h_gt_iff ha htp).1 ht.2, ?_⟩, he⟩
  apply lt_of_not_ge
  intro H
  exact (not_le.mpr ht.1) ((h_ge_iff hb'.1 htp).2 H)

theorem mass_Iic_left (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : μ (Ioo (-1 : ℝ) 1) = 1) {a : ℝ} (ha : a ≤ -1) : μ (Iic a) = 0 := by
  calc
    μ (Iic a) = μ ∅ := by
      apply measure_congr
      filter_upwards [ae_mem_interval μ hs] with x hx
      change (x ≤ a) = False
      exact propext (iff_false_intro (by linarith [hx.1]))
    _ = 0 := measure_empty

theorem mass_Iic_right (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : μ (Ioo (-1 : ℝ) 1) = 1) {a : ℝ} (ha : 1 ≤ a) : μ (Iic a) = 1 := by
  calc
    μ (Iic a) = μ univ := by
      apply measure_congr
      filter_upwards [ae_mem_interval μ hs] with x hx
      change (x ≤ a) = True
      exact propext (iff_true_intro (hx.2.le.trans ha))
    _ = 1 := measure_univ

/-- Comparable laws supported in (-1,1) with the same integrable Nishimori moment agree. -/
theorem eq_of_cdf_le_of_integral_eq (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (hμs : μ (Ioo (-1 : ℝ) 1) = 1) (hνs : ν (Ioo (-1 : ℝ) 1) = 1)
    (hcmp : ∀ a ∈ Ioo (-1 : ℝ) 1, μ (Iic a) ≤ ν (Iic a))
    (hμi : Integrable (fun x : ℝ => (1-x)/(1+x)) μ)
    (hνi : Integrable (fun x : ℝ => (1-x)/(1+x)) ν)
    (heq : ∫ x, (1-x)/(1+x) ∂μ = ∫ x, (1-x)/(1+x) ∂ν) : μ = ν := by
  have hae := ae_cdf_h_eq μ ν hμs hνs hcmp hμi hνi heq
  apply μ.ext_of_Iic ν
  intro a
  by_cases ha : a ≤ -1
  · rw [mass_Iic_left μ hμs ha, mass_Iic_left ν hνs ha]
  by_cases ha' : 1 ≤ a
  · rw [mass_Iic_right μ hμs ha', mass_Iic_right ν hνs ha']
  have ha0 : -1 < a := lt_of_not_ge ha
  have ha1 : a < 1 := lt_of_not_ge ha'
  have hr : cdf ν a ≤ cdf μ a := by
    rw [← (cdf μ).iInf_Ioi_eq a]
    refine le_ciInf fun b => ?_
    by_cases hb : 1 ≤ (b : ℝ)
    · rw [cdf_eq_real μ, measureReal_def, mass_Iic_right μ hμs hb, ENNReal.toReal_one]
      exact cdf_le_one ν a
    · obtain ⟨x, hx, he⟩ := exists_eq_cdf_between μ ν hae ha0 (lt_of_not_ge hb) b.2
      calc
        cdf ν a ≤ cdf ν x := monotone_cdf ν hx.1.le
        _ = cdf μ x := by simp only [cdf_eq_real, measureReal_def, he]
        _ ≤ cdf μ b := monotone_cdf μ hx.2.le
  have hl : cdf μ a ≤ cdf ν a := by
    simpa only [cdf_eq_real, measureReal_def] using
      ENNReal.toReal_mono (measure_ne_top ν (Iic a)) (hcmp a ⟨ha0, ha1⟩)
  simpa only [ofReal_cdf] using congrArg ENNReal.ofReal (hl.antisymm hr)

end
end TanhStochasticLaw

namespace TanhGaussianComplete

noncomputable section

def singleLaw (g : ℝ≥0) : Measure ℝ := (gaussianReal g g).map Real.tanh

def productLaw : Measure ℝ := ((gaussianReal 1 1).prod (gaussianReal 1 1)).map
  (fun p : ℝ × ℝ => Real.tanh p.1 * Real.tanh p.2)

theorem measurable_product : Measurable
    (fun p : ℝ × ℝ => Real.tanh p.1 * Real.tanh p.2) :=
  (TanhGaussianNishimori.measurable_tanh.comp measurable_fst).mul
    (TanhGaussianNishimori.measurable_tanh.comp measurable_snd)

instance singleLaw_probability (g : ℝ≥0) : IsProbabilityMeasure (singleLaw g) :=
  Measure.isProbabilityMeasure_map TanhGaussianNishimori.measurable_tanh.aemeasurable

instance productLaw_probability : IsProbabilityMeasure productLaw :=
  Measure.isProbabilityMeasure_map measurable_product.aemeasurable

theorem singleLaw_supported (g : ℝ≥0) : singleLaw g (Ioo (-1 : ℝ) 1) = 1 := by
  rw [singleLaw, Measure.map_apply TanhGaussianNishimori.measurable_tanh measurableSet_Ioo]
  have hs : Real.tanh ⁻¹' Ioo (-1 : ℝ) 1 = univ := by
    ext x
    simp only [mem_preimage, mem_Ioo, mem_univ, iff_true]
    exact ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩
  rw [hs, measure_univ]

theorem productLaw_supported : productLaw (Ioo (-1 : ℝ) 1) = 1 := by
  rw [productLaw, Measure.map_apply measurable_product measurableSet_Ioo]
  have hs : (fun p : ℝ × ℝ => Real.tanh p.1 * Real.tanh p.2) ⁻¹'
      Ioo (-1 : ℝ) 1 = univ := by
    ext p
    simp only [mem_preimage, mem_Ioo, mem_univ, iff_true]
    have hy : |Real.tanh p.1| < 1 :=
      abs_lt.mpr ⟨Real.neg_one_lt_tanh p.1, Real.tanh_lt_one p.1⟩
    have hz : |Real.tanh p.2| < 1 :=
      abs_lt.mpr ⟨Real.neg_one_lt_tanh p.2, Real.tanh_lt_one p.2⟩
    apply abs_lt.mp
    rw [abs_mul]
    have hmul := mul_le_mul_of_nonneg_left hz.le (abs_nonneg (Real.tanh p.1))
    nlinarith
  rw [hs, measure_univ]

/-- The fixed gY=gZ=1 pair cannot dominate any positive-parameter single law. -/
theorem no_dominance (g : ℝ≥0) (hg : 0 < g) :
    ¬ (∀ t ∈ Ioo (-1 : ℝ) 1,
      ((gaussianReal 1 1).prod (gaussianReal 1 1))
        {p : ℝ × ℝ | Real.tanh p.1 * Real.tanh p.2 ≤ t} ≤
      gaussianReal g g {x : ℝ | Real.tanh x ≤ t}) := by
  intro hdom
  have hcmp : ∀ t ∈ Ioo (-1 : ℝ) 1,
      productLaw (Iic t) ≤ singleLaw g (Iic t) := by
    intro t ht
    simpa only [productLaw, singleLaw, Measure.map_apply measurable_product measurableSet_Iic,
      Measure.map_apply TanhGaussianNishimori.measurable_tanh measurableSet_Iic,
      Set.preimage, mem_Iic] using hdom t ht
  have heq : productLaw = singleLaw g :=
    TanhStochasticLaw.eq_of_cdf_le_of_integral_eq productLaw (singleLaw g)
      productLaw_supported (singleLaw_supported g) hcmp
      TanhGaussianNishimori.integrable_product
      (TanhGaussianNishimori.integrable_single g) (by
        rw [productLaw, singleLaw, TanhGaussianNishimori.integral_product,
          TanhGaussianNishimori.integral_single])
  exact TanhGaussianSmallball.product_tanh_law_ne g hg heq

/-- Disproof of the exact affirmative statement proposed for MathOverflow 505921. -/
theorem disproof_original : ¬ (∀ gY gZ : ℝ≥0, 0 < gY → 0 < gZ →
    ∃ gX : ℝ≥0, 0 < gX ∧
      ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        ((gaussianReal gY gY).prod (gaussianReal gZ gZ))
          {p : ℝ × ℝ | Real.tanh p.1 * Real.tanh p.2 ≤ t} ≤
        gaussianReal gX gX {x : ℝ | Real.tanh x ≤ t}) := by
  intro H
  obtain ⟨g, hg, hdom⟩ := H 1 1 (by norm_num) (by norm_num)
  exact no_dominance g hg hdom

end
end TanhGaussianComplete


/-- Negation of the exact proposed MathOverflow 505921 affirmative statement. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_505921.main) := by
  exact TanhGaussianComplete.disproof_original
