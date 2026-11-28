import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic

/- Pure-analysis bounds for the exponential/polynomial tail profile.
No claim about random-walk or Brownian argmax laws is made here. -/
open MeasureTheory Set

namespace ArgmaxProfileIntegral

noncomputable def q (a x : ℝ) : ℝ :=
  Real.exp (-a * x) / (1 + x) ^ ((3 : ℝ) / 2)

lemma q_pos (a x : ℝ) (hx : 0 ≤ x) : 0 < q a x := by
  apply div_pos (Real.exp_pos _)
  exact Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 + x) _

lemma continuousOn_q (a x : ℝ) (hx : 0 ≤ x) : ContinuousOn (q a) (Ici x) := by
  unfold q
  refine ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).div
    ((continuous_const.add continuous_id).rpow_const (fun _ => Or.inr (by norm_num))).continuousOn ?_
  intro t ht
  have hxt : x ≤ t := ht
  exact (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 + t) _).ne'

lemma q_le_exp (a t : ℝ) (ht : 0 ≤ t) : q a t ≤ Real.exp (-a * t) := by
  have hd : (1 : ℝ) ≤ (1 + t) ^ ((3 : ℝ) / 2) := by
    simpa using Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 by norm_num)
      (by linarith : (1 : ℝ) ≤ 1 + t) (show (0 : ℝ) ≤ 3 / 2 by norm_num)
  simpa [q] using div_le_div_of_nonneg_left (Real.exp_pos (-a * t)).le zero_lt_one hd

lemma integrableOn_q_Ici (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) :
    IntegrableOn (q a) (Ici x) := by
  have he : IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ici x) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_mul_Ioi (by linarith : -a < 0) x)
  apply he.mono' ((continuousOn_q a x hx).aestronglyMeasurable measurableSet_Ici)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (q_pos a t (hx.trans ht)).le]
  exact q_le_exp a t (hx.trans ht)

lemma integral_q_Ici_le (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) :
    (∫ t : ℝ in Ici x, q a t) ≤ (1 / a) * q a x := by
  have he : IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ici x) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_mul_Ioi (by linarith : -a < 0) x)
  have hg : IntegrableOn (fun t : ℝ => Real.exp (-a * t) / (1 + x) ^ ((3 : ℝ) / 2)) (Ici x) :=
    he.div_const _
  have hle := setIntegral_mono_on (integrableOn_q_Ici a x ha hx) hg measurableSet_Ici
    (fun t ht => show q a t ≤ Real.exp (-a * t) / (1 + x) ^ ((3 : ℝ) / 2) from by
      apply div_le_div_of_nonneg_left (Real.exp_pos _).le
      · exact Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 + x) _
      · exact Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ 1 + x) (by linarith [show x ≤ t from ht]) (by norm_num))
  have hexp : (∫ t : ℝ in Ici x, Real.exp (-a * t)) = Real.exp (-a * x) / a := by
    rw [integral_Ici_eq_integral_Ioi,
      integral_exp_mul_Ioi (by linarith : -a < 0) x]
    simp
  calc
    _ ≤ ∫ t : ℝ in Ici x, Real.exp (-a * t) / (1 + x) ^ ((3 : ℝ) / 2) := hle
    _ = (1 / a) * q a x := by
      rw [integral_div, hexp]
      unfold q
      ring

lemma q_lower_on_unit_interval (a x t : ℝ) (ha : 0 < a) (hx : 0 ≤ x)
    (ht : t ∈ Icc x (x + 1)) :
    (Real.exp (-a) / (2 : ℝ) ^ ((3 : ℝ) / 2)) * q a x ≤ q a t := by
  have he : Real.exp (-a) * Real.exp (-a * x) ≤ Real.exp (-a * t) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [ht.2]
  have hdt : 0 < (1 + t) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by linarith [ht.1] : (0 : ℝ) < 1 + t) _
  have hdx : 0 < (1 + x) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 + x) _
  have hd2 : 0 < (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hd : (1 + t) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * (1 + x) ^ ((3 : ℝ) / 2) := by
    calc
      _ ≤ (2 * (1 + x)) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (by linarith [ht.1] : (0 : ℝ) ≤ 1 + t) (by linarith [ht.2]) (by norm_num)
      _ = _ := Real.mul_rpow (by norm_num) (by linarith)
  unfold q
  calc
    _ = (Real.exp (-a) * Real.exp (-a * x)) /
        ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 + x) ^ ((3 : ℝ) / 2)) := by ring
    _ ≤ Real.exp (-a * t) /
        ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 + x) ^ ((3 : ℝ) / 2)) :=
      div_le_div_of_nonneg_right he (mul_pos hd2 hdx).le
    _ ≤ Real.exp (-a * t) / (1 + t) ^ ((3 : ℝ) / 2) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le hdt hd

lemma integral_q_Ici_lower (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) :
    (Real.exp (-a) / (2 : ℝ) ^ ((3 : ℝ) / 2)) * q a x ≤ ∫ t : ℝ in Ici x, q a t := by
  let c := Real.exp (-a) / (2 : ℝ) ^ ((3 : ℝ) / 2)
  have hqi := integrableOn_q_Ici a x ha hx
  have hqj : IntegrableOn (q a) (Icc x (x + 1)) := hqi.mono_set (fun _ ht => ht.1)
  have hci : IntegrableOn (fun _ : ℝ => c * q a x) (Icc x (x + 1)) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hunit : c * q a x ≤ ∫ t : ℝ in Icc x (x + 1), q a t := by
    have h := setIntegral_mono_on hci hqj measurableSet_Icc
      (fun t ht => q_lower_on_unit_interval a x t ha hx ht)
    have hvol : (volume : Measure ℝ).real (Icc x (x + 1)) = 1 := by
      rw [Real.volume_real_Icc_of_le (show x ≤ x + 1 by linarith)]
      ring
    rw [setIntegral_const, hvol, one_smul] at h
    exact h
  have hmono : (∫ t : ℝ in Icc x (x + 1), q a t) ≤ ∫ t : ℝ in Ici x, q a t := by
    apply setIntegral_mono_set hqi
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact (q_pos a t (hx.trans ht)).le
    · exact Filter.Eventually.of_forall (fun _ ht => ht.1)
  exact hunit.trans hmono

lemma integral_q_Ici_comparable (a : ℝ) (ha : 0 < a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      c * q a x ≤ (∫ t : ℝ in Ici x, q a t) ∧
      (∫ t : ℝ in Ici x, q a t) ≤ C * q a x := by
  refine ⟨Real.exp (-a) / (2 : ℝ) ^ ((3 : ℝ) / 2), 1 / a,
    div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by norm_num) _), one_div_pos.mpr ha, ?_⟩
  intro x hx
  exact ⟨integral_q_Ici_lower a x ha hx, integral_q_Ici_le a x ha hx⟩

end ArgmaxProfileIntegral
