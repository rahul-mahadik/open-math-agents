import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic

/- Deterministic estimates for the exponential/polynomial tail profile.
The shift estimate holds for every real a; positivity of a is needed only
when using the exponential factor as a decay factor. -/
namespace ArgmaxTailProfile

lemma q_pos (a x : ℝ) (hx : 0 ≤ x) : 0 < (Real.exp (-a * x) / (1 + x) ^ ((3 : ℝ) / 2)) := by
  apply div_pos (Real.exp_pos _)
  exact Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 + x) _

lemma q_shift_le (a x s : ℝ) (hx : 0 ≤ x) (hs : 0 ≤ s) :
    (Real.exp (-a * (x + s)) / (1 + (x + s)) ^ ((3 : ℝ) / 2)) ≤ Real.exp (-a * s) * (Real.exp (-a * x) / (1 + x) ^ ((3 : ℝ) / 2)) := by
  have hden : 0 < (1 + x) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 + x) _
  have hmono : (1 + x) ^ ((3 : ℝ) / 2) ≤ (1 + (x + s)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ 1 + x) (by linarith) (by norm_num)
  calc
    _ = Real.exp (-a * s) *
        (Real.exp (-a * x) / (1 + (x + s)) ^ ((3 : ℝ) / 2)) := by
      rw [show -a * (x + s) = -a * s + -a * x by ring, Real.exp_add, mul_div_assoc]
    _ ≤ Real.exp (-a * s) *
        (Real.exp (-a * x) / (1 + x) ^ ((3 : ℝ) / 2)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le hden hmono

lemma q_shift_le_above (a x R s : ℝ) (hR : 0 ≤ R) (hx : R ≤ x) (hs : 0 ≤ s) :
    (Real.exp (-a * (x + s)) / (1 + (x + s)) ^ ((3 : ℝ) / 2)) ≤ Real.exp (-a * s) * (Real.exp (-a * x) / (1 + x) ^ ((3 : ℝ) / 2)) :=
  q_shift_le a x s (hR.trans hx) hs

end ArgmaxTailProfile
