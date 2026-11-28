import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Deterministic comparison of antitone survival functions from four directional tail bounds.
Only an upper right tail/lower left complement for F and a lower right tail/upper left
complement for G are assumed. No random-walk or Brownian assumption is used here. -/
namespace ArgmaxTailTransport

lemma exists_exponential_scale (rate CF cG CG cF : ℝ)
    (hrate : 0 < rate) (hCF : 0 < CF) (hcG : 0 < cG) (hCG : 0 < CG) (hcF : 0 < cF) :
    ∃ s : ℝ, 0 ≤ s ∧ CF * Real.exp (-rate * s) ≤ cG ∧ CG * Real.exp (-rate * s) ≤ cF := by
  let t := min (cG / CF) (cF / CG)
  have ht : 0 < t := lt_min (div_pos hcG hCF) (div_pos hcF hCG)
  let s := max 0 (-Real.log t / rate)
  have hs : 0 ≤ s := le_max_left _ _
  have hsl : -Real.log t / rate ≤ s := le_max_right _ _
  have hmul : -Real.log t ≤ s * rate := (div_le_iff₀ hrate).mp hsl
  have he : Real.exp (-rate * s) ≤ t := by
    calc
      _ ≤ Real.exp (Real.log t) := Real.exp_le_exp.mpr (by nlinarith)
      _ = t := Real.exp_log ht
  refine ⟨s, hs, ?_, ?_⟩
  · have h := (le_div_iff₀ hCF).mp (he.trans (min_le_left _ _))
    simpa only [mul_comm] using h
  · have h := (le_div_iff₀ hCG).mp (he.trans (min_le_right _ _))
    simpa only [mul_comm] using h

lemma survival_comparison_at_shift
    (F G q : ℝ → ℝ) (R rate cF CF cG CG s : ℝ)
    (hFanti : Antitone F) (hGanti : Antitone G)
    (hR : 0 ≤ R) (hrate : 0 < rate)
    (_hcF : 0 < cF) (hCF : 0 < CF) (_hcG : 0 < cG) (hCG : 0 < CG)
    (hq : ∀ x : ℝ, R ≤ x → 0 ≤ q x)
    (hshift : ∀ x t : ℝ, R ≤ x → 0 ≤ t →
      q (x + t) ≤ Real.exp (-rate * t) * q x)
    (hF : ∀ x : ℝ, R ≤ x →
      F x ≤ CF * q x ∧ cF * q x ≤ 1 - F (-x))
    (hG : ∀ x : ℝ, R ≤ x →
      cG * q x ≤ G x ∧ 1 - G (-x) ≤ CG * q x)
    (hs : 0 ≤ s)
    (hCFs : CF * Real.exp (-rate * s) ≤ cG)
    (hCGs : CG * Real.exp (-rate * s) ≤ cF) :
    ∀ x : ℝ, F x ≤ G (x - 2 * (R + s)) := by
  let b := 2 * (R + s)
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hbs : s ≤ b := by dsimp [b]; linarith
  have he : Real.exp (-rate * b) ≤ Real.exp (-rate * s) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hCFb : CF * Real.exp (-rate * b) ≤ cG :=
    (mul_le_mul_of_nonneg_left he hCF.le).trans hCFs
  have hCGb : CG * Real.exp (-rate * b) ≤ cF :=
    (mul_le_mul_of_nonneg_left he hCG.le).trans hCGs
  have hRs : R ≤ R + s := by linarith
  have hqR : 0 ≤ q R := hq R le_rfl
  have hsmallG : CG * q (R + s) ≤ cF * q R := by
    calc
      _ ≤ CG * (Real.exp (-rate * s) * q R) :=
        mul_le_mul_of_nonneg_left (hshift R s le_rfl hs) hCG.le
      _ = (CG * Real.exp (-rate * s)) * q R := by ring
      _ ≤ cF * q R := mul_le_mul_of_nonneg_right hCGs hqR
  have hsmallF : CF * q (R + s) ≤ cG * q R := by
    calc
      _ ≤ CF * (Real.exp (-rate * s) * q R) :=
        mul_le_mul_of_nonneg_left (hshift R s le_rfl hs) hCF.le
      _ = (CF * Real.exp (-rate * s)) * q R := by ring
      _ ≤ cG * q R := mul_le_mul_of_nonneg_right hCFs hqR
  have hmiddleLeft : F (-R) ≤ G (-(R + s)) := by
    have hFl := (hF R le_rfl).2
    have hGl := (hG (R + s) hRs).2
    linarith
  have hmiddleRight : F (R + s) ≤ G R :=
    ((hF (R + s) hRs).1.trans hsmallF).trans (hG R le_rfl).1
  intro x
  change F x ≤ G (x - b)
  by_cases hleft : x ≤ -R
  · have hz : R ≤ -x := by linarith
    have hzb : R ≤ -x + b := by linarith
    have hFl : cF * q (-x) ≤ 1 - F x := by
      simpa only [neg_neg] using (hF (-x) hz).2
    have hGl := (hG (-x + b) hzb).2
    have hneg : -(-x + b) = x - b := by ring
    rw [hneg] at hGl
    have hqstep : CG * q (-x + b) ≤ cF * q (-x) := by
      calc
        _ ≤ CG * (Real.exp (-rate * b) * q (-x)) :=
          mul_le_mul_of_nonneg_left (hshift (-x) b hz hb) hCG.le
        _ = (CG * Real.exp (-rate * b)) * q (-x) := by ring
        _ ≤ cF * q (-x) := mul_le_mul_of_nonneg_right hCGb (hq (-x) hz)
    linarith
  · by_cases hright : b + R ≤ x
    · have hz : R ≤ x - b := by linarith
      have hFx := (hF x (by linarith)).1
      have hGy := (hG (x - b) hz).1
      have hqstep : CF * q x ≤ cG * q (x - b) := by
        have hp := hshift (x - b) b hz hb
        rw [sub_add_cancel] at hp
        calc
          _ ≤ CF * (Real.exp (-rate * b) * q (x - b)) :=
            mul_le_mul_of_nonneg_left hp hCF.le
          _ = (CF * Real.exp (-rate * b)) * q (x - b) := by ring
          _ ≤ cG * q (x - b) := mul_le_mul_of_nonneg_right hCFb (hq (x - b) hz)
      exact (hFx.trans hqstep).trans hGy
    · by_cases hmid : x ≤ R + s
      · have hFx : F x ≤ F (-R) := hFanti (by linarith)
        have hGy : G (-(R + s)) ≤ G (x - b) := hGanti (by dsimp [b]; linarith)
        exact (hFx.trans hmiddleLeft).trans hGy
      · have hFx : F x ≤ F (R + s) := hFanti (by linarith)
        have hGy : G R ≤ G (x - b) := hGanti (by linarith)
        exact (hFx.trans hmiddleRight).trans hGy

lemma exists_survival_shift
    (F G q : ℝ → ℝ) (R rate cF CF cG CG : ℝ)
    (hFanti : Antitone F) (hGanti : Antitone G)
    (hR : 0 ≤ R) (hrate : 0 < rate)
    (hcF : 0 < cF) (hCF : 0 < CF) (hcG : 0 < cG) (hCG : 0 < CG)
    (hq : ∀ x : ℝ, R ≤ x → 0 ≤ q x)
    (hshift : ∀ x t : ℝ, R ≤ x → 0 ≤ t →
      q (x + t) ≤ Real.exp (-rate * t) * q x)
    (hF : ∀ x : ℝ, R ≤ x →
      F x ≤ CF * q x ∧ cF * q x ≤ 1 - F (-x))
    (hG : ∀ x : ℝ, R ≤ x →
      cG * q x ≤ G x ∧ 1 - G (-x) ≤ CG * q x) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ x : ℝ, F x ≤ G (x - b) := by
  obtain ⟨s, hs, hCFs, hCGs⟩ := exists_exponential_scale rate CF cG CG cF hrate hCF hcG hCG hcF
  refine ⟨2 * (R + s), by linarith, ?_⟩
  exact survival_comparison_at_shift F G q R rate cF CF cG CG s hFanti hGanti hR hrate
    hcF hCF hcG hCG hq hshift hF hG hs hCFs hCGs

end ArgmaxTailTransport
