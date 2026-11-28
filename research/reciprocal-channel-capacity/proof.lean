/-
Complete candidate proof: original fixed reciprocal-channel capacity chain.
Source: MathOverflow 418877, “Prove or disprove a mutual information inequality”.
https://mathoverflow.net/questions/418877/prove-or-disprove-a-mutual-information-inequality

For every n,k with 1<=k<n, the separately optimized capacity for
k*Bern(p)+Bin(n-k,p) is at most that for (k+1)*Bern(p)+Bin(n-k-1,p),
with the exact conditional response P(Y=0|input=s)=1/(s+5).
The final theorem is InformationReciprocalCapacity.capacity_chain.
It has no additional analytic, moment, or regularity hypotheses.

The proof body below is copied unchanged from the complete source whose
13-name kernel/axiom audit passed at 20261128T115248Z-helper-e_00jz97.
It uses only propext, Classical.choice and Quot.sound. See verification.json
for the final packaged-copy and exact proposed-statement audits.
This is a NEW proposed fixed-channel formalization, not the existing general-
Antitone registry target, and not an official registry acceptance claim.
Separate registration and human statement review are required for registry acceptance.
-/

import OMAStatements.S_mo_418877_fixed_reciprocal

import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Lean.Elab.Tactic.NormCast
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Choose

open Finset hiding Icc Ico Ici Iic Iio Ioi Ioo Ioc
open Set Filter MeasureTheory ContinuousLinearMap
open scoped BigOperators Topology

namespace InformationReciprocal

noncomputable def reciprocal (t : ℝ) : ℝ := 1 / t

noncomputable def entropyReciprocal (t : ℝ) : ℝ := Real.binEntropy (1 / t)

noncomputable def firstQ (t : ℝ) : ℝ := 1 / t - 1 / (t + 1)

noncomputable def firstH (t : ℝ) : ℝ :=
  entropyReciprocal t - entropyReciprocal (t + 1)

noncomputable def mixedQ (k : ℕ) (t : ℝ) : ℝ := firstQ t - firstQ (t + k)

noncomputable def mixedH (k : ℕ) (t : ℝ) : ℝ := firstH t - firstH (t + k)

noncomputable def mixedRatio (k : ℕ) (t : ℝ) : ℝ := mixedH k t / mixedQ k t

noncomputable def longQ (k : ℕ) (t : ℝ) : ℝ := 1 / t - 1 / (t + k + 1)

noncomputable def longH (k : ℕ) (t : ℝ) : ℝ :=
  entropyReciprocal t - entropyReciprocal (t + k + 1)

noncomputable def q (s : ℕ) : ℝ := 1 / (5 + (s : ℝ))

noncomputable def binomialWeight (m j : ℕ) (p : ℝ) : ℝ :=
  (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)

noncomputable def weightedMean (m : ℕ) (w f : ℕ → ℝ) : ℝ :=
  ∑ s ∈ range (m + 1), w s * f s

noncomputable def expectation (m : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  weightedMean m (fun s => binomialWeight m s p) f

noncomputable def tiltNormalizer (m k : ℕ) (p : ℝ) : ℝ :=
  expectation m p (fun s => mixedQ k (5 + (s : ℝ)))

noncomputable def tiltWeight (m k : ℕ) (p : ℝ) (s : ℕ) : ℝ :=
  binomialWeight m s p * mixedQ k (5 + (s : ℝ)) / tiltNormalizer m k p

noncomputable def tiltMean (m k : ℕ) (p : ℝ) : ℝ :=
  weightedMean m (tiltWeight m k p) (fun s => (s : ℝ))

noncomputable def tiltVariance (m k : ℕ) (p : ℝ) : ℝ :=
  weightedMean m (tiltWeight m k p) (fun s => ((s : ℝ) - tiltMean m k p) ^ 2)

/-- The finite expectation of a statistic of k*Bern(p)+Bin(n-k,p). -/
noncomputable def average (n k : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  expectation (n - k) p (fun s => (1 - p) * f s + p * f (k + s))

noncomputable def inputMean (n k : ℕ) (p : ℝ) : ℝ := average n k p q

noncomputable def inputEntropyMean (n k : ℕ) (p : ℝ) : ℝ :=
  average n k p (fun s => Real.binEntropy (q s))

noncomputable def information (n k : ℕ) (p : ℝ) : ℝ :=
  Real.binEntropy (inputMean n k p) - inputEntropyMean n k p

noncomputable def capacity (n k : ℕ) : ℝ :=
  sSup (information n k '' Icc (0 : ℝ) 1)

noncomputable def meanMix (n k : ℕ) (ρ p : ℝ) : ℝ :=
  (1 - ρ) * inputMean n k p + ρ * inputMean n (k + 1) p

noncomputable def entropyMix (n k : ℕ) (ρ p : ℝ) : ℝ :=
  (1 - ρ) * inputEntropyMean n k p + ρ * inputEntropyMean n (k + 1) p

noncomputable def kernelG0 (m k : ℕ) (p t : ℝ) : ℝ :=
  ((m : ℝ) + 1) * ((1 - p) * firstQ t + p * firstQ (t + k)) +
    (1 - p) * (1 / t - 1 / (t + k)) +
      p * (1 / (t + 1) - 1 / (t + k + 1))

noncomputable def kernelG1 (m k : ℕ) (s : ℝ) : ℝ :=
  longQ k (5 + s) + ((m : ℝ) - s) * firstQ (5 + s) + s * firstQ (5 + s + k)

noncomputable def kernelJ0 (m k : ℕ) (p t : ℝ) : ℝ :=
  ((m : ℝ) + 1) * ((1 - p) * firstH t + p * firstH (t + k)) +
    (1 - p) * (entropyReciprocal t - entropyReciprocal (t + k)) +
      p * (entropyReciprocal (t + 1) - entropyReciprocal (t + k + 1))

noncomputable def kernelJ1 (m k : ℕ) (s : ℝ) : ℝ :=
  longH k (5 + s) + ((m : ℝ) - s) * firstH (5 + s) + s * firstH (5 + s + k)

end InformationReciprocal




namespace InformationReciprocalCurvature

theorem hasDerivAt_entropy_reciprocal (t : ℝ) (ht : 1 < t) :
    HasDerivAt (fun u : ℝ => Real.binEntropy (1 / u))
      (-Real.log (t - 1) / t ^ 2) t := by
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t - 1 ≠ 0 := by linarith
  have hi0 : (1 / t : ℝ) ≠ 0 := one_div_ne_zero ht0
  have hi1 : (1 / t : ℝ) ≠ 1 := by
    intro h
    have : (1 : ℝ) = t := by simpa using (div_eq_iff ht0).mp h
    linarith
  have heq : (1 : ℝ) - 1 / t = (t - 1) / t := by field_simp
  have hl : Real.log (1 - 1 / t) - Real.log (1 / t) = Real.log (t - 1) := by
    rw [heq, Real.log_div ht1 ht0, Real.log_div one_ne_zero ht0, Real.log_one]
    ring
  have hq : HasDerivAt (fun u : ℝ => 1 / u) (-1 / t ^ 2) t := by
    simpa [one_div, neg_div] using (hasDerivAt_inv ht0)
  have hd := (Real.hasDerivAt_binEntropy hi0 hi1).comp t hq
  rw [hl] at hd
  exact hd.congr_deriv (by ring)

theorem deriv_entropy_reciprocal (t : ℝ) (ht : 1 < t) :
    deriv (fun u : ℝ => Real.binEntropy (1 / u)) t =
      -Real.log (t - 1) / t ^ 2 :=
  (hasDerivAt_entropy_reciprocal t ht).deriv

theorem hasDerivAt_entropy_reciprocal_slope (t : ℝ) (ht : 1 < t) :
    HasDerivAt (fun u : ℝ => -Real.log (u - 1) / u ^ 2)
      ((2 / t ^ 3) * (Real.log (t - 1) - t / (2 * (t - 1)))) t := by
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t - 1 ≠ 0 := by linarith
  have hlog : HasDerivAt (fun u : ℝ => Real.log (u - 1)) (1 / (t - 1)) t := by
    simpa using ((hasDerivAt_id t).sub_const 1).log ht1
  have hd := hlog.neg.div ((hasDerivAt_id t).pow 2) (pow_ne_zero 2 ht0)
  apply hd.congr_deriv
  dsimp
  field_simp [ht0, ht1]
  ring

theorem deriv2_entropy_reciprocal (t : ℝ) (ht : 1 < t) :
    deriv (deriv (fun u : ℝ => Real.binEntropy (1 / u))) t =
      ((2 / t ^ 3) * (Real.log (t - 1) - t / (2 * (t - 1)))) := by
  have heq : deriv (fun u : ℝ => Real.binEntropy (1 / u)) =ᶠ[𝓝 t]
      (fun u : ℝ => -Real.log (u - 1) / u ^ 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    exact deriv_entropy_reciprocal u hu
  rw [heq.deriv_eq]
  exact (hasDerivAt_entropy_reciprocal_slope t ht).deriv

theorem hasDerivAt_curvature_ratio (t : ℝ) (ht : 1 < t) :
    HasDerivAt (fun u : ℝ => Real.log (u - 1) - u / (2 * (u - 1)))
      (1 / (t - 1) + 1 / (2 * (t - 1) ^ 2)) t := by
  have ht1 : t - 1 ≠ 0 := by linarith
  have hlog : HasDerivAt (fun u : ℝ => Real.log (u - 1)) (1 / (t - 1)) t := by
    simpa using ((hasDerivAt_id t).sub_const 1).log ht1
  have hd := hlog.sub ((hasDerivAt_id t).div
    (((hasDerivAt_id t).sub_const 1).const_mul 2) (mul_ne_zero two_ne_zero ht1))
  apply hd.congr_deriv
  dsimp
  field_simp [ht1]
  ring

theorem hasDerivAt_entropy_quadratic (eta x : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    HasDerivAt (fun u : ℝ => Real.binEntropy u + eta * u ^ 2 / 2)
      (Real.log (1 - x) - Real.log x + eta * x) x := by
  have hd := (Real.hasDerivAt_binEntropy hx0 hx1).add
    ((((hasDerivAt_id x).pow 2).const_mul eta).div_const 2)
  exact hd.congr_deriv (by dsimp; ring)

theorem hasDerivAt_entropy_quadratic_slope (eta x : ℝ)
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    HasDerivAt (fun u : ℝ => Real.log (1 - u) - Real.log u + eta * u)
      (-1 / (x * (1 - x)) + eta) x := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have hl : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1 / (1 - x)) x := by
    simpa using ((hasDerivAt_const x 1).sub (hasDerivAt_id x)).log h1x
  have hd := (hl.sub (Real.hasDerivAt_log hx0)).add ((hasDerivAt_id x).const_mul eta)
  apply hd.congr_deriv
  try dsimp
  field_simp [hx0, h1x]
  ring

theorem entropy_curvature_lower_bound (t x : ℝ) (ht : 5 ≤ t)
    (hx0 : 0 < x) (hxt : x ≤ 1 / t) :
    t ^ 2 / (t - 1) ≤ 1 / (x * (1 - x)) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  have hu : (1 / t : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) ht
  have hx1 : x < 1 := by linarith
  have hm := mul_nonneg (sub_nonneg.mpr hxt) (show 0 ≤ 1 - 1 / t - x by linarith)
  have hquad : x * (1 - x) ≤ (1 / t) * (1 - 1 / t) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hquad (show 0 ≤ t ^ 2 / (t - 1) by positivity)
  have heq : t ^ 2 / (t - 1) * ((1 / t) * (1 - 1 / t)) = 1 := by
    field_simp
  rw [heq] at hmul
  exact (le_div_iff₀ (mul_pos hx0 (sub_pos.mpr hx1))).2 hmul

theorem concaveOn_entropy_quadratic (t k : ℝ) (ht : 5 ≤ t) (hk : 1 ≤ k) :
    ConcaveOn ℝ (Icc (1 / (t + k + 1)) (1 / t))
      (fun x : ℝ => Real.binEntropy x + (t ^ 2 / (t - 1)) * x ^ 2 / 2) := by
  have ht0 : 0 < t := by linarith
  have hl0 : 0 < (1 / (t + k + 1) : ℝ) := one_div_pos.mpr (by linarith)
  have hu : (1 / t : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) ht
  have hmem : ∀ x ∈ interior (Icc (1 / (t + k + 1)) (1 / t)), 0 < x ∧ x < 1 := by
    intro x hx
    rw [interior_Icc] at hx
    exact ⟨lt_trans hl0 hx.1, by linarith [hx.2]⟩
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := fun x : ℝ => Real.log (1 - x) - Real.log x + (t ^ 2 / (t - 1)) * x)
    (f'' := fun x : ℝ => -1 / (x * (1 - x)) + t ^ 2 / (t - 1))
  · exact (Real.binEntropy_continuous.add (by fun_prop)).continuousOn
  · intro x hx
    exact (hasDerivAt_entropy_quadratic _ _ (hmem x hx).1.ne'
      (ne_of_lt (hmem x hx).2)).hasDerivWithinAt
  · intro x hx
    exact (hasDerivAt_entropy_quadratic_slope _ _ (hmem x hx).1.ne'
      (ne_of_lt (hmem x hx).2)).hasDerivWithinAt
  · intro x hx
    have hxt : x ≤ 1 / t := (interior_subset hx).2
    have hb := entropy_curvature_lower_bound t x ht (hmem x hx).1 hxt
    simpa only [neg_div, sub_eq_add_neg, add_comm] using sub_nonpos.mpr hb

theorem strictMonoOn_curvature_ratio :
    StrictMonoOn (fun u : ℝ => Real.log (u - 1) - u / (2 * (u - 1))) (Ioi 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun x hx => (hasDerivAt_curvature_ratio x hx).continuousAt.continuousWithinAt)
  intro x hx
  have hx1 : 1 < x := interior_subset hx
  rw [(hasDerivAt_curvature_ratio x hx1).deriv]
  have : 0 < x - 1 := by linarith
  positivity

theorem scaled_curvature_slope_eq (t : ℝ) (ht : 1 < t) :
    t * (1 / (t - 1) + 1 / (2 * (t - 1) ^ 2)) =
      1 + (3 / 2 : ℝ) * (1 / (t - 1)) + (1 / 2 : ℝ) * (1 / (t - 1) ^ 2) := by
  have ht1 : t - 1 ≠ 0 := by linarith
  field_simp [ht1]
  ring

theorem antitoneOn_scaled_curvature_slope :
    AntitoneOn (fun t : ℝ => t * (1 / (t - 1) + 1 / (2 * (t - 1) ^ 2))) (Ioi 1) := by
  intro x hx y hy hxy
  have hx1 : 0 < x - 1 := by linarith [show 1 < x from hx]
  have hy1 : 0 < y - 1 := by linarith [show 1 < y from hy]
  have hsq : (x - 1) ^ 2 ≤ (y - 1) ^ 2 := by nlinarith
  have h1 := one_div_le_one_div_of_le hx1 (sub_le_sub_right hxy 1)
  have h2 := one_div_le_one_div_of_le (sq_pos_of_pos hx1) hsq
  dsimp only
  rw [scaled_curvature_slope_eq x hx, scaled_curvature_slope_eq y hy]
  linarith

theorem curvature_slope_le_nine_thirtysecond (t : ℝ) (ht : 5 ≤ t) :
    1 / (t - 1) + 1 / (2 * (t - 1) ^ 2) ≤ (9 / 32 : ℝ) := by
  have ht1 : 4 ≤ t - 1 := by linarith
  have hsq : 16 ≤ (t - 1) ^ 2 := by nlinarith
  have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) ht1
  have h2 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 32)
    (show 32 ≤ 2 * (t - 1) ^ 2 by linarith)
  calc
    _ ≤ (1 / 4 : ℝ) + 1 / 32 := add_le_add h1 h2
    _ = 9 / 32 := by norm_num


end InformationReciprocalCurvature



namespace InformationReciprocalAnalytic

lemma concave_four_point_gap (f : ℝ → ℝ) (a b c d : ℝ)
    (hf : ConcaveOn ℝ (Icc d a) f)
    (hdb : d < b) (hba : b < a) (hdc : d < c) (hca : c ≤ a)
    (hwidth : c-d < a-b) :
    0 ≤ (f a-f d)/(a-d) - (f a-f b-f c+f d)/(a-b-(c-d)) := by
  have hda : d < a := hdb.trans hba
  have ha : a ∈ Icc d a := ⟨hda.le, le_rfl⟩
  have hd : d ∈ Icc d a := ⟨le_rfl, hda.le⟩
  have hb : b ∈ Icc d a := ⟨hdb.le,hba.le⟩
  have hc : c ∈ Icc d a := ⟨hdc.le,hca⟩
  have hfirst : slope f a b ≤ slope f a d :=
    hf.slope_anti ha ⟨hd, by simpa using hda.ne⟩ ⟨hb, by simpa using hba.ne⟩ hdb.le
  have hlast : slope f d a ≤ slope f d c :=
    hf.slope_anti hd ⟨hc, by simpa using hdc.ne'⟩ ⟨ha, by simpa using hda.ne'⟩ hca
  rw [slope_comm f a d, slope_comm f a b] at hfirst
  have hfirst' : (f a-f b)/(a-b) ≤ (f a-f d)/(a-d) := by
    simpa only [slope_def_field] using hfirst
  have hlast' : (f a-f d)/(a-d) ≤ (f c-f d)/(c-d) := by
    simpa only [slope_def_field] using hlast
  have hA : 0 < a-b := sub_pos.mpr hba
  have hB : 0 < c-d := sub_pos.mpr hdc
  have hD : 0 < a-b-(c-d) := sub_pos.mpr hwidth
  have hprod := (div_le_div_iff₀ hA hB).mp (hfirst'.trans hlast')
  have hmixed : (f a-f b-f c+f d)/(a-b-(c-d)) ≤ (f a-f b)/(a-b) := by
    apply (div_le_div_iff₀ hD hA).mpr
    nlinarith [hprod]
  exact sub_nonneg.mpr (hmixed.trans hfirst')
lemma reciprocal_mixed_eq (t k : ℝ) (ht : 0<t) (hk : 0<k) :
    (1/t-1/(t+1))-(1/(t+k)-1/(t+k+1)) =
      k*(k+2*t+1)/(t*(t+1)*(t+k)*(t+k+1)) := by
  have h1 : t+1 ≠ 0 := by positivity
  have h2 : t+k ≠ 0 := by positivity
  have h3 : t+k+1 ≠ 0 := by positivity
  field_simp
  ring
lemma reciprocal_mixed_pos (t k : ℝ) (ht : 0<t) (hk : 0<k) :
    0 < (1/t-1/(t+1))-(1/(t+k)-1/(t+k+1)) := by
  rw [reciprocal_mixed_eq t k ht hk]
  positivity
lemma quadratic_gap_eq (t k : ℝ) (ht : 0<t) (hk : 0<k) :
  ((-(1/t)^2/2)-(-(1/(t+k+1))^2/2))/(1/t-1/(t+k+1)) -
    (((-(1/t)^2/2)-(-(1/(t+1))^2/2))-
      ((-(1/(t+k))^2/2)-(-(1/(t+k+1))^2/2))) /
        ((1/t-1/(t+1))-(1/(t+k)-1/(t+k+1))) =
  (k^2+2*k*t+2*t^2+2*t+1)/(2*(k+t)*(t+1)*(k+2*t+1)) := by
  have h1 : t+1 ≠ 0 := by positivity
  have h2 : t+k ≠ 0 := by positivity
  have h3 : t+k+1 ≠ 0 := by positivity
  have h4 : t+k > 0 := by positivity
  have h5 : 0 < k+2*t+1 := by positivity
  have hl : 1/t-1/(t+k+1)= (k+1)/(t*(t+k+1)) := by field_simp; ring
  rw [reciprocal_mixed_eq t k ht hk,hl]
  field_simp
  ring
lemma quadratic_gap_lower (t k : ℝ) (ht : 0<t) (hk : 0<k) :
  2/(5*(t+1)) ≤ (k^2+2*k*t+2*t^2+2*t+1)/(2*(k+t)*(t+1)*(k+2*t+1)) := by
  have hden : 0 < 2*(k+t)*(t+1)*(k+2*t+1) := by positivity
  have hden2 : 0 < 5*(t+1) := by positivity
  apply (div_le_div_iff₀ hden2 hden).mpr
  nlinarith [sq_nonneg (k-t-2),sq_nonneg (t+1)]
lemma quadratic_scaled_gap_lower (t k : ℝ) (ht : 5 ≤ t) (hk : 0<k) :
    (2:ℝ)/5 ≤ (t^2/(t-1))*
      ((k^2+2*k*t+2*t^2+2*t+1)/(2*(k+t)*(t+1)*(k+2*t+1))) := by
  have ht0 : 0<t := by linarith
  have htm : 0<t-1 := by linarith
  have hp : 0<t+1 := by positivity
  have hη : 0 ≤ t^2/(t-1) := by positivity
  have hgap := mul_le_mul_of_nonneg_left (quadratic_gap_lower t k ht0 hk) hη
  have hbound : (2:ℝ)/5 ≤ (t^2/(t-1)) * (2/(5*(t+1))) := by
    have heq : (t^2/(t-1)) * (2/(5*(t+1))) = 2*t^2/((t-1)*(5*(t+1))) := by
      field_simp
    rw [heq]
    apply (div_le_div_iff₀ (by norm_num : (0:ℝ)<5) (by positivity : 0<(t-1)*(5*(t+1)))).mpr
    nlinarith
  exact hbound.trans hgap

lemma mixedQ_positive (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : 5 ≤ t) :
    0 < InformationReciprocal.mixedQ k t := by
  simpa only [InformationReciprocal.mixedQ, InformationReciprocal.firstQ] using
    reciprocal_mixed_pos t (k : ℝ) (by linarith) (by exact_mod_cast (show 0<k by omega))


lemma actual_entropy_gap_of_concavity (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : 5 ≤ t)
    (hconc : ConcaveOn ℝ (Icc (1/(t+k+1)) (1/t))
      (fun x : ℝ => Real.binEntropy x + (t^2/(t-1))*x^2/2)) :
    (2:ℝ)/5 ≤ InformationReciprocal.longH k t / InformationReciprocal.longQ k t -
      InformationReciprocal.mixedRatio k t := by
  have ht0 : 0<t := by linarith
  have hk0 : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have htp : 0<t+1 := by positivity
  have htk : 0<t+k := by positivity
  have htkp : 0<t+k+1 := by positivity
  have hdb : 1/(t+k+1) < 1/(t+1) := one_div_lt_one_div_of_lt htp (by linarith)
  have hba : 1/(t+1) < 1/t := one_div_lt_one_div_of_lt ht0 (by linarith)
  have hdc : 1/(t+k+1) < 1/(t+k) := one_div_lt_one_div_of_lt htk (by linarith)
  have hca : 1/(t+k) ≤ 1/t := one_div_le_one_div_of_le ht0 (by linarith)
  have hwidth : 1/(t+k)-1/(t+k+1) < 1/t-1/(t+1) := by
    linarith [reciprocal_mixed_pos t k ht0 hk0]
  have hgap := concave_four_point_gap
    (fun x : ℝ => Real.binEntropy x + (t^2/(t-1))*x^2/2)
    (1/t) (1/(t+1)) (1/(t+k)) (1/(t+k+1)) hconc hdb hba hdc hca hwidth
  have hquad := quadratic_gap_eq t k ht0 hk0
  have hscaled := quadratic_scaled_gap_lower t k ht hk0
  unfold InformationReciprocal.longH InformationReciprocal.longQ
    InformationReciprocal.mixedRatio InformationReciprocal.mixedH
    InformationReciprocal.mixedQ InformationReciprocal.firstH
    InformationReciprocal.firstQ InformationReciprocal.entropyReciprocal
  have hid :
    (Real.binEntropy (1/t)-Real.binEntropy (1/(t+k+1)))/(1/t-1/(t+k+1)) -
      ((Real.binEntropy (1/t)-Real.binEntropy (1/(t+1)))-
      (Real.binEntropy (1/(t+k))-Real.binEntropy (1/(t+k+1)))) /
      ((1/t-1/(t+1))-(1/(t+k)-1/(t+k+1))) =
    ((Real.binEntropy (1/t) + (t^2/(t-1))*(1/t)^2/2 -
      (Real.binEntropy (1/(t+k+1))+(t^2/(t-1))*(1/(t+k+1))^2/2)) /
      (1/t-1/(t+k+1)) -
      (Real.binEntropy (1/t)+(t^2/(t-1))*(1/t)^2/2-
        (Real.binEntropy (1/(t+1))+(t^2/(t-1))*(1/(t+1))^2/2)-
        (Real.binEntropy (1/(t+k))+(t^2/(t-1))*(1/(t+k))^2/2)+
        (Real.binEntropy (1/(t+k+1))+(t^2/(t-1))*(1/(t+k+1))^2/2)) /
        (1/t-1/(t+1)-(1/(t+k)-1/(t+k+1)))) +
      (t^2/(t-1)) * ((-(1/t)^2/2-(-(1/(t+k+1))^2/2))/(1/t-1/(t+k+1))-
        ((-(1/t)^2/2-(-(1/(t+1))^2/2))-
        (-(1/(t+k))^2/2-(-(1/(t+k+1))^2/2))) /
        (1/t-1/(t+1)-(1/(t+k)-1/(t+k+1)))) := by ring
  rw [hid,hquad]
  linarith [hgap,hscaled]

/-- Actual quantitative entropy-slope margin for the reciprocal channel. -/
theorem long_entropy_gap (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : 5 ≤ t) :
    (2:ℝ)/5 ≤ InformationReciprocal.longH k t / InformationReciprocal.longQ k t -
      InformationReciprocal.mixedRatio k t := by
  exact actual_entropy_gap_of_concavity k hk t ht
    (InformationReciprocalCurvature.concaveOn_entropy_quadratic t k ht (by exact_mod_cast hk))

end InformationReciprocalAnalytic




namespace InformationIntegralTrapezoid

theorem integral_linear_mul_second_derivative {a b : ℝ} {F F' F'' : ℝ → ℝ}
    (hcont : ContinuousOn F'' (uIcc a b))
    (hF : ∀ x ∈ uIcc a b, HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ uIcc a b, HasDerivAt F' (F'' x) x) :
    (∫ x in a..b, x * F'' x) =
      b * F' b - F b - (a * F' a - F a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    have hd := ((hasDerivAt_id x).mul (hF' x hx)).sub (hF x hx)
    exact hd.congr_deriv (by dsimp; ring)
  · exact (continuousOn_id.mul hcont).intervalIntegrable

theorem integral_reverse_linear_mul_second_derivative {a b : ℝ} (c : ℝ)
    {F F' F'' : ℝ → ℝ}
    (hcont : ContinuousOn F'' (uIcc a b))
    (hF : ∀ x ∈ uIcc a b, HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ uIcc a b, HasDerivAt F' (F'' x) x) :
    (∫ x in a..b, (c - x) * F'' x) =
      (c - b) * F' b + F b - ((c - a) * F' a + F a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    have hd := (((hasDerivAt_const x c).sub (hasDerivAt_id x)).mul
      (hF' x hx)).add (hF x hx)
    exact hd.congr_deriv (by dsimp; ring)
  · exact ((continuousOn_const.sub continuousOn_id).mul hcont).intervalIntegrable

theorem integral_second_derivative {a b : ℝ} {F' F'' : ℝ → ℝ}
    (hcont : ContinuousOn F'' (uIcc a b))
    (hF' : ∀ x ∈ uIcc a b, HasDerivAt F' (F'' x) x) :
    (∫ x in a..b, F'' x) = F' b - F' a := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF' hcont.intervalIntegrable

theorem trapezoid_peano_identity {k : ℝ} (hk : 1 ≤ k) {F F' F'' : ℝ → ℝ}
    (hcont : ContinuousOn F'' (Icc 0 (k + 1)))
    (hF : ∀ x ∈ Icc 0 (k + 1), HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ Icc 0 (k + 1), HasDerivAt F' (F'' x) x) :
    (∫ x in (0 : ℝ)..1, x * F'' x) + (∫ x in (1 : ℝ)..k, F'' x) +
      (∫ x in k..(k + 1), (k + 1 - x) * F'' x) =
        F 0 - F 1 - F k + F (k + 1) := by
  have h01 : uIcc (0 : ℝ) 1 ⊆ Icc 0 (k + 1) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    intro x hx
    exact ⟨hx.1, by linarith [hx.2]⟩
  have h1k : uIcc (1 : ℝ) k ⊆ Icc 0 (k + 1) := by
    rw [uIcc_of_le hk]
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hkk : uIcc k (k + 1) ⊆ Icc 0 (k + 1) := by
    rw [uIcc_of_le (by linarith : k ≤ k + 1)]
    intro x hx
    exact ⟨by linarith [hx.1], hx.2⟩
  rw [integral_linear_mul_second_derivative (hcont.mono h01)
    (fun x hx => hF x (h01 hx)) (fun x hx => hF' x (h01 hx)),
    integral_second_derivative (hcont.mono h1k) (fun x hx => hF' x (h1k hx)),
    integral_reverse_linear_mul_second_derivative (k + 1) (hcont.mono hkk)
      (fun x hx => hF x (hkk hx)) (fun x hx => hF' x (hkk hx))]
  ring

end InformationIntegralTrapezoid




namespace InformationReciprocalQ

theorem hasDerivAt_reciprocal_shift (t w : ℝ) (htw : t + w ≠ 0) :
    HasDerivAt (fun x : ℝ => 1 / (t + x)) (-1 / (t + w) ^ 2) w := by
  simpa only [one_div, zero_add, Pi.inv_apply, Pi.add_apply, id_eq] using
    (((hasDerivAt_const w t).add (hasDerivAt_id w)).fun_inv htw)

theorem hasDerivAt_reciprocal_shift_slope (t w : ℝ) (htw : t + w ≠ 0) :
    HasDerivAt (fun x : ℝ => -1 / (t + x) ^ 2) (2 / (t + w) ^ 3) w := by
  have hd := (hasDerivAt_const w (-1 : ℝ)).div
    (((hasDerivAt_const w t).add (hasDerivAt_id w)).pow 2) (pow_ne_zero 2 htw)
  apply hd.congr_deriv
  dsimp
  field_simp [htw]
  ring

end InformationReciprocalQ



namespace InformationActualPeano

theorem hasDerivAt_entropy_shift (t w : ℝ) (htw : 1 < t + w) :
    HasDerivAt (fun x : ℝ => Real.binEntropy (1 / (t + x)))
      (-Real.log (t + w - 1) / (t + w) ^ 2) w := by
  simpa only [Function.comp_def, zero_add, mul_one] using
    (InformationReciprocalCurvature.hasDerivAt_entropy_reciprocal (t + w) htw).comp w
      ((hasDerivAt_const w t).add (hasDerivAt_id w))

theorem hasDerivAt_entropy_shift_slope (t w : ℝ) (htw : 1 < t + w) :
    HasDerivAt (fun x : ℝ => -Real.log (t + x - 1) / (t + x) ^ 2)
      ((2 / (t + w) ^ 3) *
        (Real.log (t + w - 1) - (t + w) / (2 * (t + w - 1)))) w := by
  simpa only [Function.comp_def, zero_add, mul_one] using
    (InformationReciprocalCurvature.hasDerivAt_entropy_reciprocal_slope (t + w) htw).comp w
      ((hasDerivAt_const w t).add (hasDerivAt_id w))

theorem reciprocal_three_piece (t k : ℝ) (ht : 5 ≤ t) (hk : 1 ≤ k) :
    (∫ w in (0 : ℝ)..1, w * (2 / (t + w) ^ 3)) +
      (∫ w in (1 : ℝ)..k, 2 / (t + w) ^ 3) +
      (∫ w in k..(k + 1), (k + 1 - w) * (2 / (t + w) ^ 3)) =
        1 / t - 1 / (t + 1) - 1 / (t + k) + 1 / (t + k + 1) := by
  have htw : ∀ w ∈ Set.Icc 0 (k + 1), t + w ≠ 0 := by
    intro w hw
    linarith [hw.1]
  have hc : ContinuousOn (fun w : ℝ => 2 / (t + w) ^ 3) (Set.Icc 0 (k + 1)) :=
    continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 3)
      (fun w hw => pow_ne_zero 3 (htw w hw))
  simpa only [add_zero, add_assoc] using
    (InformationIntegralTrapezoid.trapezoid_peano_identity hk
      (F := fun w : ℝ => 1 / (t + w))
      (F' := fun w : ℝ => -1 / (t + w) ^ 2)
      (F'' := fun w : ℝ => 2 / (t + w) ^ 3) hc
      (fun w hw => InformationReciprocalQ.hasDerivAt_reciprocal_shift t w (htw w hw))
      (fun w hw => InformationReciprocalQ.hasDerivAt_reciprocal_shift_slope t w (htw w hw)))

theorem entropy_three_piece (t k : ℝ) (ht : 5 ≤ t) (hk : 1 ≤ k) :
    (∫ w in (0 : ℝ)..1, w * ((2 / (t + w) ^ 3) *
      (Real.log (t + w - 1) - (t + w) / (2 * (t + w - 1))))) +
    (∫ w in (1 : ℝ)..k, (2 / (t + w) ^ 3) *
      (Real.log (t + w - 1) - (t + w) / (2 * (t + w - 1)))) +
    (∫ w in k..(k + 1), (k + 1 - w) * ((2 / (t + w) ^ 3) *
      (Real.log (t + w - 1) - (t + w) / (2 * (t + w - 1))))) =
      Real.binEntropy (1 / t) - Real.binEntropy (1 / (t + 1)) -
        Real.binEntropy (1 / (t + k)) + Real.binEntropy (1 / (t + k + 1)) := by
  have htw : ∀ w ∈ Set.Icc 0 (k + 1), 1 < t + w := by
    intro w hw
    linarith [hw.1]
  have hb : ContinuousOn (fun w : ℝ => t + w) (Set.Icc 0 (k + 1)) :=
    continuousOn_const.add continuousOn_id
  have hs : ContinuousOn (fun w : ℝ => t + w - 1) (Set.Icc 0 (k + 1)) :=
    hb.sub continuousOn_const
  have hc : ContinuousOn (fun w : ℝ => (2 / (t + w) ^ 3) *
      (Real.log (t + w - 1) - (t + w) / (2 * (t + w - 1))))
      (Set.Icc 0 (k + 1)) := by
    apply ContinuousOn.mul
    · exact continuousOn_const.div (hb.pow 3)
        (fun w hw => pow_ne_zero 3 (by linarith [htw w hw]))
    · apply ContinuousOn.sub
      · exact hs.log (fun w hw => by linarith [htw w hw])
      · exact hb.div (continuousOn_const.mul hs)
          (fun w hw => mul_ne_zero two_ne_zero (by linarith [htw w hw]))
  simpa only [add_zero, add_assoc] using
    (InformationIntegralTrapezoid.trapezoid_peano_identity hk
      (F := fun w : ℝ => Real.binEntropy (1 / (t + w)))
      (F' := fun w : ℝ => -Real.log (t + w - 1) / (t + w) ^ 2)
      (F'' := fun w : ℝ => (2 / (t + w) ^ 3) *
        (Real.log (t + w - 1) - (t + w) / (2 * (t + w - 1)))) hc
      (fun w hw => hasDerivAt_entropy_shift t w (htw w hw))
      (fun w hw => hasDerivAt_entropy_shift_slope t w (htw w hw)))

end InformationActualPeano



namespace InformationIntegralMLR

theorem cross_difference_nonneg {a b : ℝ} {f g h : ℝ → ℝ}
    (hh : MonotoneOn h (Icc a b))
    (hcross : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      g x * f y ≤ f x * g y)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    0 ≤ (f x * g y - g x * f y) * (h y - h x) := by
  rcases le_total x y with hxy | hyx
  · exact mul_nonneg (sub_nonneg.mpr (hcross x hx y hy hxy))
      (sub_nonneg.mpr (hh hx hy hxy))
  · have hc := hcross y hy x hx hyx
    have hh' := hh hy hx hyx
    exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (by linarith)

theorem symmetrized_integral_identity {a b : ℝ} (hab : a ≤ b) {f g h : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hh : ContinuousOn h (Icc a b)) :
    (∫ x in a..b, ∫ y in a..b,
      (f x * g y - g x * f y) * (h y - h x)) =
      2 * ((∫ x in a..b, f x) * (∫ x in a..b, g x * h x) -
        (∫ x in a..b, g x) * (∫ x in a..b, f x * h x)) := by
  have hif : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have hig : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab
  have hifh : IntervalIntegrable (fun x => f x * h x) volume a b :=
    (hf.mul hh).intervalIntegrable_of_Icc hab
  have high : IntervalIntegrable (fun x => g x * h x) volume a b :=
    (hg.mul hh).intervalIntegrable_of_Icc hab
  have hi (x : ℝ) :
      (∫ y in a..b, (f x * g y - g x * f y) * (h y - h x)) =
        f x * (∫ y in a..b, g y * h y) - g x * (∫ y in a..b, f y * h y) -
          h x * (f x * (∫ y in a..b, g y) - g x * (∫ y in a..b, f y)) := by
    have heq : (fun y => (f x * g y - g x * f y) * (h y - h x)) =
        (fun y => (f x * (g y * h y) - g x * (f y * h y)) -
          h x * (f x * g y - g x * f y)) := by
      funext y
      ring
    rw [heq, intervalIntegral.integral_sub
      ((high.const_mul (f x)).sub (hifh.const_mul (g x)))
      (((hig.const_mul (f x)).sub (hif.const_mul (g x))).const_mul (h x))]
    rw [intervalIntegral.integral_sub (high.const_mul (f x)) (hifh.const_mul (g x))]
    simp only [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub (hig.const_mul (f x)) (hif.const_mul (g x))]
    simp only [intervalIntegral.integral_const_mul]
  have hout : (∫ x in a..b, ∫ y in a..b,
      (f x * g y - g x * f y) * (h y - h x)) =
      ∫ x in a..b,
        (f x * (∫ y in a..b, g y * h y) - g x * (∫ y in a..b, f y * h y)) -
          ((f x * h x) * (∫ y in a..b, g y) -
            (g x * h x) * (∫ y in a..b, f y)) := by
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [hi]
    ring
  rw [hout, intervalIntegral.integral_sub
    ((hif.mul_const _).sub (hig.mul_const _))
    ((hifh.mul_const _).sub (high.mul_const _)),
    intervalIntegral.integral_sub (hif.mul_const _) (hig.mul_const _),
    intervalIntegral.integral_sub (hifh.mul_const _) (high.mul_const _)]
  simp only [intervalIntegral.integral_mul_const]
  ring

theorem integral_cross_product_le {a b : ℝ} (hab : a ≤ b) {f g h : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hh : ContinuousOn h (Icc a b)) (hm : MonotoneOn h (Icc a b))
    (hcross : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      g x * f y ≤ f x * g y) :
    (∫ x in a..b, g x) * (∫ x in a..b, f x * h x) ≤
      (∫ x in a..b, f x) * (∫ x in a..b, g x * h x) := by
  have hnn : 0 ≤ (∫ x in a..b, ∫ y in a..b,
      (f x * g y - g x * f y) * (h y - h x)) := by
    apply intervalIntegral.integral_nonneg hab
    intro x hx
    apply intervalIntegral.integral_nonneg hab
    intro y hy
    exact cross_difference_nonneg hm hcross hx hy
  rw [symmetrized_integral_identity hab hf hg hh] at hnn
  linarith

theorem normalized_integral_le_of_cross {a b : ℝ} (hab : a ≤ b) {f g h : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hh : ContinuousOn h (Icc a b)) (hm : MonotoneOn h (Icc a b))
    (hcross : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      g x * f y ≤ f x * g y)
    (hfp : 0 < ∫ x in a..b, f x) (hgp : 0 < ∫ x in a..b, g x) :
    (∫ x in a..b, f x * h x) / (∫ x in a..b, f x) ≤
      (∫ x in a..b, g x * h x) / (∫ x in a..b, g x) := by
  apply (div_le_div_iff₀ hfp hgp).2
  simpa only [mul_comm] using integral_cross_product_le hab hf hg hh hm hcross

end InformationIntegralMLR





namespace InformationIntegralScaling

theorem reciprocal_cubic_change_variable (f h : ℝ → ℝ) (t K : ℝ) (ht : t ≠ 0) :
    (∫ w in (0 : ℝ)..K, f w / (t + w) ^ 3 * h (t + w)) =
      (1 / t ^ 2) * (∫ x in (0 : ℝ)..(K / t),
        f (t * x) / (1 + x) ^ 3 * h (t * (1 + x))) := by
  have hbound : t * (K / t) = K := by field_simp
  have hchange := intervalIntegral.smul_integral_comp_mul_left
    (a := (0 : ℝ)) (b := K / t) (fun w : ℝ => f w / (t + w) ^ 3 * h (t + w)) t
  simp only [smul_eq_mul, mul_zero, hbound] at hchange
  rw [← hchange]
  have heq : (fun x : ℝ => f (t * x) / (t + t * x) ^ 3 * h (t + t * x)) =
      (fun x : ℝ => (1 / t ^ 3) *
        (f (t * x) / (1 + x) ^ 3 * h (t * (1 + x)))) := by
    funext x
    rw [show t + t * x = t * (1 + x) by ring]
    by_cases hx : 1 + x = 0
    · simp [hx]
    · field_simp [ht, hx]
  rw [heq, intervalIntegral.integral_const_mul]
  field_simp [ht]

theorem reciprocal_cubic_density_change_variable (f : ℝ → ℝ) (t K : ℝ) (ht : t ≠ 0) :
    (∫ w in (0 : ℝ)..K, f w / (t + w) ^ 3) =
      (1 / t ^ 2) * (∫ x in (0 : ℝ)..(K / t), f (t * x) / (1 + x) ^ 3) := by
  simpa only [mul_one] using reciprocal_cubic_change_variable f (fun _ => 1) t K ht

end InformationIntegralScaling




namespace InformationIntegralBounds

theorem normalized_integral_mono {a b : ℝ} (hab : a ≤ b) {f h₁ h₂ : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hh₁ : ContinuousOn h₁ (Icc a b)) (hh₂ : ContinuousOn h₂ (Icc a b))
    (hfn : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hZ : 0 < ∫ x in a..b, f x)
    (h₁₂ : ∀ x ∈ Icc a b, h₁ x ≤ h₂ x) :
    (∫ x in a..b, f x * h₁ x) / (∫ x in a..b, f x) ≤
      (∫ x in a..b, f x * h₂ x) / (∫ x in a..b, f x) := by
  apply div_le_div_of_nonneg_right _ hZ.le
  exact intervalIntegral.integral_mono_on hab
    ((hf.mul hh₁).intervalIntegrable_of_Icc hab)
    ((hf.mul hh₂).intervalIntegrable_of_Icc hab)
    (fun x hx => mul_le_mul_of_nonneg_left (h₁₂ x hx) (hfn x hx))

theorem normalized_integral_sub_le {a b C : ℝ} (hab : a ≤ b) {f h₁ h₂ : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hh₁ : ContinuousOn h₁ (Icc a b)) (hh₂ : ContinuousOn h₂ (Icc a b))
    (hfn : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hZ : 0 < ∫ x in a..b, f x)
    (hC : ∀ x ∈ Icc a b, h₂ x - h₁ x ≤ C) :
    (∫ x in a..b, f x * h₂ x) / (∫ x in a..b, f x) -
      (∫ x in a..b, f x * h₁ x) / (∫ x in a..b, f x) ≤ C := by
  have hi : (∫ x in a..b, f x * (h₂ x - h₁ x)) ≤
      ∫ x in a..b, C * f x := by
    apply intervalIntegral.integral_mono_on hab
      ((hf.mul (hh₂.sub hh₁)).intervalIntegrable_of_Icc hab)
      ((hf.const_mul C).intervalIntegrable_of_Icc hab)
    intro x hx
    change f x * (h₂ x - h₁ x) ≤ C * f x
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hC x hx) (hfn x hx)
  have hi₁ : IntervalIntegrable (fun x => f x * h₁ x) volume a b :=
    (hf.mul hh₁).intervalIntegrable_of_Icc hab
  have hi₂ : IntervalIntegrable (fun x => f x * h₂ x) volume a b :=
    (hf.mul hh₂).intervalIntegrable_of_Icc hab
  have hlin : (∫ x in a..b, f x * (h₂ x - h₁ x)) =
      (∫ x in a..b, f x * h₂ x) - ∫ x in a..b, f x * h₁ x := by
    rw [← intervalIntegral.integral_sub hi₂ hi₁]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    ring
  rw [hlin, intervalIntegral.integral_const_mul] at hi
  rw [← sub_div]
  exact (div_le_iff₀ hZ).2 hi

theorem integral_zero_extension {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc a c))
    (hzero : ∀ x ∈ Icc b c, F x = 0) :
    (∫ x in a..c, F x) = ∫ x in a..b, F x := by
  have hab' : Icc a b ⊆ Icc a c := by
    intro x hx
    exact ⟨hx.1, hx.2.trans hbc⟩
  have hbc' : Icc b c ⊆ Icc a c := by
    intro x hx
    exact ⟨hab.trans hx.1, hx.2⟩
  have hiab : IntervalIntegrable F volume a b :=
    (hF.mono hab').intervalIntegrable_of_Icc hab
  have hibc : IntervalIntegrable F volume b c :=
    (hF.mono hbc').intervalIntegrable_of_Icc hbc
  have hi0 : (∫ x in b..c, F x) = 0 := by
    calc
      _ = ∫ x in b..c, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact hzero x (by simpa only [uIcc_of_le hbc] using hx)
      _ = 0 := by simp
  have hi := intervalIntegral.integral_add_adjacent_intervals hiab hibc
  rw [hi0, add_zero] at hi
  exact hi.symm

end InformationIntegralBounds



namespace InformationScaledTrapezoid

noncomputable def tau (K w : ℝ) : ℝ := max 0 (min w (min 1 (K - w)))

theorem continuous_tau (K : ℝ) : Continuous (tau K) := by
  unfold tau
  fun_prop

theorem tau_eq_zero_of_le (K w : ℝ) (h : K ≤ w) : tau K w = 0 := by
  unfold tau
  apply max_eq_left
  exact (min_le_right w (min 1 (K - w))).trans
    ((min_le_right 1 (K - w)).trans (sub_nonpos.mpr h))

theorem continuousOn_scaled_density (t K B : ℝ) :
    ContinuousOn (fun x : ℝ => tau K (t * x) / (1 + x) ^ 3) (Icc 0 B) := by
  apply ContinuousOn.div
  · exact ((continuous_tau K).comp (continuous_const.mul continuous_id)).continuousOn
  · exact (continuousOn_const.add continuousOn_id).pow 3
  · intro x hx
    exact pow_ne_zero 3 (by linarith [hx.1])

theorem continuousOn_scaled_weighted_density (t K B : ℝ) (ht : 5 ≤ t) :
    ContinuousOn (fun x : ℝ => tau K (t * x) / (1 + x) ^ 3 *
      (Real.log (t * (1 + x) - 1) -
        (t * (1 + x)) / (2 * (t * (1 + x) - 1)))) (Icc 0 B) := by
  have hb : ContinuousOn (fun x : ℝ => t * (1 + x)) (Icc 0 B) := by fun_prop
  have hs : ContinuousOn (fun x : ℝ => t * (1 + x) - 1) (Icc 0 B) :=
    hb.sub continuousOn_const
  have hn : ∀ x ∈ Icc 0 B, t * (1 + x) - 1 ≠ 0 := by
    intro x hx
    nlinarith [mul_nonneg (by linarith : 0 ≤ t) hx.1]
  apply (continuousOn_scaled_density t K B).mul
  exact (hs.log hn).sub (hb.div (continuousOn_const.mul hs)
    (fun x hx => mul_ne_zero two_ne_zero (hn x hx)))

theorem scaled_density_eq_zero (t K x : ℝ) (ht : 0 < t) (hx : K / t ≤ x) :
    tau K (t * x) / (1 + x) ^ 3 = 0 := by
  have hK : K ≤ t * x := by
    simpa only [mul_comm] using (div_le_iff₀ ht).mp hx
  rw [tau_eq_zero_of_le K (t * x) hK, zero_div]

theorem common_support_density_identity (t K B : ℝ) (ht : 5 ≤ t)
    (hK : 0 ≤ K) (hB : K / t ≤ B) :
    (∫ w in (0 : ℝ)..K, tau K w / (t + w) ^ 3) =
      (1 / t ^ 2) * (∫ x in (0 : ℝ)..B, tau K (t * x) / (1 + x) ^ 3) := by
  have ht0 : 0 < t := by linarith
  have hext := InformationIntegralBounds.integral_zero_extension
    (show (0 : ℝ) ≤ K / t by positivity) hB
    (continuousOn_scaled_density t K B)
    (fun x hx => scaled_density_eq_zero t K x ht0 hx.1)
  rw [hext]
  exact InformationIntegralScaling.reciprocal_cubic_density_change_variable (tau K) t K ht0.ne'

theorem common_support_weighted_identity (t K B : ℝ) (ht : 5 ≤ t)
    (hK : 0 ≤ K) (hB : K / t ≤ B) :
    (∫ w in (0 : ℝ)..K, tau K w / (t + w) ^ 3 *
      (Real.log (t + w - 1) - (t + w) / (2 * (t + w - 1)))) =
      (1 / t ^ 2) * (∫ x in (0 : ℝ)..B, tau K (t * x) / (1 + x) ^ 3 *
        (Real.log (t * (1 + x) - 1) -
          (t * (1 + x)) / (2 * (t * (1 + x) - 1)))) := by
  have ht0 : 0 < t := by linarith
  have hzero : ∀ x ∈ Icc (K / t) B,
      tau K (t * x) / (1 + x) ^ 3 *
      (Real.log (t * (1 + x) - 1) -
        (t * (1 + x)) / (2 * (t * (1 + x) - 1))) = 0 := by
    intro x hx
    rw [scaled_density_eq_zero t K x ht0 hx.1, zero_mul]
  have hext := InformationIntegralBounds.integral_zero_extension
    (show (0 : ℝ) ≤ K / t by positivity) hB
    (continuousOn_scaled_weighted_density t K B ht) hzero
  rw [hext]
  exact InformationIntegralScaling.reciprocal_cubic_change_variable (tau K)
    (fun u : ℝ => Real.log (u - 1) - u / (2 * (u - 1))) t K ht0.ne'

end InformationScaledTrapezoid





namespace InformationReciprocalRatio

/-- Compactly supported trapezoid cross-section of [0,1]×[0,k]. -/
def trapezoid (K w : ℝ) : ℝ := max 0 (min w (min 1 (K-w)))

lemma trapezoid_nonneg (K w : ℝ) : 0 ≤ trapezoid K w := le_max_left _ _

lemma trapezoid_eq_min (K w : ℝ) (hw : 0≤w) (hwK : w≤K) :
    trapezoid K w = min w (min 1 (K-w)) := by
  exact max_eq_right (le_min hw (le_min (by norm_num) (sub_nonneg.mpr hwK)))

lemma trapezoid_eq_zero_of_le (K w : ℝ) (hw : w≤0) : trapezoid K w=0 := by
  apply max_eq_left
  exact (min_le_left _ _).trans hw

lemma trapezoid_eq_zero_of_ge (K w : ℝ) (hw : K≤w) : trapezoid K w=0 := by
  apply max_eq_left
  exact (min_le_right _ _).trans ((min_le_right _ _).trans (sub_nonpos.mpr hw))

lemma min_three_choice (a b c : ℝ) :
    min a (min b c)=a ∨ min a (min b c)=b ∨ min a (min b c)=c := by
  rcases min_choice a (min b c) with h|h
  · exact Or.inl h
  · rcases min_choice b c with h'|h'
    · exact Or.inr (Or.inl (h.trans h'))
    · exact Or.inr (Or.inr (h.trans h'))

/-- Multiplicative log-concavity, in a form allowing zero support values. -/
theorem trapezoid_cross (K A B C D : ℝ)
    (hA : 0≤A) (hAB : A≤B) (hAC : A≤C) (hBD : B≤D) (hCD : C≤D)
    (hmul : A*D=B*C) :
    trapezoid K A * trapezoid K D ≤ trapezoid K B * trapezoid K C := by
  have hB : 0≤B := hA.trans hAB
  have hC : 0≤C := hA.trans hAC
  have hD : 0≤D := hB.trans hBD
  by_cases hDK : K≤D
  · rw [trapezoid_eq_zero_of_ge K D hDK,mul_zero]
    exact mul_nonneg (trapezoid_nonneg K B) (trapezoid_nonneg K C)
  have hDK' : D≤K := le_of_not_ge hDK
  have hAK : A≤K := (hAB.trans hBD).trans hDK'
  have hBK : B≤K := hBD.trans hDK'
  have hCK : C≤K := hCD.trans hDK'
  by_cases hAz : A=0
  · rw [hAz,trapezoid_eq_zero_of_le K 0 le_rfl,zero_mul]
    exact mul_nonneg (trapezoid_nonneg K B) (trapezoid_nonneg K C)
  have hAp : 0<A := lt_of_le_of_ne hA (Ne.symm hAz)
  have hsum : B+C ≤ A+D := by
    have hp := mul_nonneg (sub_nonneg.mpr hAB) (sub_nonneg.mpr hAC)
    have hp' : 0 ≤ A*(A+D-B-C) := by nlinarith [hp,hmul]
    nlinarith [hp']
  let α := trapezoid K A
  let δ := trapezoid K D
  have hα0 : 0≤α := trapezoid_nonneg K A
  have hδ0 : 0≤δ := trapezoid_nonneg K D
  have hαA : α≤A := by rw [show α=trapezoid K A from rfl,trapezoid_eq_min K A hA hAK]; exact min_le_left _ _
  have hα1 : α≤1 := by rw [show α=trapezoid K A from rfl,trapezoid_eq_min K A hA hAK]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hαK : α≤K-A := by rw [show α=trapezoid K A from rfl,trapezoid_eq_min K A hA hAK]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hδD : δ≤D := by rw [show δ=trapezoid K D from rfl,trapezoid_eq_min K D hD hDK']; exact min_le_left _ _
  have hδ1 : δ≤1 := by rw [show δ=trapezoid K D from rfl,trapezoid_eq_min K D hD hDK']; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδK : δ≤K-D := by rw [show δ=trapezoid K D from rfl,trapezoid_eq_min K D hD hDK']; exact (min_le_right _ _).trans (min_le_right _ _)
  have hAD := mul_le_mul hαA hδD hδ0 hA
  have hA1 := mul_le_mul hαA hδ1 hδ0 hA
  have h11 := mul_le_mul hα1 hδ1 hδ0 (by norm_num : (0:ℝ)≤1)
  have h1K := mul_le_mul hα1 hδK hδ0 (by norm_num : (0:ℝ)≤1)
  have hAK' := mul_le_mul hαA hδK hδ0 hA
  have hKK := mul_le_mul hαK hδK hδ0 (sub_nonneg.mpr hAK)
  have hb1 : α*δ≤B*1 := by nlinarith [hA1,hAB]
  have hc1 : α*δ≤1*C := by nlinarith [hA1,hAC]
  have hbc : α*δ≤B*C := by nlinarith [hAD,hmul]
  have hbKc : α*δ≤B*(K-C) := by nlinarith [hAK',hmul,mul_nonneg (sub_nonneg.mpr hAB) (show 0≤K by linarith)]
  have hKbC : α*δ≤(K-B)*C := by nlinarith [hAK',hmul,mul_nonneg (sub_nonneg.mpr hAC) (show 0≤K by linarith)]
  have h1Kc : α*δ≤1*(K-C) := by nlinarith [h1K,hCD]
  have hKb1 : α*δ≤(K-B)*1 := by nlinarith [h1K,hBD]
  have hKK' : α*δ≤(K-B)*(K-C) := by nlinarith [hKK,hmul,mul_nonneg (sub_nonneg.mpr hsum) (show 0≤K by linarith)]
  rw [trapezoid_eq_min K B hB hBK,trapezoid_eq_min K C hC hCK]
  rcases min_three_choice B 1 (K-B) with hb|hb|hb <;>
    rcases min_three_choice C 1 (K-C) with hc|hc|hc
  all_goals rw [hb,hc]
  all_goals first
    | exact hbc
    | exact hb1
    | exact hbKc
    | exact hc1
    | exact h11
    | exact h1Kc
    | exact hKbC
    | exact hKb1
    | exact hKK'

lemma continuous_trapezoid (K : ℝ) : Continuous (trapezoid K) := by
  unfold trapezoid
  fun_prop

lemma trapezoid_rising (k w : ℝ) (hk : 1≤k) (hw0 : 0≤w) (hw1 : w≤1) :
    trapezoid (k+1) w=w := by
  rw [trapezoid_eq_min (k+1) w hw0 (by linarith)]
  exact min_eq_left (le_min hw1 (by linarith))

lemma trapezoid_flat (k w : ℝ) (_hk : 1≤k) (hw1 : 1≤w) (hwk : w≤k) :
    trapezoid (k+1) w=1 := by
  rw [trapezoid_eq_min (k+1) w (by linarith) (by linarith)]
  rw [min_eq_left (by linarith : (1:ℝ)≤k+1-w),min_eq_right hw1]

lemma trapezoid_falling (k w : ℝ) (hk : 1≤k) (hwk : k≤w) (hwK : w≤k+1) :
    trapezoid (k+1) w=k+1-w := by
  rw [trapezoid_eq_min (k+1) w (by linarith) hwK]
  rw [min_eq_right (by linarith : k+1-w≤1),min_eq_right (by linarith : k+1-w≤w)]

theorem scaled_trapezoid_cross (K t1 t2 x y : ℝ)
    (ht1 : 0≤t1) (htt : t1≤t2) (hx : 0≤x) (hxy : x≤y) :
    trapezoid K (t1*x)*trapezoid K (t2*y) ≤
      trapezoid K (t2*x)*trapezoid K (t1*y) := by
  exact trapezoid_cross K (t1*x) (t2*x) (t1*y) (t2*y)
    (mul_nonneg ht1 hx) (mul_le_mul_of_nonneg_right htt hx)
    (mul_le_mul_of_nonneg_left hxy ht1)
    (mul_le_mul_of_nonneg_left hxy (ht1.trans htt))
    (mul_le_mul_of_nonneg_right htt (hx.trans hxy)) (by ring)

theorem reciprocal_weight_cross (K t1 t2 x y : ℝ)
    (ht1 : 0<t1) (htt : t1≤t2) (hx : 0≤x) (hxy : x≤y) :
    (trapezoid K x/(t2+x)^3)*(trapezoid K y/(t1+y)^3) ≤
      (trapezoid K x/(t1+x)^3)*(trapezoid K y/(t2+y)^3) := by
  have hy : 0≤y := hx.trans hxy
  have ht2 : 0<t2 := ht1.trans_le htt
  have ha : 0<(t1+x)*(t2+y) := by positivity
  have hb : 0<(t2+x)*(t1+y) := by positivity
  have hab : (t1+x)*(t2+y)≤(t2+x)*(t1+y) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htt) (sub_nonneg.mpr hxy)]
  have hpow : ((t1+x)*(t2+y))^3 ≤ ((t2+x)*(t1+y))^3 := by gcongr
  have hn : 0≤trapezoid K x*trapezoid K y :=
    mul_nonneg (trapezoid_nonneg K x) (trapezoid_nonneg K y)
  have hh := div_le_div_of_nonneg_left hn (pow_pos ha 3) hpow
  simpa only [div_mul_div_comm,←mul_pow] using hh

lemma trapezoid_integral_eq_pieces (k : ℝ) (hk : 1≤k) (F : ℝ→ℝ)
    (hcont : ContinuousOn F (Icc 0 (k+1))) :
    (∫ x in (0:ℝ)..(k+1), trapezoid (k+1) x * F x) =
    (∫ x in (0:ℝ)..1, x*F x) + (∫ x in (1:ℝ)..k, F x) +
      (∫ x in k..(k+1), (k+1-x)*F x) := by
  have hproduct := (continuous_trapezoid (k+1)).continuousOn.mul hcont
  have h01 : IntervalIntegrable (fun x=>trapezoid (k+1) x*F x) volume (0:ℝ) 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    exact hproduct.mono (by intro x hx; exact ⟨hx.1,by linarith [hx.2]⟩)
  have h1k : IntervalIntegrable (fun x=>trapezoid (k+1) x*F x) volume (1:ℝ) k := by
    apply ContinuousOn.intervalIntegrable_of_Icc hk
    exact hproduct.mono (by intro x hx; exact ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have h0k : IntervalIntegrable (fun x=>trapezoid (k+1) x*F x) volume (0:ℝ) k := h01.trans h1k
  have hkK : IntervalIntegrable (fun x=>trapezoid (k+1) x*F x) volume k (k+1) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by linarith)
    exact hproduct.mono (by intro x hx; exact ⟨by linarith [hx.1],hx.2⟩)
  rw [←intervalIntegral.integral_add_adjacent_intervals h0k hkK,
    ←intervalIntegral.integral_add_adjacent_intervals h01 h1k]
  apply congrArg₂ (·+·)
  · apply congrArg₂ (·+·)
    · apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hx
      dsimp only
      rw [trapezoid_rising k x hk hx.1 hx.2]
    · apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hk] at hx
      dsimp only
      rw [trapezoid_flat k x hk hx.1 hx.2,one_mul]
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith : k≤k+1)] at hx
    dsimp only
    rw [trapezoid_falling k x hk hx.1 hx.2]

lemma trapezoid_peano_identity (k : ℝ) (hk : 1≤k) (F F' F'' : ℝ→ℝ)
    (hcont : ContinuousOn F'' (Icc 0 (k+1)))
    (hF : ∀ x∈Icc 0 (k+1), HasDerivAt F (F' x) x)
    (hF' : ∀ x∈Icc 0 (k+1), HasDerivAt F' (F'' x) x) :
    (∫ x in (0:ℝ)..(k+1), trapezoid (k+1) x*F'' x) =
      F 0-F 1-F k+F (k+1) := by
  rw [trapezoid_integral_eq_pieces k hk F'' hcont]
  exact InformationIntegralTrapezoid.trapezoid_peano_identity hk hcont hF hF'

lemma rescaled_curvature_derivative (u x : ℝ) (hu : 5≤u) (hx : 0≤x) :
    HasDerivAt (fun v : ℝ => Real.log (v*(1+x)-1)-v*(1+x)/(2*(v*(1+x)-1)))
      ((1+x)*(1/(u*(1+x)-1)+1/(2*(u*(1+x)-1)^2))) u := by
  have hv : 1<u*(1+x) := by nlinarith
  have hd := (InformationReciprocalCurvature.hasDerivAt_curvature_ratio (u*(1+x)) hv).comp u
    ((hasDerivAt_id u).mul_const (1+x))
  simpa only [Function.comp_def,id_eq,one_mul,mul_comm] using hd

lemma rescaled_curvature_derivative_bound (u x : ℝ) (hu : 5≤u) (hx : 0≤x) :
    (1+x)*(1/(u*(1+x)-1)+1/(2*(u*(1+x)-1)^2)) ≤ (9:ℝ)/32 := by
  have hu1 : 1<u := by linarith
  have hv : 1<u*(1+x) := by nlinarith
  have hle : u≤u*(1+x) := by nlinarith
  have hanti := InformationReciprocalCurvature.antitoneOn_scaled_curvature_slope
    (show u∈Set.Ioi 1 from hu1) (show u*(1+x)∈Set.Ioi 1 from hv) hle
  have hb := InformationReciprocalCurvature.curvature_slope_le_nine_thirtysecond u hu
  have hi : (1+x)*(1/(u*(1+x)-1)+1/(2*(u*(1+x)-1)^2)) ≤
      1/(u-1)+1/(2*(u-1)^2) := by
    dsimp only at hanti
    nlinarith [hanti]
  exact hi.trans hb

lemma rescaled_curvature_increment (t1 t2 x : ℝ) (ht1 : 5≤t1) (htt : t1≤t2) (hx : 0≤x) :
    (Real.log (t2*(1+x)-1)-t2*(1+x)/(2*(t2*(1+x)-1))) -
      (Real.log (t1*(1+x)-1)-t1*(1+x)/(2*(t1*(1+x)-1))) ≤
      (9:ℝ)/32*(t2-t1) := by
  let f : ℝ→ℝ := fun v=>Real.log (v*(1+x)-1)-v*(1+x)/(2*(v*(1+x)-1))
  have hd : ∀u∈Icc t1 t2, HasDerivAt f
      ((1+x)*(1/(u*(1+x)-1)+1/(2*(u*(1+x)-1)^2))) u := by
    intro u hu
    exact rescaled_curvature_derivative u x (ht1.trans hu.1) hx
  exact (convex_Icc t1 t2).image_sub_le_mul_sub_of_deriv_le
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [(hd u (interior_subset hu)).deriv]
      exact rescaled_curvature_derivative_bound u x (ht1.trans (interior_subset hu).1) hx)
    t1 ⟨le_rfl,htt⟩ t2 ⟨htt,le_rfl⟩ htt

lemma reciprocal_weight_integral (t k : ℝ) (ht : 5≤t) (hk : 1≤k) :
    2*(∫ w in (0:ℝ)..(k+1), trapezoid (k+1) w/(t+w)^3) =
      1/t-1/(t+1)-1/(t+k)+1/(t+k+1) := by
  have hc : ContinuousOn (fun w : ℝ=>2/(t+w)^3) (Set.Icc 0 (k+1)) := by
    apply continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 3)
    intro w hw
    apply pow_ne_zero
    change t+w≠0
    linarith [hw.1]
  have hp := trapezoid_integral_eq_pieces k hk (fun w=>2/(t+w)^3) hc
  rw [InformationActualPeano.reciprocal_three_piece t k ht hk] at hp
  rw [←hp,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro w _
  dsimp only
  ring

lemma entropy_weight_integral (t k : ℝ) (ht : 5≤t) (hk : 1≤k) :
    2*(∫ w in (0:ℝ)..(k+1), (trapezoid (k+1) w/(t+w)^3)*
      (Real.log (t+w-1)-(t+w)/(2*(t+w-1)))) =
      Real.binEntropy (1/t)-Real.binEntropy (1/(t+1))-
        Real.binEntropy (1/(t+k))+Real.binEntropy (1/(t+k+1)) := by
  have htw : ∀ w ∈Set.Icc 0 (k+1), 1<t+w := by intro w hw; linarith [hw.1]
  have hb : ContinuousOn (fun w : ℝ=>t+w) (Set.Icc 0 (k+1)) :=
    continuousOn_const.add continuousOn_id
  have hs : ContinuousOn (fun w : ℝ=>t+w-1) (Set.Icc 0 (k+1)) :=
    hb.sub continuousOn_const
  have hc : ContinuousOn (fun w : ℝ=>(2/(t+w)^3)*
      (Real.log (t+w-1)-(t+w)/(2*(t+w-1)))) (Set.Icc 0 (k+1)) := by
    apply ContinuousOn.mul
    · exact continuousOn_const.div (hb.pow 3)
        (fun w hw=>pow_ne_zero 3 (by linarith [htw w hw]))
    · exact (hs.log (fun w hw=>by linarith [htw w hw])).sub
        (hb.div (continuousOn_const.mul hs)
          (fun w hw=>mul_ne_zero two_ne_zero (by linarith [htw w hw])))
  have hp := trapezoid_integral_eq_pieces k hk _ hc
  rw [InformationActualPeano.entropy_three_piece t k ht hk] at hp
  rw [←hp,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro w _
  dsimp only
  ring

lemma reciprocal_weight_integral_pos (t k : ℝ) (ht : 5≤t) (hk : 1≤k) :
    0 < ∫ w in (0:ℝ)..(k+1), trapezoid (k+1) w/(t+w)^3 := by
  have hp := InformationReciprocalAnalytic.reciprocal_mixed_pos t k (by linarith) (by linarith)
  have hi := reciprocal_weight_integral t k ht hk
  linarith

lemma mixedRatio_integral (k : ℕ) (hk : 1≤k) (t : ℝ) (ht : 5≤t) :
    InformationReciprocal.mixedRatio k t =
      (∫ w in (0:ℝ)..((k:ℝ)+1), (trapezoid ((k:ℝ)+1) w/(t+w)^3)*
        (Real.log (t+w-1)-(t+w)/(2*(t+w-1)))) /
      (∫ w in (0:ℝ)..((k:ℝ)+1), trapezoid ((k:ℝ)+1) w/(t+w)^3) := by
  have hkr : (1:ℝ)≤k := by exact_mod_cast hk
  have hq := reciprocal_weight_integral t k ht hkr
  have hh := entropy_weight_integral t k ht hkr
  unfold InformationReciprocal.mixedRatio InformationReciprocal.mixedH
    InformationReciprocal.mixedQ InformationReciprocal.firstH
    InformationReciprocal.firstQ InformationReciprocal.entropyReciprocal
  have heqQ : 1/t-1/(t+1)-(1/(t+k)-1/(t+k+1)) =
      2*(∫ w in (0:ℝ)..((k:ℝ)+1), trapezoid ((k:ℝ)+1) w/(t+w)^3) := by linarith
  have heqH : (Real.binEntropy (1/t)-Real.binEntropy (1/(t+1)))-
      (Real.binEntropy (1/(t+k))-Real.binEntropy (1/(t+k+1))) =
      2*(∫ w in (0:ℝ)..((k:ℝ)+1), (trapezoid ((k:ℝ)+1) w/(t+w)^3)*
        (Real.log (t+w-1)-(t+w)/(2*(t+w-1)))) := by linarith
  rw [heqQ,heqH]
  ring

lemma weight_continuousOn (t K : ℝ) (ht : 0<t) :
    ContinuousOn (fun w=>trapezoid K w/(t+w)^3) (Set.Icc 0 K) := by
  apply (continuous_trapezoid K).continuousOn.div
    ((continuousOn_const.add continuousOn_id).pow 3)
  intro w hw
  apply pow_ne_zero
  change t+w≠0
  linarith [hw.1]

lemma curvature_shift_continuousOn (t K : ℝ) (ht : 1<t) :
    ContinuousOn (fun w=>Real.log (t+w-1)-(t+w)/(2*(t+w-1))) (Set.Icc 0 K) := by
  have hb : ContinuousOn (fun w : ℝ=>t+w) (Set.Icc 0 K) :=
    continuousOn_const.add continuousOn_id
  have hs : ContinuousOn (fun w : ℝ=>t+w-1) (Set.Icc 0 K) := hb.sub continuousOn_const
  exact (hs.log (fun w hw=>by dsimp; linarith [hw.1])).sub
    (hb.div (continuousOn_const.mul hs)
      (fun w hw=>by dsimp; exact mul_ne_zero two_ne_zero (by linarith [hw.1])))

lemma curvature_shift_monotoneOn (t K : ℝ) (ht : 1<t) :
    MonotoneOn (fun w=>Real.log (t+w-1)-(t+w)/(2*(t+w-1))) (Set.Icc 0 K) := by
  intro x hx y hy hxy
  exact InformationReciprocalCurvature.strictMonoOn_curvature_ratio.monotoneOn
    (show t+x∈Set.Ioi 1 from (show 1<t+x by linarith [hx.1]))
    (show t+y∈Set.Ioi 1 from (show 1<t+y by linarith [hy.1])) (by linarith)

/-- Actual monotonicity of the reciprocal entropy mixed ratio. -/
theorem mixedRatio_mono (k : ℕ) (hk : 1≤k) (t1 t2 : ℝ)
    (ht1 : 5≤t1) (htt : t1≤t2) :
    InformationReciprocal.mixedRatio k t1 ≤ InformationReciprocal.mixedRatio k t2 := by
  let K : ℝ := k+1
  let w1 : ℝ→ℝ := fun w=>trapezoid K w/(t1+w)^3
  let w2 : ℝ→ℝ := fun w=>trapezoid K w/(t2+w)^3
  let h1 : ℝ→ℝ := fun w=>Real.log (t1+w-1)-(t1+w)/(2*(t1+w-1))
  let h2 : ℝ→ℝ := fun w=>Real.log (t2+w-1)-(t2+w)/(2*(t2+w-1))
  have ht2 : 5≤t2 := ht1.trans htt
  have hkr : (1:ℝ)≤k := by exact_mod_cast hk
  have hK : 0≤K := by dsimp [K]; positivity
  have hc1 : ContinuousOn w1 (Set.Icc 0 K) := weight_continuousOn t1 K (by linarith)
  have hc2 : ContinuousOn w2 (Set.Icc 0 K) := weight_continuousOn t2 K (by linarith)
  have hh1 : ContinuousOn h1 (Set.Icc 0 K) := curvature_shift_continuousOn t1 K (by linarith)
  have hh2 : ContinuousOn h2 (Set.Icc 0 K) := curvature_shift_continuousOn t2 K (by linarith)
  have hm1 : MonotoneOn h1 (Set.Icc 0 K) := curvature_shift_monotoneOn t1 K (by linarith)
  have hz1 : 0<∫ w in (0:ℝ)..K, w1 w := reciprocal_weight_integral_pos t1 k ht1 hkr
  have hz2 : 0<∫ w in (0:ℝ)..K, w2 w := reciprocal_weight_integral_pos t2 k ht2 hkr
  have hmlr : (∫ w in (0:ℝ)..K,w1 w*h1 w)/(∫ w in (0:ℝ)..K,w1 w) ≤
      (∫ w in (0:ℝ)..K,w2 w*h1 w)/(∫ w in (0:ℝ)..K,w2 w) := by
    apply InformationIntegralMLR.normalized_integral_le_of_cross hK hc1 hc2 hh1 hm1 _ hz1 hz2
    intro x hx y hy hxy
    exact reciprocal_weight_cross K t1 t2 x y (by linarith) htt hx.1 hxy
  have hip : (∫ w in (0:ℝ)..K,w2 w*h1 w) ≤ ∫ w in (0:ℝ)..K,w2 w*h2 w := by
    apply intervalIntegral.integral_mono_on hK
      ((hc2.mul hh1).intervalIntegrable_of_Icc hK)
      ((hc2.mul hh2).intervalIntegrable_of_Icc hK)
    intro w hw
    have hw2 : 0≤w2 w := by
      exact div_nonneg (trapezoid_nonneg K w) (pow_nonneg (by linarith [hw.1]) 3)
    apply mul_le_mul_of_nonneg_left _ hw2
    exact InformationReciprocalCurvature.strictMonoOn_curvature_ratio.monotoneOn
      (show t1+w∈Set.Ioi 1 from (show 1<t1+w by linarith [hw.1]))
      (show t2+w∈Set.Ioi 1 from (show 1<t2+w by linarith [hw.1])) (by linarith)
  have hlast := div_le_div_of_nonneg_right hip hz2.le
  rw [mixedRatio_integral k hk t1 ht1,mixedRatio_integral k hk t2 ht2]
  exact hmlr.trans hlast

lemma mixedRatio_scaled_integral (k : ℕ) (hk : 1≤k) (t B : ℝ) (ht : 5≤t)
    (hB : ((k:ℝ)+1)/t≤B) :
    InformationReciprocal.mixedRatio k t =
      (∫ x in (0:ℝ)..B, (trapezoid ((k:ℝ)+1) (t*x)/(1+x)^3)*
        (Real.log (t*(1+x)-1)-t*(1+x)/(2*(t*(1+x)-1)))) /
      (∫ x in (0:ℝ)..B, trapezoid ((k:ℝ)+1) (t*x)/(1+x)^3) := by
  have hK : (0:ℝ)≤(k:ℝ)+1 := by positivity
  have hq : (∫ w in (0:ℝ)..((k:ℝ)+1), trapezoid ((k:ℝ)+1) w/(t+w)^3) =
      (1/t^2)*(∫ x in (0:ℝ)..B, trapezoid ((k:ℝ)+1) (t*x)/(1+x)^3) :=
    InformationScaledTrapezoid.common_support_density_identity t ((k:ℝ)+1) B ht hK hB
  have hn : (∫ w in (0:ℝ)..((k:ℝ)+1), (trapezoid ((k:ℝ)+1) w/(t+w)^3)*
      (Real.log (t+w-1)-(t+w)/(2*(t+w-1)))) =
      (1/t^2)*(∫ x in (0:ℝ)..B, (trapezoid ((k:ℝ)+1) (t*x)/(1+x)^3)*
        (Real.log (t*(1+x)-1)-t*(1+x)/(2*(t*(1+x)-1)))) :=
    InformationScaledTrapezoid.common_support_weighted_identity t ((k:ℝ)+1) B ht hK hB
  rw [mixedRatio_integral k hk t ht,hn,hq]
  exact mul_div_mul_left _ _ (one_div_ne_zero (pow_ne_zero 2 (by linarith : t≠0)))

lemma scaled_weight_integral_pos (k : ℕ) (hk : 1≤k) (t B : ℝ) (ht : 5≤t)
    (hB : ((k:ℝ)+1)/t≤B) :
    0 < ∫ x in (0:ℝ)..B, trapezoid ((k:ℝ)+1) (t*x)/(1+x)^3 := by
  have hK : (0:ℝ)≤(k:ℝ)+1 := by positivity
  have hz := reciprocal_weight_integral_pos t k ht (by exact_mod_cast hk)
  have hq : (∫ w in (0:ℝ)..((k:ℝ)+1), trapezoid ((k:ℝ)+1) w/(t+w)^3) =
      (1/t^2)*(∫ x in (0:ℝ)..B, trapezoid ((k:ℝ)+1) (t*x)/(1+x)^3) :=
    InformationScaledTrapezoid.common_support_density_identity t ((k:ℝ)+1) B ht hK hB
  rw [hq] at hz
  have hfac : 0<(1/t^2:ℝ) := by
    have ht0 : 0<t := by linarith
    positivity
  rcases mul_pos_iff.mp hz with hp|hn
  · exact hp.2
  · linarith [hn.1]

lemma curvature_scaled_continuousOn (t B : ℝ) (ht : 5≤t) :
    ContinuousOn (fun x=>Real.log (t*(1+x)-1)-t*(1+x)/(2*(t*(1+x)-1))) (Set.Icc 0 B) := by
  have hb : ContinuousOn (fun x : ℝ=>t*(1+x)) (Set.Icc 0 B) := by fun_prop
  have hs : ContinuousOn (fun x : ℝ=>t*(1+x)-1) (Set.Icc 0 B) := hb.sub continuousOn_const
  have hn : ∀ x ∈Set.Icc 0 B,t*(1+x)-1≠0 := by
    intro x hx
    nlinarith [mul_nonneg (by linarith : 0≤t) hx.1]
  exact (hs.log hn).sub (hb.div (continuousOn_const.mul hs)
    (fun x hx=>mul_ne_zero two_ne_zero (hn x hx)))

lemma curvature_scaled_monotoneOn (t B : ℝ) (ht : 5≤t) :
    MonotoneOn (fun x=>Real.log (t*(1+x)-1)-t*(1+x)/(2*(t*(1+x)-1))) (Set.Icc 0 B) := by
  intro x hx y hy hxy
  exact InformationReciprocalCurvature.strictMonoOn_curvature_ratio.monotoneOn
    (show t*(1+x)∈Set.Ioi 1 from (show 1<t*(1+x) by nlinarith [mul_nonneg (by linarith : 0≤t) hx.1]))
    (show t*(1+y)∈Set.Ioi 1 from (show 1<t*(1+y) by nlinarith [mul_nonneg (by linarith : 0≤t) hy.1]))
    (mul_le_mul_of_nonneg_left (by linarith) (by linarith))

/-- Actual upper Lipschitz estimate, without equidistribution or stochastic-order hypotheses. -/
theorem mixedRatio_sub_le (k : ℕ) (hk : 1≤k) (t1 t2 : ℝ)
    (ht1 : 5≤t1) (htt : t1≤t2) :
    InformationReciprocal.mixedRatio k t2-InformationReciprocal.mixedRatio k t1 ≤
      (9:ℝ)/32*(t2-t1) := by
  let K : ℝ := k+1
  let B : ℝ := K/t1
  let w1 : ℝ→ℝ := fun x=>trapezoid K (t1*x)/(1+x)^3
  let w2 : ℝ→ℝ := fun x=>trapezoid K (t2*x)/(1+x)^3
  let h1 : ℝ→ℝ := fun x=>Real.log (t1*(1+x)-1)-t1*(1+x)/(2*(t1*(1+x)-1))
  let h2 : ℝ→ℝ := fun x=>Real.log (t2*(1+x)-1)-t2*(1+x)/(2*(t2*(1+x)-1))
  have ht2 : 5≤t2 := ht1.trans htt
  have ht10 : 0<t1 := by linarith
  have hK : 0≤K := by dsimp [K]; positivity
  have hB : 0≤B := div_nonneg hK ht10.le
  have hB1 : K/t1≤B := le_rfl
  have hB2 : K/t2≤B := div_le_div_of_nonneg_left hK ht10 htt
  have hc1 : ContinuousOn w1 (Set.Icc 0 B) := InformationScaledTrapezoid.continuousOn_scaled_density t1 K B
  have hc2 : ContinuousOn w2 (Set.Icc 0 B) := InformationScaledTrapezoid.continuousOn_scaled_density t2 K B
  have hh1 : ContinuousOn h1 (Set.Icc 0 B) := curvature_scaled_continuousOn t1 B ht1
  have hh2 : ContinuousOn h2 (Set.Icc 0 B) := curvature_scaled_continuousOn t2 B ht2
  have hm2 : MonotoneOn h2 (Set.Icc 0 B) := curvature_scaled_monotoneOn t2 B ht2
  have hz1 : 0<∫ x in (0:ℝ)..B,w1 x := scaled_weight_integral_pos k hk t1 B ht1 hB1
  have hz2 : 0<∫ x in (0:ℝ)..B,w2 x := scaled_weight_integral_pos k hk t2 B ht2 hB2
  have hmlr : (∫ x in (0:ℝ)..B,w2 x*h2 x)/(∫ x in (0:ℝ)..B,w2 x) ≤
      (∫ x in (0:ℝ)..B,w1 x*h2 x)/(∫ x in (0:ℝ)..B,w1 x) := by
    apply InformationIntegralMLR.normalized_integral_le_of_cross hB hc2 hc1 hh2 hm2 _ hz2 hz1
    intro x hx y hy hxy
    have hh := scaled_trapezoid_cross K t1 t2 x y ht10.le htt hx.1 hxy
    have hd : 0≤(1+x)^3*(1+y)^3 :=
      mul_nonneg (pow_nonneg (by linarith [hx.1]) 3) (pow_nonneg (by linarith [hy.1]) 3)
    have hr := div_le_div_of_nonneg_right hh hd
    simpa only [w1,w2,div_mul_div_comm] using hr
  have hdif : (∫ x in (0:ℝ)..B,w1 x*h2 x)/(∫ x in (0:ℝ)..B,w1 x)-
      (∫ x in (0:ℝ)..B,w1 x*h1 x)/(∫ x in (0:ℝ)..B,w1 x) ≤ (9:ℝ)/32*(t2-t1) := by
    have hfn : ∀ x∈Set.Icc 0 B, 0≤w1 x := by
      intro x hx
      exact div_nonneg (trapezoid_nonneg K (t1*x))
        (pow_nonneg (show (0:ℝ)≤1+x by linarith [hx.1]) 3)
    exact InformationIntegralBounds.normalized_integral_sub_le hB hc1 hh1 hh2 hfn hz1
      (fun x hx=>rescaled_curvature_increment t1 t2 x ht1 htt hx.1)
  rw [mixedRatio_scaled_integral k hk t2 B ht2 hB2,
    mixedRatio_scaled_integral k hk t1 B ht1 hB1]
  exact (sub_le_sub_right hmlr _).trans hdif

/-- Both quantitative bounds for the exact mixed entropy ratio. -/
theorem mixedRatio_bounds (k : ℕ) (hk : 1≤k) (t1 t2 : ℝ)
    (ht1 : 5≤t1) (htt : t1≤t2) :
    0 ≤ InformationReciprocal.mixedRatio k t2-InformationReciprocal.mixedRatio k t1 ∧
    InformationReciprocal.mixedRatio k t2-InformationReciprocal.mixedRatio k t1 ≤
      (9:ℝ)/32*(t2-t1) :=
  ⟨sub_nonneg.mpr (mixedRatio_mono k hk t1 t2 ht1 htt),mixedRatio_sub_le k hk t1 t2 ht1 htt⟩

end InformationReciprocalRatio



namespace InformationChannelKernels
open InformationReciprocal InformationReciprocalAnalytic

lemma firstQ_positive (t : ℝ) (ht : 0 < t) : 0 < firstQ t := by
  unfold firstQ
  exact sub_pos.mpr (one_div_lt_one_div_of_lt ht (by linarith))

lemma longQ_positive (k : ℕ) (t : ℝ) (ht : 0 < t) : 0 < longQ k t := by
  unfold longQ
  exact sub_pos.mpr (one_div_lt_one_div_of_lt ht (by have := Nat.cast_nonneg (α:=ℝ) k; linarith))

lemma longQ_div_mixedQ_lower (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : 5 ≤ t) :
    (t + 1) / 2 ≤ longQ k t / mixedQ k t := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ht0 : 0 < t := by linarith
  have htk : 0 < t + k := by positivity
  have htk1 : 0 < t + k + 1 := by positivity
  have hden : 0 < (k : ℝ) * ((k : ℝ) + 2*t+1) := by positivity
  have heq : longQ k t / mixedQ k t =
      ((k:ℝ)+1)*(t+1)*(t+k)/((k:ℝ)*(k+2*t+1)) := by
    unfold longQ mixedQ firstQ
    rw [reciprocal_mixed_eq t k ht0 hk0]
    field_simp
    ring
  rw [heq]
  apply (le_div_iff₀ hden).mpr
  nlinarith [mul_nonneg (show 0 ≤ t+1 by linarith)
    (show 0 ≤ (k:ℝ)^2 + k + 2*t by positivity)]

lemma kernelG1_div_eq (m k : ℕ) (hk : 1 ≤ k) (s : ℝ) (hs : 0 ≤ s) :
    kernelG1 m k s / mixedQ k (5+s) =
      (m:ℝ)-s + ((5+s)+1)*(((m:ℝ)+k+1)*(5+s)+(k:ℝ)*(k+1)) /
        ((k:ℝ)*(2*(5+s)+k+1)) := by
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ht : 0 < 5+s := by linarith
  unfold kernelG1 longQ
  unfold mixedQ
  rw [show firstQ (5+s)-firstQ (5+s+k) =
      (k:ℝ)*(k+2*(5+s)+1)/((5+s)*(5+s+1)*(5+s+k)*(5+s+k+1)) by
        exact reciprocal_mixed_eq (5+s) k ht hk0]
  unfold firstQ
  have h1 : (5+s)+1 ≠ 0 := by positivity
  have h2 : (5+s)+(k:ℝ) ≠ 0 := by positivity
  have h3 : (5+s)+(k:ℝ)+1 ≠ 0 := by positivity
  have h4 : (k:ℝ)+2*(5+s)+1 ≠ 0 := by positivity
  have h5 : 2*(5+s)+(k:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

lemma kernelG0_div_sub_kernelG1 (m k : ℕ) (hk : 1 ≤ k) (p s : ℝ) (hs : 0 ≤ s) :
    kernelG0 m k p (5+s) / mixedQ k (5+s) -
      kernelG1 m k s / mixedQ k (5+s) = s+1-p*((m:ℝ)+2) := by
  have hD : mixedQ k (5+s) ≠ 0 := ne_of_gt (mixedQ_positive k hk _ (by linarith))
  rw [← sub_div]
  apply (div_eq_iff hD).mpr
  unfold kernelG0 kernelG1 mixedQ firstQ longQ
  ring

lemma concave_four_slopes (f : ℝ → ℝ) (a b c d : ℝ)
    (hf : ConcaveOn ℝ (Icc d a) f)
    (hdb : d < b) (hba : b < a) (hdc : d < c) (hcb : c ≤ b)
    (hwidth : c-d < a-b) :
    let R := (f a-f b-f c+f d)/(a-b-(c-d))
    R ≤ (f a-f b)/(a-b) ∧ R ≤ (f c-f d)/(c-d) ∧
      R ≤ (f a-f c)/(a-c) ∧ R ≤ (f b-f d)/(b-d) := by
  dsimp only
  have hda : d < a := hdb.trans hba
  have hca : c < a := hcb.trans_lt hba
  have ha : a ∈ Icc d a := ⟨hda.le,le_rfl⟩
  have hd : d ∈ Icc d a := ⟨le_rfl,hda.le⟩
  have hb : b ∈ Icc d a := ⟨hdb.le,hba.le⟩
  have hc : c ∈ Icc d a := ⟨hdc.le,hca.le⟩
  have hfirst : slope f a b ≤ slope f a d :=
    hf.slope_anti ha ⟨hd, by simpa using hda.ne⟩ ⟨hb,by simpa using hba.ne⟩ hdb.le
  have hlast : slope f d a ≤ slope f d c :=
    hf.slope_anti hd ⟨hc,by simpa using hdc.ne'⟩ ⟨ha,by simpa using hda.ne'⟩ hca.le
  have hac : slope f a b ≤ slope f a c :=
    hf.slope_anti ha ⟨hc,by simpa using hca.ne⟩ ⟨hb,by simpa using hba.ne⟩ hcb
  have hbd : slope f d a ≤ slope f d b :=
    hf.slope_anti hd ⟨hb,by simpa using hdb.ne'⟩ ⟨ha,by simpa using hda.ne'⟩ hba.le
  rw [slope_comm f a d, slope_comm f a b] at hfirst
  rw [slope_comm f a b, slope_comm f a c] at hac
  simp only [slope_def_field] at hfirst hlast hac hbd
  have hA : 0 < a-b := sub_pos.mpr hba
  have hB : 0 < c-d := sub_pos.mpr hdc
  have hD : 0 < a-b-(c-d) := sub_pos.mpr hwidth
  have hprod := (div_le_div_iff₀ hA hB).mp (hfirst.trans hlast)
  have hmixed : (f a-f b-f c+f d)/(a-b-(c-d)) ≤ (f a-f b)/(a-b) := by
    apply (div_le_div_iff₀ hD hA).mpr
    nlinarith [hprod]
  exact ⟨hmixed,hmixed.trans (hfirst.trans hlast),hmixed.trans hac,hmixed.trans (hfirst.trans hbd)⟩

lemma entropy_slope_bounds (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : 5 ≤ t) :
    mixedRatio k t * firstQ t ≤ firstH t ∧
    mixedRatio k t * firstQ (t+k) ≤ firstH (t+k) ∧
    mixedRatio k t * (1/t-1/(t+k)) ≤ entropyReciprocal t-entropyReciprocal (t+k) ∧
    mixedRatio k t * (1/(t+1)-1/(t+k+1)) ≤ entropyReciprocal (t+1)-entropyReciprocal (t+k+1) := by
  have ht0 : 0<t := by linarith
  have hk0 : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hk1 : (1:ℝ)≤k := by exact_mod_cast hk
  have htp : 0<t+1 := by positivity
  have htk : 0<t+k := by positivity
  have htkp : 0<t+k+1 := by positivity
  have hdb : 1/(t+k+1) < 1/(t+1) := one_div_lt_one_div_of_lt htp (by linarith)
  have hba : 1/(t+1) < 1/t := one_div_lt_one_div_of_lt ht0 (by linarith)
  have hdc : 1/(t+k+1) < 1/(t+k) := one_div_lt_one_div_of_lt htk (by linarith)
  have hcb : 1/(t+k) ≤ 1/(t+1) := one_div_le_one_div_of_le htp (by linarith)
  have hwidth : 1/(t+k)-1/(t+k+1) < 1/t-1/(t+1) := by
    linarith [reciprocal_mixed_pos t k ht0 hk0]
  have hconc : ConcaveOn ℝ (Icc (1/(t+k+1)) (1/t)) Real.binEntropy :=
    Real.strictConcave_binEntropy.concaveOn.subset (by
      intro x hx
      exact ⟨(one_div_pos.mpr htkp).le.trans hx.1,
        hx.2.trans (by apply (div_le_iff₀ ht0).mpr; linarith)⟩) (convex_Icc _ _)
  have hb := concave_four_slopes Real.binEntropy (1/t) (1/(t+1))
    (1/(t+k)) (1/(t+k+1)) hconc hdb hba hdc hcb hwidth
  have hnum : Real.binEntropy (1/t)-Real.binEntropy (1/(t+1))-
      Real.binEntropy (1/(t+k))+Real.binEntropy (1/(t+k+1)) =
      Real.binEntropy (1/t)-Real.binEntropy (1/(t+1))-
        (Real.binEntropy (1/(t+k))-Real.binEntropy (1/(t+k+1))) := by ring
  rw [hnum] at hb
  have h0 : 0 < 1/t-1/(t+1) := sub_pos.mpr hba
  have h1 : 0 < 1/(t+k)-1/(t+k+1) := sub_pos.mpr hdc
  have h2 : 0 < 1/t-1/(t+k) := sub_pos.mpr (one_div_lt_one_div_of_lt ht0 (by linarith))
  have h3 : 0 < 1/(t+1)-1/(t+k+1) := sub_pos.mpr hdb
  unfold mixedRatio mixedH mixedQ firstH firstQ entropyReciprocal
  exact ⟨(le_div_iff₀ h0).mp hb.1,(le_div_iff₀ h1).mp hb.2.1,
    (le_div_iff₀ h2).mp hb.2.2.1,(le_div_iff₀ h3).mp hb.2.2.2⟩

lemma kernelJ1_gap (m k : ℕ) (hk : 1 ≤ k) (s : ℝ)
    (hs : 0 ≤ s) (hsm : s ≤ m) :
    (2/5:ℝ)*longQ k (5+s) ≤ kernelJ1 m k s-kernelG1 m k s*mixedRatio k (5+s) := by
  have hb := entropy_slope_bounds k hk (5+s) (by linarith)
  have hg := long_entropy_gap k hk (5+s) (by linarith)
  have hQ := longQ_positive k (5+s) (by linarith)
  have hg' := (le_div_iff₀ hQ).mp (show (2/5:ℝ)+mixedRatio k (5+s) ≤
    longH k (5+s)/longQ k (5+s) by linarith)
  have h0 := mul_le_mul_of_nonneg_left hb.1 (show 0≤(m:ℝ)-s by linarith)
  have h1 := mul_le_mul_of_nonneg_left hb.2.1 hs
  unfold kernelJ1 kernelG1
  nlinarith

lemma kernelJ0_gap (m k : ℕ) (hk : 1 ≤ k) (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : 5 ≤ t) :
    0 ≤ kernelJ0 m k p t-kernelG0 m k p t*mixedRatio k t := by
  have hb := entropy_slope_bounds k hk t ht
  have h0 := mul_le_mul_of_nonneg_left hb.1 (show 0≤((m:ℝ)+1)*(1-p) by positivity)
  have h1 := mul_le_mul_of_nonneg_left hb.2.1 (show 0≤((m:ℝ)+1)*p by positivity)
  have h2 := mul_le_mul_of_nonneg_left hb.2.2.1 (show 0≤1-p by linarith)
  have h3 := mul_le_mul_of_nonneg_left hb.2.2.2 hp
  unfold kernelJ0 kernelG0
  nlinarith

lemma rational_kernel_derivative (m k t : ℝ) (hk : 1 ≤ k) (ht : 5 ≤ t) :
    HasDerivAt (fun u : ℝ => m-u+(u+1)*((m+k+1)*u+k*(k+1))/(k*(2*u+k+1)))
      ((m+1-k)*(2*k*t+k+2*t^2+2*t+1)/(k*(k+2*t+1)^2)) t := by
  have hk0 : k ≠ 0 := by linarith
  have hden : k*(2*t+k+1) ≠ 0 := by positivity
  have hn := (((hasDerivAt_id t).add_const 1).mul
    (((hasDerivAt_id t).const_mul (m+k+1)).add_const (k*(k+1)))).div
    ((((hasDerivAt_id t).const_mul 2).add_const (k+1)).const_mul k) (by simpa only [id_eq, add_assoc] using hden)
  have hd := ((hasDerivAt_const t m).sub (hasDerivAt_id t)).add hn
  have hd' := hd.congr_of_eventuallyEq
    (f₁ := fun u : ℝ => m-u+(u+1)*((m+k+1)*u+k*(k+1))/(k*(2*u+k+1)))
    (Filter.Eventually.of_forall (fun u => by dsimp; simp only [add_assoc]))
  apply hd'.congr_deriv
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, id_eq]
  have hdk : k+2*t+1 ≠ 0 := by positivity
  have hdk' : 2*t+(k+1) ≠ 0 := by positivity
  field_simp
  ring

lemma rational_kernel_derivative_lower (m k t : ℝ) (hm : 0 ≤ m) (hk : 1 ≤ k) (ht : 5 ≤ t) :
    -(1/2:ℝ) ≤ (m+1-k)*(2*k*t+k+2*t^2+2*t+1)/(k*(k+2*t+1)^2) := by
  have hk0 : 0 < k := by linarith
  have hden : 0 < k*(k+2*t+1)^2 := by positivity
  apply (le_div_iff₀ hden).mpr
  have hA : 0 ≤ 2*k*t+k+2*t^2+2*t+1 := by positivity
  have h1 := mul_nonneg (show 0 ≤ m+1 by linarith) hA
  have h2 := mul_nonneg hk0.le (show 0 ≤ k^2-1 by nlinarith)
  nlinarith

lemma kernelG1_shift_monotone (m k : ℕ) (hk : 1 ≤ k) :
    MonotoneOn (fun s : ℝ => kernelG1 m k s / mixedQ k (5+s)+(1/2:ℝ)*s) (Ici 0) := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  let f : ℝ → ℝ := fun s => (m:ℝ)-s+
    ((5+s)+1)*(((m:ℝ)+k+1)*(5+s)+(k:ℝ)*(k+1)) / ((k:ℝ)*(2*(5+s)+k+1))+(1/2:ℝ)*s
  have hf : ∀ s ∈ Ici (0:ℝ),
      kernelG1 m k s / mixedQ k (5+s)+(1/2:ℝ)*s = f s := by
    intro s hs
    dsimp [f]
    rw [kernelG1_div_eq m k hk s hs]
  have hdf : ∀ s ∈ Ici (0:ℝ), HasDerivAt f
      (((m:ℝ)+1-k)*(2*(k:ℝ)*(5+s)+k+2*(5+s)^2+2*(5+s)+1)/
        ((k:ℝ)*(k+2*(5+s)+1)^2)+(1/2:ℝ)) s := by
    intro s hs
    have hs0 : 0 ≤ s := hs
    have hd := (rational_kernel_derivative (m:ℝ) k (5+s) hk1 (by linarith)).comp s
      ((hasDerivAt_const s 5).add (hasDerivAt_id s))
    have hd := hd.add_const 5
    have hd' := hd.add ((hasDerivAt_id s).const_mul (1/2:ℝ))
    have hdf := hd'.congr_of_eventuallyEq (f₁ := f)
      (Filter.Eventually.of_forall (fun u => by dsimp [f]; ring))
    exact hdf.congr_deriv (by ring)
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · intro s hs
      exact (hdf s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hdf s (interior_subset hs)).hasDerivWithinAt
    · intro s hs
      have hs0 : 0 ≤ s := interior_subset hs
      have h := rational_kernel_derivative_lower (m:ℝ) k (5+s) (Nat.cast_nonneg m) hk1
        (by linarith)
      linarith
  intro s hs t ht hst
  change kernelG1 m k s / mixedQ k (5+s)+(1/2:ℝ)*s ≤ kernelG1 m k t / mixedQ k (5+t)+(1/2:ℝ)*t
  rw [hf s hs,hf t ht]
  exact hm hs ht hst

lemma kernelG0_ratio_monotone (m k : ℕ) (hk : 1 ≤ k) (p : ℝ) :
    MonotoneOn (fun s : ℝ => kernelG0 m k p (5+s)/mixedQ k (5+s)) (Ici 0) := by
  intro s hs t ht hst
  have h1 := kernelG1_shift_monotone m k hk hs ht hst
  have h2 := kernelG0_div_sub_kernelG1 m k hk p s hs
  have h3 := kernelG0_div_sub_kernelG1 m k hk p t ht
  linarith

lemma kernelG1_positive (m k : ℕ) (s : ℝ) (hs : 0 ≤ s) (hsm : s ≤ m) :
    0 < kernelG1 m k s := by
  have h0 := longQ_positive k (5+s) (by linarith)
  have h1 := mul_nonneg (show 0≤(m:ℝ)-s by linarith) (firstQ_positive (5+s) (by linarith)).le
  have h2 := mul_nonneg hs (firstQ_positive (5+s+k) (by positivity)).le
  unfold kernelG1
  linarith

lemma kernelG0_positive (m k : ℕ) (hk : 1 ≤ k) (p t : ℝ) (hp : 0<p) (hp1 : p<1) (ht : 5≤t) :
    0 < kernelG0 m k p t := by
  have hk0 : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have ht0 : 0<t := by linarith
  have h0 : 0 < ((m:ℝ)+1)*((1-p)*firstQ t+p*firstQ (t+k)) := by
    have h1 := firstQ_positive t ht0
    have h2 := firstQ_positive (t+k) (by positivity)
    positivity
  have h1 : 0≤(1-p)*(1/t-1/(t+k)) := by
    apply mul_nonneg (by linarith)
    exact (sub_pos.mpr (one_div_lt_one_div_of_lt ht0 (by linarith))).le
  have h2 : 0≤p*(1/(t+1)-1/(t+k+1)) := by
    apply mul_nonneg hp.le
    exact (sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith) (by linarith))).le
  unfold kernelG0
  linarith

end InformationChannelKernels



namespace InformationFiniteCovariance

/-- The finite weighted covariance is one half of its symmetric pair sum. -/
lemma pair_sum_eq_two_covariance {ι : Type*} (s : Finset ι) (w f g : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i - f j) * (g i - g j)) =
      2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * f i * g i) -
        (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i)) := by
  classical
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s,
        ((w i * f i * g i) * w j + w i * (w j * f j * g j) -
          (w i * f i) * (w j * g j) - (w i * g i) * (w j * f j)) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring

lemma weighted_covariance_nonneg {ι : Type*} (s : Finset ι) (w f g : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hunit : ∑ i ∈ s, w i = 1)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ (f i - f j) * (g i - g j)) :
    0 ≤ (∑ i ∈ s, w i * f i * g i) -
      (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) := by
  have hp : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i - f j) * (g i - g j) := by
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    have h := mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (hpair i hi j hj)
    simpa only [mul_assoc] using h
  rw [pair_sum_eq_two_covariance, hunit, one_mul] at hp
  linarith

lemma weighted_covariance_nonpos {ι : Type*} (s : Finset ι) (w f g : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hunit : ∑ i ∈ s, w i = 1)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, (f i - f j) * (g i - g j) ≤ 0) :
    (∑ i ∈ s, w i * f i * g i) -
      (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) ≤ 0 := by
  have hp : (∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i - f j) * (g i - g j)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    apply Finset.sum_nonpos
    intro j hj
    have h := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw i hi) (hw j hj))
      (hpair i hi j hj)
    simpa only [mul_assoc] using h
  rw [pair_sum_eq_two_covariance, hunit, one_mul] at hp
  linarith

/-- Expanding a finite probability-weighted variance. -/
lemma weighted_variance_identity {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hunit : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * (f i - ∑ j ∈ s, w j * f j) ^ 2) =
      (∑ i ∈ s, w i * f i ^ 2) - (∑ i ∈ s, w i * f i) ^ 2 := by
  classical
  calc
    _ = ∑ i ∈ s,
        (w i * f i ^ 2 - 2 * (∑ j ∈ s, w j * f j) * (w i * f i) +
          w i * (∑ j ∈ s, w j * f j) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, ← Finset.sum_mul, hunit]
      ring

end InformationFiniteCovariance



namespace InformationShiftedULC

lemma birth_shift_sum (m : ℕ) (w beta f : ℕ → ℝ)
    (hrec : ∀ s < m, w s * beta s = ((s : ℝ) + 4) * w (s + 1))
    (hend : beta m = 0) :
    (∑ s ∈ range (m + 1), w s * beta s * f s) =
      ∑ s ∈ range m, ((s : ℝ) + 4) * w (s + 1) * f s := by
  rw [sum_range_succ]
  simp only [hend, mul_zero, zero_mul, add_zero]
  apply sum_congr rfl
  intro s hs
  rw [hrec s (mem_range.mp hs)]

lemma beta_first_moment_identity (m : ℕ) (w beta : ℕ → ℝ)
    (hunit : ∑ s ∈ range (m + 1), w s = 1)
    (hrec : ∀ s < m, w s * beta s = ((s : ℝ) + 4) * w (s + 1))
    (hend : beta m = 0) :
    (∑ s ∈ range (m + 1), w s * beta s) =
      (∑ s ∈ range (m + 1), w s * (s : ℝ)) + 3 - 3 * w 0 := by
  have hbirth := birth_shift_sum m w beta (fun _ => 1) hrec hend
  simp only [mul_one] at hbirth
  have hshift : (∑ s ∈ range (m + 1), w s * ((s : ℝ) + 3)) =
      (∑ s ∈ range m, ((s : ℝ) + 4) * w (s + 1)) + 3 * w 0 := by
    rw [sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add]
    congr 1
    · apply sum_congr rfl
      intro s _
      ring
    · ring
  have hexpand : (∑ s ∈ range (m + 1), w s * ((s : ℝ) + 3)) =
      (∑ s ∈ range (m + 1), w s * (s : ℝ)) + 3 := by
    simp_rw [mul_add, sum_add_distrib]
    rw [← sum_mul, hunit, one_mul]
  linarith

lemma beta_second_moment_identity (m : ℕ) (w beta : ℕ → ℝ)
    (hunit : ∑ s ∈ range (m + 1), w s = 1)
    (hrec : ∀ s < m, w s * beta s = ((s : ℝ) + 4) * w (s + 1))
    (hend : beta m = 0) :
    (∑ s ∈ range (m + 1), w s * (s : ℝ) * beta s) =
      (∑ s ∈ range (m + 1), w s * (s : ℝ) ^ 2) +
        2 * (∑ s ∈ range (m + 1), w s * (s : ℝ)) - 3 + 3 * w 0 := by
  have hbirth := birth_shift_sum m w beta (fun s => (s : ℝ)) hrec hend
  have hcomm : (∑ s ∈ range (m + 1), w s * (s : ℝ) * beta s) =
      ∑ s ∈ range m, ((s : ℝ) + 4) * w (s + 1) * (s : ℝ) := by
    rw [← hbirth]
    apply sum_congr rfl
    intro s _
    ring
  have hshift : (∑ s ∈ range (m + 1),
      w s * ((s : ℝ) ^ 2 + 2 * (s : ℝ) - 3)) =
      (∑ s ∈ range m, ((s : ℝ) + 4) * w (s + 1) * (s : ℝ)) - 3 * w 0 := by
    rw [sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero, zero_sub]
    have hterms : (∑ s ∈ range m, w (s + 1) *
        (((s : ℝ) + 1) ^ 2 + 2 * ((s : ℝ) + 1) - 3)) =
        ∑ s ∈ range m, ((s : ℝ) + 4) * w (s + 1) * (s : ℝ) := by
      apply sum_congr rfl
      intro s _
      ring
    rw [hterms]
    ring
  have hexpand : (∑ s ∈ range (m + 1),
      w s * ((s : ℝ) ^ 2 + 2 * (s : ℝ) - 3)) =
      (∑ s ∈ range (m + 1), w s * (s : ℝ) ^ 2) +
        2 * (∑ s ∈ range (m + 1), w s * (s : ℝ)) - 3 := by
    simp_rw [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
    rw [← sum_mul, hunit, one_mul]
    congr 1
    rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro s _
    ring
  linarith

lemma birth_covariance_identity (m : ℕ) (w beta : ℕ → ℝ)
    (hunit : ∑ s ∈ range (m + 1), w s = 1)
    (hrec : ∀ s < m, w s * beta s = ((s : ℝ) + 4) * w (s + 1))
    (hend : beta m = 0) :
    (∑ s ∈ range (m + 1), w s * (s : ℝ) * beta s) -
        (∑ s ∈ range (m + 1), w s * (s : ℝ)) *
          (∑ s ∈ range (m + 1), w s * beta s) =
      (∑ s ∈ range (m + 1), w s * (s : ℝ) ^ 2) -
        (∑ s ∈ range (m + 1), w s * (s : ℝ)) ^ 2 -
        (∑ s ∈ range (m + 1), w s * (s : ℝ)) - 3 +
        3 * w 0 * (1 + ∑ s ∈ range (m + 1), w s * (s : ℝ)) := by
  rw [beta_first_moment_identity m w beta hunit hrec hend,
    beta_second_moment_identity m w beta hunit hrec hend]
  ring

theorem shifted_ulc_variance_le_mean_add_three (m : ℕ) (w beta : ℕ → ℝ)
    (hw : ∀ s ≤ m, 0 ≤ w s)
    (hunit : ∑ s ∈ range (m + 1), w s = 1)
    (hanti : AntitoneOn beta (Set.Icc 0 m))
    (hrec : ∀ s < m, w s * beta s = ((s : ℝ) + 4) * w (s + 1))
    (hend : beta m = 0) :
    (∑ s ∈ range (m + 1),
      w s * ((s : ℝ) - ∑ t ∈ range (m + 1), w t * (t : ℝ)) ^ 2) ≤
      (∑ s ∈ range (m + 1), w s * (s : ℝ)) + 3 := by
  have hweights : ∀ s ∈ range (m + 1), 0 ≤ w s :=
    fun s hs => hw s (Nat.le_of_lt_succ (mem_range.mp hs))
  have hpair : ∀ i ∈ range (m + 1), ∀ j ∈ range (m + 1),
      ((i : ℝ) - (j : ℝ)) * (beta i - beta j) ≤ 0 := by
    intro i hi j hj
    have him : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
    have hjm : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
    rcases le_total i j with hij | hji
    · exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (Nat.cast_le.mpr hij))
        (sub_nonneg.mpr (hanti ⟨Nat.zero_le _, him⟩ ⟨Nat.zero_le _, hjm⟩ hij))
    · exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (Nat.cast_le.mpr hji))
        (sub_nonpos.mpr (hanti ⟨Nat.zero_le _, hjm⟩ ⟨Nat.zero_le _, him⟩ hji))
  have hcov := InformationFiniteCovariance.weighted_covariance_nonpos
    (range (m + 1)) w (fun s => (s : ℝ)) beta hweights hunit hpair
  rw [birth_covariance_identity m w beta hunit hrec hend] at hcov
  rw [InformationFiniteCovariance.weighted_variance_identity
    (range (m + 1)) w (fun s => (s : ℝ)) hunit]
  have hmean : 0 ≤ ∑ s ∈ range (m + 1), w s * (s : ℝ) := by
    apply sum_nonneg
    intro s hs
    exact mul_nonneg (hweights s hs) (Nat.cast_nonneg _)
  have hboundary : 0 ≤ 3 * w 0 *
      (1 + ∑ s ∈ range (m + 1), w s * (s : ℝ)) := by
    exact mul_nonneg (mul_nonneg (by norm_num) (hw 0 (Nat.zero_le m)))
      (by linarith)
  linarith

end InformationShiftedULC



namespace InformationReciprocalVariance

open InformationReciprocal

theorem mixedQ_eq_rational (k : ℕ) (t : ℝ) (ht : 0 < t) :
    mixedQ k t = (k : ℝ) * (2 * t + k + 1) /
      (t * (t + 1) * (t + k) * (t + k + 1)) := by
  unfold mixedQ firstQ
  have ht0 : t ≠ 0 := ne_of_gt ht
  have ht1 : t + 1 ≠ 0 := by positivity
  have htk : t + (k : ℝ) ≠ 0 := by positivity
  have htk1 : t + (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem mixedQ_pos (k : ℕ) (t : ℝ) (hk : 0 < k) (ht : 0 < t) :
    0 < mixedQ k t := by
  rw [mixedQ_eq_rational k t ht]
  positivity

theorem binomialWeight_nonneg (m s : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomialWeight m s p := by
  unfold binomialWeight
  positivity

theorem tiltNormalizer_pos (m k : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hk : 0 < k) : 0 < tiltNormalizer m k p := by
  unfold tiltNormalizer expectation weightedMean
  apply Finset.sum_pos'
  · intro s hs
    exact mul_nonneg (binomialWeight_nonneg m s p hp.le hp1.le)
      (mixedQ_pos k (5 + (s : ℝ)) hk (by positivity)).le
  · refine ⟨0, by simp, ?_⟩
    apply mul_pos
    · simp only [binomialWeight, Nat.choose_zero_right, Nat.cast_one, pow_zero,
        mul_one, one_mul, Nat.sub_zero]
      exact pow_pos (sub_pos.mpr hp1) _
    · simpa only [Nat.cast_zero] using mixedQ_pos k (5 + (0 : ℝ)) hk (by norm_num)

theorem tiltWeight_nonneg (m k : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hk : 0 < k) (s : ℕ) : 0 ≤ tiltWeight m k p s := by
  unfold tiltWeight
  exact div_nonneg
    (mul_nonneg (binomialWeight_nonneg m s p hp.le hp1.le)
      (mixedQ_pos k (5 + (s : ℝ)) hk (by positivity)).le)
    (tiltNormalizer_pos m k p hp hp1 hk).le

theorem sum_tiltWeight (m k : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hk : 0 < k) : ∑ s ∈ Finset.range (m + 1), tiltWeight m k p s = 1 := by
  simp only [tiltWeight, ← Finset.sum_div]
  change tiltNormalizer m k p / tiltNormalizer m k p = 1
  exact div_self (ne_of_gt (tiltNormalizer_pos m k p hp hp1 hk))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem reciprocal_ratio_step (s k : ℝ) (hs : 0 ≤ s) (hk : 0 ≤ k) :
    ((s + 5) * (s + 6) * (s + k + 6) * (2 * s + k + 15)) /
        ((s + 2) * (s + 8) * (s + k + 8) * (2 * s + k + 13)) ≤
      ((s + 4) * (s + 5) * (s + k + 5) * (2 * s + k + 13)) /
        ((s + 1) * (s + 7) * (s + k + 7) * (2 * s + k + 11)) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hpoly : 0 ≤ (s + 5) *
      (k ^ 4 * s + 22 * k ^ 4 + 6 * k ^ 3 * s ^ 2 + 171 * k ^ 3 * s +
       858 * k ^ 3 + 15 * k ^ 2 * s ^ 3 + 483 * k ^ 2 * s ^ 2 +
       4375 * k ^ 2 * s + 12118 * k ^ 2 + 12 * k * s ^ 4 +
       498 * k * s ^ 3 + 6660 * k * s ^ 2 + 36501 * k * s +
       71214 * k + 84 * s ^ 4 + 2175 * s ^ 3 + 20979 * s ^ 2 +
       89320 * s + 141580) := by positivity
  nlinarith only [hpoly]

theorem binomialWeight_birth (m s : ℕ) (p : ℝ) (hs : s < m) :
    binomialWeight m s p * ((m : ℝ) - s) * p =
      ((s : ℝ) + 1) * binomialWeight m (s + 1) p * (1 - p) := by
  have hc := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq m s)
  push_cast [Nat.cast_sub hs.le] at hc
  have hpow : m - s = m - (s + 1) + 1 := by omega
  unfold binomialWeight
  rw [hpow, pow_succ]
  simp only [pow_succ]
  calc
    _ = ((m.choose s : ℝ) * ((m : ℝ) - s)) *
      (p ^ s * p) * ((1 - p) ^ (m - (s + 1)) * (1 - p)) := by ring
    _ = _ := by rw [← hc]; ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem mixedQ_ratio_identity (k : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    mixedQ k (5 + s) *
      (((s + 4) * (s + 5) * (s + k + 5) * (2 * s + k + 13)) /
        ((s + 1) * (s + 7) * (s + k + 7) * (2 * s + k + 11))) * (s + 1) =
      (s + 4) * mixedQ k (5 + (s + 1)) := by
  rw [mixedQ_eq_rational k (5 + s) (by positivity),
    mixedQ_eq_rational k (5 + (s + 1)) (by positivity)]
  field_simp
  ring

theorem reciprocal_ratio_antitone (k : ℕ) :
    Antitone (fun s : ℕ =>
      (((s : ℝ) + 4) * (s + 5) * (s + k + 5) * (2 * s + k + 13)) /
        ((s + 1) * (s + 7) * (s + k + 7) * (2 * s + k + 11))) := by
  apply antitone_nat_of_succ_le
  intro s
  convert reciprocal_ratio_step (s : ℝ) (k : ℝ)
    (Nat.cast_nonneg s) (Nat.cast_nonneg k) using 1
  · rfl
  · push_cast
    ring

theorem tilt_birth (m k s : ℕ) (p : ℝ) (hp1 : p < 1) (hs : s < m) :
    tiltWeight m k p s *
      ((((m : ℝ) - s) * p / (1 - p)) *
        ((((s : ℝ) + 4) * (s + 5) * (s + k + 5) * (2 * s + k + 13)) /
          ((s + 1) * (s + 7) * (s + k + 7) * (2 * s + k + 11)))) =
      ((s : ℝ) + 4) * tiltWeight m k p (s + 1) := by
  let R : ℝ :=
    ((((s : ℝ) + 4) * (s + 5) * (s + k + 5) * (2 * s + k + 13)) /
      ((s + 1) * (s + 7) * (s + k + 7) * (2 * s + k + 11)))
  have hb : binomialWeight m s p * (((m : ℝ) - s) * p / (1 - p)) =
      ((s : ℝ) + 1) * binomialWeight m (s + 1) p := by
    rw [← mul_div_assoc]
    apply (div_eq_iff (ne_of_gt (sub_pos.mpr hp1))).2
    simpa only [mul_assoc] using binomialWeight_birth m s p hs
  have hD : mixedQ k (5 + (s : ℝ)) * R * ((s : ℝ) + 1) =
      ((s : ℝ) + 4) * mixedQ k (5 + ((s : ℝ) + 1)) :=
    mixedQ_ratio_identity k (s : ℝ) (Nat.cast_nonneg s)
  change tiltWeight m k p s * ((((m : ℝ) - s) * p / (1 - p)) * R) = _
  unfold tiltWeight
  simp only [Nat.cast_add, Nat.cast_one]
  calc
    _ = (binomialWeight m s p * (((m : ℝ) - s) * p / (1 - p))) *
        (mixedQ k (5 + (s : ℝ)) * R) / tiltNormalizer m k p := by ring
    _ = (((s : ℝ) + 1) * binomialWeight m (s + 1) p) *
        (mixedQ k (5 + (s : ℝ)) * R) / tiltNormalizer m k p := by rw [hb]
    _ = binomialWeight m (s + 1) p *
        (mixedQ k (5 + (s : ℝ)) * R * ((s : ℝ) + 1)) /
          tiltNormalizer m k p := by ring
    _ = _ := by rw [hD]; ring

theorem tilt_birth_ratio_antitone (m k : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1) :
    AntitoneOn (fun s : ℕ =>
      ((((m : ℝ) - s) * p / (1 - p)) *
        ((((s : ℝ) + 4) * (s + 5) * (s + k + 5) * (2 * s + k + 13)) /
          ((s + 1) * (s + 7) * (s + k + 7) * (2 * s + k + 11))))) (Set.Icc 0 m) := by
  intro i hi j hj hij
  have hR := reciprocal_ratio_antitone k hij
  have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hjm : (j : ℝ) ≤ m := by exact_mod_cast hj.2
  have hijR : (i : ℝ) ≤ j := by exact_mod_cast hij
  apply mul_le_mul
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hp)
      (sub_pos.mpr hp1).le
  · exact hR
  · positivity
  · exact div_nonneg (mul_nonneg (by linarith) hp) (sub_pos.mpr hp1).le

/-- The full reciprocal D-tilt already obeys the stronger shifted-three ULC bound. -/
theorem tiltVariance_le_mean_add_three (m k : ℕ) (p : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hk : 1 ≤ k) :
    tiltVariance m k p ≤ tiltMean m k p + 3 := by
  let beta : ℕ → ℝ := fun s =>
    ((((m : ℝ) - s) * p / (1 - p)) *
      ((((s : ℝ) + 4) * (s + 5) * (s + k + 5) * (2 * s + k + 13)) /
        ((s + 1) * (s + 7) * (s + k + 7) * (2 * s + k + 11))))
  have hpos : 0 < k := by omega
  have hw : ∀ s ≤ m, 0 ≤ tiltWeight m k p s :=
    fun s _ => tiltWeight_nonneg m k p hp hp1 hpos s
  have hunit := sum_tiltWeight m k p hp hp1 hpos
  have hanti : AntitoneOn beta (Set.Icc 0 m) :=
    tilt_birth_ratio_antitone m k p hp.le hp1
  have hrec : ∀ s < m, tiltWeight m k p s * beta s =
      ((s : ℝ) + 4) * tiltWeight m k p (s + 1) :=
    fun s hs => tilt_birth m k s p hp1 hs
  have hend : beta m = 0 := by simp [beta]
  exact InformationShiftedULC.shifted_ulc_variance_le_mean_add_three
    m (tiltWeight m k p) beta hw hunit hanti hrec hend

/-- Actual finite tilted-binomial variance bound used in the reciprocal-channel argument. -/
theorem tiltVariance_le_mean_add_twenty_one_quarters (m k : ℕ) (p : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hk : 1 ≤ k) :
    tiltVariance m k p ≤ tiltMean m k p + 21 / 4 := by
  have h := tiltVariance_le_mean_add_three m k p hp hp1 hk
  linarith

end InformationReciprocalVariance



namespace InformationCovarianceControls

/-- A pointwise quadratic lower bound on pair products controls covariance. -/
lemma weighted_covariance_lower_of_pair {ι : Type*} (s : Finset ι)
    (w f g x : ι → ℝ) (K : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hunit : ∑ i ∈ s, w i = 1)
    (hpair : ∀ i ∈ s, ∀ j ∈ s,
      -K * (x i - x j) ^ 2 ≤ (f i - f j) * (g i - g j)) :
    -K * (∑ i ∈ s, w i * (x i - ∑ j ∈ s, w j * x j) ^ 2) ≤
      (∑ i ∈ s, w i * f i * g i) -
        (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) := by
  classical
  have hp : 0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      w i * w j * ((f i - f j) * (g i - g j) + K * (x i - x j) ^ 2) := by
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    apply mul_nonneg (mul_nonneg (hw i hi) (hw j hj))
    linarith [hpair i hi j hj]
  have hexpand : (∑ i ∈ s, ∑ j ∈ s,
      w i * w j * ((f i - f j) * (g i - g j) + K * (x i - x j) ^ 2)) =
      (∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i - f j) * (g i - g j)) +
        K * (∑ i ∈ s, ∑ j ∈ s, w i * w j * (x i - x j) * (x i - x j)) := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hxx : (∑ i ∈ s, ∑ j ∈ s, w i * w j * (x i - x j) * (x i - x j)) =
      2 * (∑ i ∈ s, w i * (x i - ∑ j ∈ s, w j * x j) ^ 2) := by
    rw [InformationFiniteCovariance.pair_sum_eq_two_covariance, hunit, one_mul,
      InformationFiniteCovariance.weighted_variance_identity s w x hunit]
    congr 2
    · apply Finset.sum_congr rfl
      intro i hi
      ring
    · ring
  rw [hexpand, InformationFiniteCovariance.pair_sum_eq_two_covariance,
    hunit, one_mul, hxx] at hp
  nlinarith

/-- A monotone lower slope for f and a monotone Lipschitz g give the
covariance lower bound needed for the mean-matched determinant. -/
lemma weighted_covariance_lower_of_slopes {ι : Type*} (s : Finset ι)
    (w f g x : ι → ℝ) (A L : ℝ) (hA : 0 ≤ A)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hunit : ∑ i ∈ s, w i = 1)
    (hshift : ∀ i ∈ s, ∀ j ∈ s, x i ≤ x j → f i + A * x i ≤ f j + A * x j)
    (hmono : ∀ i ∈ s, ∀ j ∈ s, x i ≤ x j → g i ≤ g j)
    (hlip : ∀ i ∈ s, ∀ j ∈ s, x i ≤ x j → g j - g i ≤ L * (x j - x i)) :
    -(A * L) * (∑ i ∈ s, w i * (x i - ∑ j ∈ s, w j * x j) ^ 2) ≤
      (∑ i ∈ s, w i * f i * g i) -
        (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) := by
  apply weighted_covariance_lower_of_pair s w f g x (A * L) hw hunit
  have hforward : ∀ i ∈ s, ∀ j ∈ s, x i ≤ x j →
      -(A * L) * (x i - x j) ^ 2 ≤ (f i - f j) * (g i - g j) := by
    intro i hi j hj hij
    have hg : 0 ≤ g j - g i := sub_nonneg.mpr (hmono i hi j hj hij)
    have hx : 0 ≤ x j - x i := sub_nonneg.mpr hij
    have hfg := mul_nonneg (show 0 ≤ f j - f i + A * (x j - x i) by
      linarith [hshift i hi j hj hij]) hg
    have hb := mul_le_mul_of_nonneg_left (hlip i hi j hj hij) (mul_nonneg hA hx)
    nlinarith
  intro i hi j hj
  by_cases hij : x i ≤ x j
  · exact hforward i hi j hj hij
  · have h := hforward j hj i hi (le_of_not_ge hij)
    nlinarith

/-- The exact finite quantitative determinant estimate used for the reciprocal
merge, under its pointwise slope and actual variance bounds. -/
theorem normalized_determinant_lower_bound {ι : Type*} (s : Finset ι)
    (w f g x j q : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hunit : ∑ i ∈ s, w i = 1)
    (hshift : ∀ i ∈ s, ∀ l ∈ s, x i ≤ x l →
      f i + (1 / 2 : ℝ) * x i ≤ f l + (1 / 2 : ℝ) * x l)
    (hmono : ∀ i ∈ s, ∀ l ∈ s, x i ≤ x l → g i ≤ g l)
    (hlip : ∀ i ∈ s, ∀ l ∈ s, x i ≤ x l →
      g l - g i ≤ (9 / 32 : ℝ) * (x l - x i))
    (hgap : ∀ i ∈ s, (2 / 5 : ℝ) * q i ≤ j i - f i * g i)
    (hq : ∀ i ∈ s, (x i + 6) / 2 ≤ q i)
    (hvar : (∑ i ∈ s, w i * (x i - ∑ l ∈ s, w l * x l) ^ 2) ≤
      (∑ i ∈ s, w i * x i) + 21 / 4) :
    (19 / 320 : ℝ) * (∑ i ∈ s, w i * x i) + 591 / 1280 ≤
      (∑ i ∈ s, w i * j i) -
        (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) := by
  classical
  have hc := weighted_covariance_lower_of_slopes s w f g x (1/2) (9/32)
    (by norm_num) hw hunit hshift hmono hlip
  have hfactor : (1 / 2 : ℝ) * (9 / 32) = 9 / 64 := by norm_num
  rw [hfactor] at hc
  have hqa := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hq i hi) (hw i hi))
  have hqeval : (∑ i ∈ s, w i * ((x i + 6) / 2)) =
      ((∑ i ∈ s, w i * x i) + 6) / 2 := by
    calc
      _ = (1/2 : ℝ) * (∑ i ∈ s, w i * x i) + 3 * (∑ i ∈ s, w i) := by
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [hunit]; ring
  rw [hqeval] at hqa
  have hja := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hgap i hi) (hw i hi))
  have hjeval : (∑ i ∈ s, w i * ((2/5 : ℝ) * q i)) =
      (2/5 : ℝ) * (∑ i ∈ s, w i * q i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hjright : (∑ i ∈ s, w i * (j i - f i * g i)) =
      (∑ i ∈ s, w i * j i) - (∑ i ∈ s, w i * f i * g i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]
  rw [hjeval, hjright] at hja
  linarith

end InformationCovarianceControls



namespace InformationChannelDeterminant
open InformationReciprocal InformationReciprocalVariance InformationChannelKernels

lemma sum_tilt_div (m k : ℕ) (p : ℝ) (hp : 0<p) (hp1 : p<1) (hk : 1≤k) (f : ℕ→ℝ) :
    (∑ s ∈ range (m+1), tiltWeight m k p s * (f s / mixedQ k (5+s))) =
      expectation m p f / tiltNormalizer m k p := by
  have hZ : tiltNormalizer m k p ≠ 0 := ne_of_gt (tiltNormalizer_pos m k p hp hp1 (by omega))
  unfold tiltWeight expectation weightedMean
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s hs
  have hD : mixedQ k (5+(s:ℝ)) ≠ 0 := ne_of_gt (mixedQ_pos k _ (by omega) (by positivity))
  field_simp

lemma sum_tilt_ratio (m k : ℕ) (p : ℝ) (hp : 0<p) (hp1 : p<1) (hk : 1≤k) :
    (∑ s ∈ range (m+1), tiltWeight m k p s * mixedRatio k (5+s)) =
      expectation m p (fun s => mixedH k (5+s)) / tiltNormalizer m k p := by
  exact sum_tilt_div m k p hp hp1 hk (fun s => mixedH k (5+s))

lemma expectation_kernelG1_pos (m k : ℕ) (p : ℝ) (hp : 0<p) (hp1 : p<1) :
    0 < expectation m p (fun s => kernelG1 m k s) := by
  unfold expectation weightedMean
  apply Finset.sum_pos'
  · intro s hs
    have hsm : s ≤ m := by have := Finset.mem_range.mp hs; omega
    exact mul_nonneg (binomialWeight_nonneg m s p hp.le hp1.le)
      (kernelG1_positive m k s (Nat.cast_nonneg s) (by exact_mod_cast hsm)).le
  · refine ⟨0, by simp, ?_⟩
    have hw : 0 < binomialWeight m 0 p := by
      simpa [binomialWeight] using pow_pos (sub_pos.mpr hp1) m
    simpa only [Nat.cast_zero] using mul_pos hw (kernelG1_positive m k 0 (by norm_num) (Nat.cast_nonneg m))

lemma expectation_kernelG0_pos (m k : ℕ) (p : ℝ) (hp : 0<p) (hp1 : p<1) (hk : 1≤k) :
    0 < expectation m p (fun s => kernelG0 m k p (5+s)) := by
  unfold expectation weightedMean
  apply Finset.sum_pos'
  · intro s hs
    exact mul_nonneg (binomialWeight_nonneg m s p hp.le hp1.le)
      (kernelG0_positive m k hk p (5+s) hp hp1 (by have := Nat.cast_nonneg (α:=ℝ) s; linarith)).le
  · refine ⟨0, by simp, ?_⟩
    have hw : 0 < binomialWeight m 0 p := by
      simpa [binomialWeight] using pow_pos (sub_pos.mpr hp1) m
    simpa only [Nat.cast_zero, add_zero] using mul_pos hw (kernelG0_positive m k hk p 5 hp hp1 (by norm_num))

lemma determinant_one_of_ratio_bounds (m k : ℕ) (p : ℝ) (hp : 0<p) (hp1 : p<1) (hk : 1≤k)
    (hR : ∀ a b : ℝ, 5≤a → a≤b →
      0≤mixedRatio k b-mixedRatio k a ∧ mixedRatio k b-mixedRatio k a≤(9/32:ℝ)*(b-a)) :
    0 ≤ expectation m p (fun s => kernelJ1 m k s) * tiltNormalizer m k p -
      expectation m p (fun s => kernelG1 m k s) * expectation m p (fun s => mixedH k (5+s)) := by
  have hpos : 0<k := by omega
  have hw : ∀ s ∈ range (m+1), 0≤tiltWeight m k p s :=
    fun s _ => tiltWeight_nonneg m k p hp hp1 hpos s
  have hunit := sum_tiltWeight m k p hp hp1 hpos
  have hb := InformationCovarianceControls.normalized_determinant_lower_bound (range (m+1))
    (tiltWeight m k p)
    (fun s => kernelG1 m k s/mixedQ k (5+s))
    (fun s => mixedRatio k (5+s))
    (fun s => (s:ℝ))
    (fun s => kernelJ1 m k s/mixedQ k (5+s))
    (fun s => longQ k (5+s)/mixedQ k (5+s)) hw hunit
    (by
      intro s hs t ht hst
      exact kernelG1_shift_monotone m k hk
        (show (s:ℝ)∈Set.Ici (0:ℝ) by simpa only [Set.mem_Ici] using (Nat.cast_nonneg s : (0:ℝ)≤s))
        (show (t:ℝ)∈Set.Ici (0:ℝ) by simpa only [Set.mem_Ici] using (Nat.cast_nonneg t : (0:ℝ)≤t)) hst)
    (by
      intro s hs t ht hst
      have h := (hR (5+s) (5+t) (by have := Nat.cast_nonneg (α:=ℝ) s; linarith) (by linarith)).1
      linarith)
    (by
      intro s hs t ht hst
      have h := (hR (5+s) (5+t) (by have := Nat.cast_nonneg (α:=ℝ) s; linarith) (by linarith)).2
      linarith)
    (by
      intro s hs
      have hsm : (s:ℝ)≤m := by exact_mod_cast (show s≤m by have := Finset.mem_range.mp hs; omega)
      have hg := kernelJ1_gap m k hk s (Nat.cast_nonneg s) hsm
      have hD := mixedQ_pos k (5+s) hpos (by positivity)
      have h := (div_le_div_iff_of_pos_right hD).mpr hg
      calc
        (2/5:ℝ)*(longQ k (5+s)/mixedQ k (5+s)) = ((2/5:ℝ)*longQ k (5+s))/mixedQ k (5+s) := by ring
        _ ≤ (kernelJ1 m k s-kernelG1 m k s*mixedRatio k (5+s))/mixedQ k (5+s) := h
        _ = _ := by ring)
    (by
      intro s hs
      have h := longQ_div_mixedQ_lower k hk (5+s) (by have := Nat.cast_nonneg (α:=ℝ) s; linarith)
      calc
        ((s:ℝ)+6)/2 = ((5+s)+1)/2 := by ring
        _ ≤ _ := h)
    (by
      exact tiltVariance_le_mean_add_twenty_one_quarters m k p hp hp1 hk)
  have hμ : 0 ≤ ∑ s ∈ range (m+1), tiltWeight m k p s*(s:ℝ) :=
    Finset.sum_nonneg (fun s hs => mul_nonneg (hw s hs) (Nat.cast_nonneg s))
  have hn : 0 ≤ (∑ s ∈ range (m+1), tiltWeight m k p s*(kernelJ1 m k s/mixedQ k (5+s))) -
      (∑ s ∈ range (m+1), tiltWeight m k p s*(kernelG1 m k s/mixedQ k (5+s))) *
      (∑ s ∈ range (m+1), tiltWeight m k p s*mixedRatio k (5+s)) := by linarith
  rw [sum_tilt_div m k p hp hp1 hk, sum_tilt_div m k p hp hp1 hk,
    sum_tilt_ratio m k p hp hp1 hk] at hn
  have hZ := tiltNormalizer_pos m k p hp hp1 hpos
  have hmul := mul_nonneg hn (mul_nonneg hZ.le hZ.le)
  have heq : (expectation m p (fun s=>kernelJ1 m k s)/tiltNormalizer m k p-
      (expectation m p (fun s=>kernelG1 m k s)/tiltNormalizer m k p)*
      (expectation m p (fun s=>mixedH k (5+s))/tiltNormalizer m k p)) *
        (tiltNormalizer m k p*tiltNormalizer m k p) =
      expectation m p (fun s=>kernelJ1 m k s)*tiltNormalizer m k p-
        expectation m p (fun s=>kernelG1 m k s)*expectation m p (fun s=>mixedH k (5+s)) := by
    field_simp
  rw [heq] at hmul
  exact hmul

lemma determinant_zero_of_ratio_monotone (m k : ℕ) (p : ℝ) (hp : 0<p) (hp1 : p<1) (hk : 1≤k)
    (hR : ∀ a b : ℝ, 5≤a → a≤b → mixedRatio k a≤mixedRatio k b) :
    0 ≤ expectation m p (fun s => kernelJ0 m k p (5+s)) * tiltNormalizer m k p -
      expectation m p (fun s => kernelG0 m k p (5+s)) * expectation m p (fun s => mixedH k (5+s)) := by
  have hpos : 0<k := by omega
  have hw : ∀ s ∈ range (m+1), 0≤tiltWeight m k p s :=
    fun s _ => tiltWeight_nonneg m k p hp hp1 hpos s
  have hunit := sum_tiltWeight m k p hp hp1 hpos
  have hcov := InformationFiniteCovariance.weighted_covariance_nonneg (range (m+1))
    (tiltWeight m k p) (fun s=>kernelG0 m k p (5+s)/mixedQ k (5+s))
    (fun s=>mixedRatio k (5+s)) hw hunit (by
      intro s hs t ht
      have hforward : ∀ s t : ℕ, s≤t →
          0 ≤ (kernelG0 m k p (5+s)/mixedQ k (5+s)-kernelG0 m k p (5+t)/mixedQ k (5+t)) *
            (mixedRatio k (5+s)-mixedRatio k (5+t)) := by
        intro s t hst
        have hst' : (s:ℝ)≤t := by exact_mod_cast hst
        have h1 := kernelG0_ratio_monotone m k hk p
          (show (s:ℝ)∈Set.Ici (0:ℝ) by simpa only [Set.mem_Ici] using (Nat.cast_nonneg s : (0:ℝ)≤s))
          (show (t:ℝ)∈Set.Ici (0:ℝ) by simpa only [Set.mem_Ici] using (Nat.cast_nonneg t : (0:ℝ)≤t)) hst'
        have h2 := hR (5+s) (5+t) (by have := Nat.cast_nonneg (α:=ℝ) s; linarith) (by linarith)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1) (sub_nonpos.mpr h2)
      rcases le_total s t with h|h
      · exact hforward s t h
      · have hh := hforward t s h
        nlinarith)
  have hgap : (∑ s ∈ range (m+1), tiltWeight m k p s *
      (kernelG0 m k p (5+s)/mixedQ k (5+s))*mixedRatio k (5+s)) ≤
      ∑ s ∈ range (m+1), tiltWeight m k p s*(kernelJ0 m k p (5+s)/mixedQ k (5+s)) := by
    apply Finset.sum_le_sum
    intro s hs
    have hg := kernelJ0_gap m k hk p (5+s) hp.le hp1.le (by have := Nat.cast_nonneg (α:=ℝ) s; linarith)
    have hD := mixedQ_pos k (5+s) hpos (by positivity)
    have hh : kernelG0 m k p (5+s)/mixedQ k (5+s)*mixedRatio k (5+s)≤
        kernelJ0 m k p (5+s)/mixedQ k (5+s) := by
      have hh := (div_le_div_iff_of_pos_right hD).mpr (sub_nonneg.mp hg)
      calc
        kernelG0 m k p (5+s)/mixedQ k (5+s)*mixedRatio k (5+s) =
          (kernelG0 m k p (5+s)*mixedRatio k (5+s))/mixedQ k (5+s) := by ring
        _ ≤ _ := hh
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (hw s hs)
  have hn : 0 ≤ (∑ s ∈ range (m+1), tiltWeight m k p s*(kernelJ0 m k p (5+s)/mixedQ k (5+s))) -
      (∑ s ∈ range (m+1), tiltWeight m k p s*(kernelG0 m k p (5+s)/mixedQ k (5+s))) *
      (∑ s ∈ range (m+1), tiltWeight m k p s*mixedRatio k (5+s)) := by linarith
  rw [sum_tilt_div m k p hp hp1 hk, sum_tilt_div m k p hp hp1 hk,
    sum_tilt_ratio m k p hp hp1 hk] at hn
  have hZ := tiltNormalizer_pos m k p hp hp1 hpos
  have hmul := mul_nonneg hn (mul_nonneg hZ.le hZ.le)
  have heq : (expectation m p (fun s=>kernelJ0 m k p (5+s))/tiltNormalizer m k p-
      (expectation m p (fun s=>kernelG0 m k p (5+s))/tiltNormalizer m k p)*
      (expectation m p (fun s=>mixedH k (5+s))/tiltNormalizer m k p)) *
        (tiltNormalizer m k p*tiltNormalizer m k p) =
      expectation m p (fun s=>kernelJ0 m k p (5+s))*tiltNormalizer m k p-
        expectation m p (fun s=>kernelG0 m k p (5+s))*expectation m p (fun s=>mixedH k (5+s)) := by
    field_simp
  rw [heq] at hmul
  exact hmul

end InformationChannelDeterminant


namespace InformationChannelDeterminant
open InformationReciprocal

theorem determinant_one_nonnegative (m k : ℕ) (p : ℝ) (hp : 0<p) (hp1 : p<1) (hk : 1≤k) :
    0 ≤ expectation m p (fun s => kernelJ1 m k s) * tiltNormalizer m k p -
      expectation m p (fun s => kernelG1 m k s) * expectation m p (fun s => mixedH k (5+s)) := by
  exact determinant_one_of_ratio_bounds m k p hp hp1 hk
    (fun a b ha hab => InformationReciprocalRatio.mixedRatio_bounds k hk a b ha hab)

theorem determinant_zero_nonnegative (m k : ℕ) (p : ℝ) (hp : 0<p) (hp1 : p<1) (hk : 1≤k) :
    0 ≤ expectation m p (fun s => kernelJ0 m k p (5+s)) * tiltNormalizer m k p -
      expectation m p (fun s => kernelG0 m k p (5+s)) * expectation m p (fun s => mixedH k (5+s)) := by
  exact determinant_zero_of_ratio_monotone m k p hp hp1 hk
    (fun a b ha hab => InformationReciprocalRatio.mixedRatio_mono k hk a b ha hab)

end InformationChannelDeterminant


namespace InformationReciprocalDerivatives
open InformationReciprocal

lemma eval_bernstein_eq_weight (m j : ℕ) (p : ℝ) :
    (bernsteinPolynomial ℝ m j).eval p = binomialWeight m j p := by
  simp [bernsteinPolynomial, binomialWeight]

lemma hasDerivAt_weight_zero (m : ℕ) (p : ℝ) :
    HasDerivAt (fun p => binomialWeight (m + 1) 0 p)
      (-((m + 1 : ℕ) : ℝ) * binomialWeight m 0 p) p := by
  have h := (bernsteinPolynomial ℝ (m + 1) 0).hasDerivAt p
  rw [bernsteinPolynomial.derivative_zero] at h
  simpa only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_natCast,
    Nat.add_sub_cancel, eval_bernstein_eq_weight] using h

lemma hasDerivAt_weight_succ (m j : ℕ) (p : ℝ) :
    HasDerivAt (fun p => binomialWeight (m + 1) (j + 1) p)
      (((m + 1 : ℕ) : ℝ) * (binomialWeight m j p - binomialWeight m (j + 1) p)) p := by
  have h := (bernsteinPolynomial ℝ (m + 1) (j + 1)).hasDerivAt p
  rw [bernsteinPolynomial.derivative_succ_aux] at h
  simpa only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_natCast, Polynomial.eval_sub, Nat.cast_add, Nat.cast_one,
    eval_bernstein_eq_weight] using h

theorem hasDerivAt_expectation_succ (m : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    HasDerivAt (fun p => expectation (m + 1) p f)
      (((m + 1 : ℕ) : ℝ) * expectation m p (fun s => f (s + 1) - f s)) p := by
  have hzero := (hasDerivAt_weight_zero m p).mul_const (f 0)
  have hsucc : HasDerivAt
      (fun p => ∑ j ∈ range (m + 1), binomialWeight (m + 1) (j + 1) p * f (j + 1))
      (∑ j ∈ range (m + 1), (((m + 1 : ℕ) : ℝ) *
        (binomialWeight m j p - binomialWeight m (j + 1) p)) * f (j + 1)) p := by
    apply HasDerivAt.fun_sum
    intro j _
    exact (hasDerivAt_weight_succ m j p).mul_const (f (j + 1))
  have h := hzero.add hsucc
  have htop : binomialWeight m (m + 1) p = 0 := by
    simp [binomialWeight]
  have hshift : (∑ j ∈ range (m + 1), binomialWeight m (j + 1) p * f (j + 1)) +
      binomialWeight m 0 p * f 0 = ∑ j ∈ range (m + 1), binomialWeight m j p * f j := by
    rw [sum_range_succ]
    simp only [htop, zero_mul, add_zero]
    rw [sum_range_succ']
  have hfun : (fun p => expectation (m + 1) p f) =
      (fun p => binomialWeight (m + 1) 0 p * f 0) +
        (fun p => ∑ j ∈ range (m + 1), binomialWeight (m + 1) (j + 1) p * f (j + 1)) := by
    funext x
    simp only [Pi.add_apply]
    unfold expectation weightedMean
    rw [sum_range_succ']
    ring
  have hderiv : (((m + 1 : ℕ) : ℝ) * expectation m p (fun s => f (s + 1) - f s)) =
      (-((m + 1 : ℕ) : ℝ) * binomialWeight m 0 p * f 0 +
        ∑ j ∈ range (m + 1), (((m + 1 : ℕ) : ℝ) *
          (binomialWeight m j p - binomialWeight m (j + 1) p)) * f (j + 1)) := by
    unfold expectation weightedMean
    simp_rw [mul_sub, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum] at hshift ⊢
    nlinarith [hshift]
  rw [hfun, hderiv]
  exact h

lemma weight_pascal_zero (m : ℕ) (p : ℝ) :
    binomialWeight (m + 1) 0 p = (1 - p) * binomialWeight m 0 p := by
  simp only [binomialWeight, Nat.choose_zero_right, Nat.cast_one, pow_zero,
    Nat.sub_zero, one_mul, pow_succ]
  ring

lemma weight_pascal_succ (m j : ℕ) (p : ℝ) (hj : j ≤ m) :
    binomialWeight (m + 1) (j + 1) p =
      (1 - p) * binomialWeight m (j + 1) p + p * binomialWeight m j p := by
  by_cases heq : j = m
  · subst j
    simp [binomialWeight, pow_succ, mul_comm]
  · have hjm : j < m := lt_of_le_of_ne hj heq
    have he₁ : m + 1 - (j + 1) = m - j := by omega
    have he₂ : m - j = m - (j + 1) + 1 := by omega
    unfold binomialWeight
    rw [Nat.choose_succ_succ, he₁, he₂]
    simp only [Nat.cast_add, pow_succ]
    ring

lemma expectation_succ (m : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    expectation (m + 1) p f =
      (1 - p) * expectation m p f + p * expectation m p (fun s => f (s + 1)) := by
  have htop : binomialWeight m (m + 1) p = 0 := by simp [binomialWeight]
  have hshift : (∑ j ∈ range (m + 1), binomialWeight m (j + 1) p * f (j + 1)) +
      binomialWeight m 0 p * f 0 = ∑ j ∈ range (m + 1), binomialWeight m j p * f j := by
    rw [sum_range_succ]
    simp only [htop, zero_mul, add_zero]
    rw [sum_range_succ']
  unfold expectation weightedMean
  dsimp only
  rw [sum_range_succ', weight_pascal_zero]
  have hterms : (∑ j ∈ range (m + 1), binomialWeight (m + 1) (j + 1) p * f (j + 1)) =
      (1 - p) * (∑ j ∈ range (m + 1), binomialWeight m (j + 1) p * f (j + 1)) +
        p * (∑ j ∈ range (m + 1), binomialWeight m j p * f (j + 1)) := by
    simp_rw [mul_sum]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [weight_pascal_succ m j p (Nat.le_of_lt_succ (mem_range.mp hj))]
    ring
  rw [hterms]
  rw [← hshift]
  ring

end InformationReciprocalDerivatives


namespace InformationReciprocalDerivatives
open InformationReciprocal

lemma weight_down_left (m s : ℕ) (p : ℝ) (hs : s ≤ m + 1) :
    (((m + 1 : ℕ) : ℝ) - s) * binomialWeight (m + 1) s p =
      ((m + 1 : ℕ) : ℝ) * (1 - p) * binomialWeight m s p := by
  by_cases heq : s = m + 1
  · subst s
    simp [binomialWeight]
  · have hsm : s ≤ m := by omega
    have hc : (((m + 1 : ℕ) : ℝ) - s) * ((m + 1).choose s : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (m.choose s : ℝ) := by
      have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_mul_succ_eq m s)
      simp only [Nat.cast_mul, Nat.cast_sub hs] at h
      linarith
    have he : m + 1 - s = m - s + 1 := by omega
    unfold binomialWeight
    rw [he, pow_succ]
    calc
      _ = ((((m + 1 : ℕ) : ℝ) - s) * ((m + 1).choose s : ℝ)) *
          p ^ s * (1 - p) ^ (m - s) * (1 - p) := by ring
      _ = _ := by rw [hc]; ring

lemma weight_down_right (m s : ℕ) (p : ℝ) :
    ((s + 1 : ℕ) : ℝ) * binomialWeight (m + 1) (s + 1) p =
      ((m + 1 : ℕ) : ℝ) * p * binomialWeight m s p := by
  have hc : ((s + 1 : ℕ) : ℝ) * ((m + 1).choose (s + 1) : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (m.choose s : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.add_one_mul_choose_eq m s)
    simp only [Nat.cast_mul] at h
    linarith
  unfold binomialWeight
  rw [Nat.add_sub_add_right, pow_succ]
  calc
    _ = (((s + 1 : ℕ) : ℝ) * ((m + 1).choose (s + 1) : ℝ)) *
        p ^ s * p * (1 - p) ^ (m - s) := by ring
    _ = _ := by rw [hc]; ring

lemma expectation_down_left (m : ℕ) (p : ℝ) (g : ℕ → ℝ) :
    expectation (m + 1) p (fun s => (((m + 1 : ℕ) : ℝ) - s) * g s) =
      ((m + 1 : ℕ) : ℝ) * (1 - p) * expectation m p g := by
  unfold expectation weightedMean
  dsimp only
  rw [sum_range_succ]
  simp only [sub_self, zero_mul, mul_zero, add_zero]
  rw [mul_sum]
  apply sum_congr rfl
  intro s hs
  have hs' : s < m + 1 := mem_range.mp hs
  calc
    _ = ((((m + 1 : ℕ) : ℝ) - s) * binomialWeight (m + 1) s p) * g s := by ring
    _ = _ := by rw [weight_down_left m s p (by omega : s ≤ m + 1)]; ring

lemma expectation_down_right (m : ℕ) (p : ℝ) (g : ℕ → ℝ) :
    expectation (m + 1) p (fun s => (s : ℝ) * g s) =
      ((m + 1 : ℕ) : ℝ) * p * expectation m p (fun s => g (s + 1)) := by
  unfold expectation weightedMean
  dsimp only
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  calc
    _ = (((s + 1 : ℕ) : ℝ) * binomialWeight (m + 1) (s + 1) p) * g (s + 1) := by ring
    _ = _ := by rw [weight_down_right]; ring

end InformationReciprocalDerivatives


namespace InformationReciprocalDerivatives
open InformationReciprocal

lemma expectation_add (m : ℕ) (p : ℝ) (f g : ℕ → ℝ) :
    expectation m p (fun s => f s + g s) = expectation m p f + expectation m p g := by
  unfold expectation weightedMean
  simp_rw [mul_add, sum_add_distrib]

lemma expectation_sub (m : ℕ) (p : ℝ) (f g : ℕ → ℝ) :
    expectation m p (fun s => f s - g s) = expectation m p f - expectation m p g := by
  unfold expectation weightedMean
  simp_rw [mul_sub, sum_sub_distrib]

lemma expectation_const_mul (m : ℕ) (p c : ℝ) (f : ℕ → ℝ) :
    expectation m p (fun s => c * f s) = c * expectation m p f := by
  unfold expectation weightedMean
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  ring

lemma average_eq_linear (n k : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    average n k p f = (1 - p) * expectation (n - k) p f +
      p * expectation (n - k) p (fun s => f (k + s)) := by
  unfold average
  rw [expectation_add, expectation_const_mul, expectation_const_mul]

theorem hasDerivAt_average_old (m k : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    HasDerivAt (fun p => average (m + k + 1) k p f)
      (-(expectation m p (fun s =>
        ((m + 1 : ℕ) : ℝ) * ((1 - p) * (f s - f (s + 1)) +
          p * (f (k + s) - f (k + s + 1))) +
        (1 - p) * (f s - f (k + s)) + p * (f (s + 1) - f (k + s + 1))))) p := by
  have hsub : m + k + 1 - k = m + 1 := by omega
  have hfun : (fun p => average (m + k + 1) k p f) =
      (fun p => (1 - p) * expectation (m + 1) p f +
        p * expectation (m + 1) p (fun s => f (k + s))) := by
    funext x
    rw [average_eq_linear, hsub]
  have h₀ := ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).mul
    (hasDerivAt_expectation_succ m p f)
  have h₁ := (hasDerivAt_id p).mul
    (hasDerivAt_expectation_succ m p (fun s => f (k + s)))
  rw [hfun]
  apply (h₀.add h₁).congr_deriv
  rw [expectation_succ, expectation_succ]
  simp only [expectation_add, expectation_sub, expectation_const_mul,
    Pi.sub_apply, id_eq, Nat.add_assoc]
  ring

theorem hasDerivAt_inputMean_old (m k : ℕ) (p : ℝ) :
    HasDerivAt (inputMean (m + k + 1) k)
      (-(expectation m p (fun s => kernelG0 m k p (5 + (s : ℝ))))) p := by
  change HasDerivAt (fun p => average (m + k + 1) k p q) _ p
  apply (hasDerivAt_average_old m k p q).congr_deriv
  congr 1
  apply congrArg (expectation m p)
  funext s
  simp only [kernelG0, firstQ, q, Nat.cast_add, Nat.cast_one,
    add_assoc, add_left_comm, add_comm]

theorem hasDerivAt_inputEntropyMean_old (m k : ℕ) (p : ℝ) :
    HasDerivAt (inputEntropyMean (m + k + 1) k)
      (-(expectation m p (fun s => kernelJ0 m k p (5 + (s : ℝ))))) p := by
  change HasDerivAt (fun p => average (m + k + 1) k p (fun s => Real.binEntropy (q s))) _ p
  apply (hasDerivAt_average_old m k p (fun s => Real.binEntropy (q s))).congr_deriv
  congr 1
  apply congrArg (expectation m p)
  funext s
  have hk : (5 : ℝ) + ((k + s : ℕ) : ℝ) = 5 + (s : ℝ) + k := by push_cast; ring
  have hks : (5 : ℝ) + ((k + s + 1 : ℕ) : ℝ) = 5 + (s : ℝ) + k + 1 := by
    push_cast
    ring
  have hs : (5 : ℝ) + ((s + 1 : ℕ) : ℝ) = 5 + (s : ℝ) + 1 := by push_cast; ring
  simp only [q]
  rw [hk, hks, hs]
  simp only [kernelJ0, firstH, entropyReciprocal, Nat.cast_add, Nat.cast_one]

end InformationReciprocalDerivatives



namespace InformationReciprocalDerivatives
open InformationReciprocal

lemma expectation_zero (p : ℝ) (f : ℕ → ℝ) : expectation 0 p f = f 0 := by
  simp [expectation, weightedMean, binomialWeight]

theorem hasDerivAt_average_new (m k : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    HasDerivAt (fun p => average (m + k + 1) (k + 1) p f)
      (-(expectation m p (fun s =>
        (f s - f (k + s + 1)) + ((m : ℝ) - s) * (f s - f (s + 1)) +
          (s : ℝ) * (f (k + s) - f (k + s + 1))))) p := by
  have hsub : m + k + 1 - (k + 1) = m := by omega
  have hfun : (fun p => average (m + k + 1) (k + 1) p f) =
      (fun p => (1 - p) * expectation m p f +
        p * expectation m p (fun s => f (k + 1 + s))) := by
    funext x
    rw [average_eq_linear, hsub]
  rw [hfun]
  cases m with
  | zero =>
    simp only [expectation_zero, Nat.zero_add, Nat.cast_zero,
      zero_sub, neg_zero, zero_mul, add_zero]
    apply ((((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).mul_const (f 0)).add
      ((hasDerivAt_id p).mul_const (f (k + 1)))).congr_deriv
    ring
  | succ m =>
    have hleft : (1 - p) * (((m + 1 : ℕ) : ℝ) *
        expectation m p (fun s => f (s + 1) - f s)) =
        expectation (m + 1) p (fun s => (((m + 1 : ℕ) : ℝ) - s) *
          (f (s + 1) - f s)) := by
      rw [expectation_down_left]
      ring
    have hright : p * (((m + 1 : ℕ) : ℝ) *
        expectation m p (fun s => f (k + 1 + (s + 1)) - f (k + 1 + s))) =
        expectation (m + 1) p (fun s => (s : ℝ) *
          (f (k + s + 1) - f (k + s))) := by
      rw [expectation_down_right]
      simp only [Nat.add_left_comm, Nat.add_comm]
      ring
    have h₀ := ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).mul
      (hasDerivAt_expectation_succ m p f)
    have h₁ := (hasDerivAt_id p).mul
      (hasDerivAt_expectation_succ m p (fun s => f (k + 1 + s)))
    apply (h₀.add h₁).congr_deriv
    simp only [Pi.sub_apply, id_eq, zero_sub, one_mul]
    rw [hleft, hright]
    simp only [mul_sub, sub_mul, expectation_add, expectation_sub, expectation_const_mul,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    ring

theorem hasDerivAt_inputMean_new (m k : ℕ) (p : ℝ) :
    HasDerivAt (inputMean (m + k + 1) (k + 1))
      (-(expectation m p (fun s => kernelG1 m k (s : ℝ)))) p := by
  change HasDerivAt (fun p => average (m + k + 1) (k + 1) p q) _ p
  apply (hasDerivAt_average_new m k p q).congr_deriv
  congr 1
  apply congrArg (expectation m p)
  funext s
  have hk : (5 : ℝ) + ((k + s : ℕ) : ℝ) = 5 + (s : ℝ) + k := by push_cast; ring
  have hks : (5 : ℝ) + ((k + s + 1 : ℕ) : ℝ) = 5 + (s : ℝ) + k + 1 := by
    push_cast
    ring
  have hs : (5 : ℝ) + ((s + 1 : ℕ) : ℝ) = 5 + (s : ℝ) + 1 := by push_cast; ring
  simp only [q]
  rw [hk, hks, hs]
  rfl

theorem hasDerivAt_inputEntropyMean_new (m k : ℕ) (p : ℝ) :
    HasDerivAt (inputEntropyMean (m + k + 1) (k + 1))
      (-(expectation m p (fun s => kernelJ1 m k (s : ℝ)))) p := by
  change HasDerivAt
    (fun p => average (m + k + 1) (k + 1) p (fun s => Real.binEntropy (q s))) _ p
  apply (hasDerivAt_average_new m k p (fun s => Real.binEntropy (q s))).congr_deriv
  congr 1
  apply congrArg (expectation m p)
  funext s
  have hk : (5 : ℝ) + ((k + s : ℕ) : ℝ) = 5 + (s : ℝ) + k := by push_cast; ring
  have hks : (5 : ℝ) + ((k + s + 1 : ℕ) : ℝ) = 5 + (s : ℝ) + k + 1 := by
    push_cast
    ring
  have hs : (5 : ℝ) + ((s + 1 : ℕ) : ℝ) = 5 + (s : ℝ) + 1 := by push_cast; ring
  simp only [q]
  rw [hk, hks, hs]
  rfl

end InformationReciprocalDerivatives



namespace InformationChannelSmoothness
open InformationReciprocal InformationReciprocalDerivatives
open scoped ContDiff

lemma contDiff_binomialWeight (m s : ℕ) (r : ℕ∞ω) :
    ContDiff ℝ r (binomialWeight m s) := by
  unfold binomialWeight
  fun_prop

lemma contDiff_expectation (m : ℕ) (f : ℕ → ℝ) (r : ℕ∞ω) :
    ContDiff ℝ r (fun p => expectation m p f) := by
  unfold expectation weightedMean
  apply ContDiff.sum
  intro s _
  exact (contDiff_binomialWeight m s r).mul contDiff_const

lemma contDiff_average (n k : ℕ) (f : ℕ → ℝ) (r : ℕ∞ω) :
    ContDiff ℝ r (fun p => average n k p f) := by
  have hfun : (fun p => average n k p f) =
      (fun p => (1 - p) * expectation (n - k) p f +
        p * expectation (n - k) p (fun s => f (k + s))) := by
    funext p
    rw [average_eq_linear]
  rw [hfun]
  exact ((contDiff_const.sub contDiff_id).mul (contDiff_expectation (n - k) f r)).add
    (contDiff_id.mul (contDiff_expectation (n - k) (fun s => f (k + s)) r))

theorem contDiff_inputMean (n k : ℕ) : ContDiff ℝ 1 (inputMean n k) :=
  contDiff_average n k q 1

theorem contDiff_inputEntropyMean (n k : ℕ) : ContDiff ℝ 1 (inputEntropyMean n k) :=
  contDiff_average n k (fun s => Real.binEntropy (q s)) 1

theorem average_merge_difference (m k : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    average (m + k + 1) (k + 1) p f - average (m + k + 1) k p f =
      p * (1 - p) * expectation m p (fun s =>
        (f s - f (s + 1)) - (f (k + s) - f (k + s + 1))) := by
  have h0 : m + k + 1 - k = m + 1 := by omega
  have h1 : m + k + 1 - (k + 1) = m := by omega
  rw [average_eq_linear, average_eq_linear, h0, h1,
    expectation_succ, expectation_succ]
  simp only [expectation_sub, Nat.add_assoc]
  ring

theorem inputMean_merge_difference (m k : ℕ) (p : ℝ) :
    inputMean (m + k + 1) (k + 1) p - inputMean (m + k + 1) k p =
      p * (1 - p) * tiltNormalizer m k p := by
  change average (m + k + 1) (k + 1) p q - average (m + k + 1) k p q = _
  rw [average_merge_difference]
  unfold tiltNormalizer
  congr 1
  apply congrArg (expectation m p)
  funext s
  have hk : (5 : ℝ) + ((k + s : ℕ) : ℝ) = 5 + (s : ℝ) + k := by push_cast; ring
  have hks : (5 : ℝ) + ((k + s + 1 : ℕ) : ℝ) = 5 + (s : ℝ) + k + 1 := by
    push_cast
    ring
  have hs : (5 : ℝ) + ((s + 1 : ℕ) : ℝ) = 5 + (s : ℝ) + 1 := by push_cast; ring
  simp only [q]
  rw [hk, hks, hs]
  rfl

theorem inputEntropyMean_merge_difference (m k : ℕ) (p : ℝ) :
    inputEntropyMean (m + k + 1) (k + 1) p - inputEntropyMean (m + k + 1) k p =
      p * (1 - p) * expectation m p (fun s => mixedH k (5 + (s : ℝ))) := by
  change average (m + k + 1) (k + 1) p (fun s => Real.binEntropy (q s)) -
    average (m + k + 1) k p (fun s => Real.binEntropy (q s)) = _
  rw [average_merge_difference]
  congr 1
  apply congrArg (expectation m p)
  funext s
  have hk : (5 : ℝ) + ((k + s : ℕ) : ℝ) = 5 + (s : ℝ) + k := by push_cast; ring
  have hks : (5 : ℝ) + ((k + s + 1 : ℕ) : ℝ) = 5 + (s : ℝ) + k + 1 := by
    push_cast
    ring
  have hs : (5 : ℝ) + ((s + 1 : ℕ) : ℝ) = 5 + (s : ℝ) + 1 := by push_cast; ring
  simp only [q]
  rw [hk, hks, hs]
  rfl

end InformationChannelSmoothness


namespace InformationChannelRegularity

open InformationReciprocal

theorem sum_binomialWeight (m : ℕ) (p : ℝ) :
    ∑ s ∈ Finset.range (m + 1), binomialWeight m s p = 1 := by
  have h := add_pow p (1 - p) m
  have heq : p + (1 - p) = 1 := by ring
  rw [heq, one_pow] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro s hs
  unfold binomialWeight
  ring

theorem binomialWeight_nonneg (m s : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ binomialWeight m s p := by
  unfold binomialWeight
  have hp0 := hp.1
  have hp1 := hp.2
  positivity

theorem expectation_zero (m : ℕ) (f : ℕ → ℝ) : expectation m 0 f = f 0 := by
  unfold expectation weightedMean
  rw [Finset.sum_eq_single 0]
  · simp [binomialWeight]
  · intro s hs hs0
    simp [binomialWeight, zero_pow hs0]
  · simp

theorem expectation_one (m : ℕ) (f : ℕ → ℝ) : expectation m 1 f = f m := by
  unfold expectation weightedMean
  rw [Finset.sum_eq_single m]
  · simp [binomialWeight]
  · intro s hs hsm
    have hlt : s < m := by have hh := Finset.mem_range.mp hs; omega
    have hne : m - s ≠ 0 := by omega
    simp [binomialWeight, zero_pow hne]
  · simp

theorem continuous_expectation (m : ℕ) (f : ℕ → ℝ) :
    Continuous (fun p : ℝ => expectation m p f) := by
  unfold expectation weightedMean binomialWeight
  fun_prop

theorem continuous_average (n k : ℕ) (f : ℕ → ℝ) :
    Continuous (fun p : ℝ => average n k p f) := by
  unfold average expectation weightedMean binomialWeight
  fun_prop

theorem continuous_inputMean (n k : ℕ) : Continuous (inputMean n k) :=
  continuous_average n k q

theorem continuous_inputEntropyMean (n k : ℕ) : Continuous (inputEntropyMean n k) :=
  continuous_average n k (fun s => Real.binEntropy (q s))

theorem continuous_information (n k : ℕ) : Continuous (information n k) := by
  unfold information
  exact (Real.binEntropy_continuous.comp (continuous_inputMean n k)).sub
    (continuous_inputEntropyMean n k)

theorem inputMean_zero (n k : ℕ) : inputMean n k 0 = q 0 := by
  simp only [inputMean, average, expectation_zero]
  ring

theorem inputMean_one (n k : ℕ) (hk : k ≤ n) : inputMean n k 1 = q n := by
  simp only [inputMean, average, expectation_one]
  simp [Nat.add_sub_of_le hk]

theorem inputEntropyMean_zero (n k : ℕ) :
    inputEntropyMean n k 0 = Real.binEntropy (q 0) := by
  simp only [inputEntropyMean, average, expectation_zero]
  ring

theorem inputEntropyMean_one (n k : ℕ) (hk : k ≤ n) :
    inputEntropyMean n k 1 = Real.binEntropy (q n) := by
  simp only [inputEntropyMean, average, expectation_one]
  simp [Nat.add_sub_of_le hk]

theorem information_zero (n k : ℕ) : information n k 0 = 0 := by
  simp [information, inputMean_zero, inputEntropyMean_zero]

theorem information_one (n k : ℕ) (hk : k ≤ n) : information n k 1 = 0 := by
  simp [information, inputMean_one n k hk, inputEntropyMean_one n k hk]

theorem expectation_bounds (m : ℕ) (p L U : ℝ) (f : ℕ → ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ s ≤ m, L ≤ f s ∧ f s ≤ U) :
    L ≤ expectation m p f ∧ expectation m p f ≤ U := by
  have hunit := sum_binomialWeight m p
  have hconst (c : ℝ) :
      (∑ s ∈ Finset.range (m + 1), binomialWeight m s p * c) = c := by
    rw [← Finset.sum_mul, hunit, one_mul]
  constructor
  · rw [← hconst L]
    unfold expectation weightedMean
    apply Finset.sum_le_sum
    intro s hs
    exact mul_le_mul_of_nonneg_left (hf s (by have hh := Finset.mem_range.mp hs; omega)).1
      (binomialWeight_nonneg m s p hp)
  · rw [← hconst U]
    unfold expectation weightedMean
    apply Finset.sum_le_sum
    intro s hs
    exact mul_le_mul_of_nonneg_left (hf s (by have hh := Finset.mem_range.mp hs; omega)).2
      (binomialWeight_nonneg m s p hp)

theorem q_antitone : Antitone q := by
  intro a b hab
  unfold q
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_left hab 5

theorem inputMean_bounds (n k : ℕ) (p : ℝ) (hk : k ≤ n)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    q n ≤ inputMean n k p ∧ inputMean n k p ≤ q 0 := by
  unfold inputMean average
  apply expectation_bounds (n - k) p (q n) (q 0) _ hp
  intro s hs
  have hsn : s ≤ n := by omega
  have hksn : k + s ≤ n := by omega
  have hl1 := q_antitone hsn
  have hl2 := q_antitone hksn
  have hu1 := q_antitone (Nat.zero_le s)
  have hu2 := q_antitone (Nat.zero_le (k + s))
  have hp0 := hp.1
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hl1 hp1
    have h2 := mul_le_mul_of_nonneg_left hl2 hp0
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_left hu1 hp1
    have h2 := mul_le_mul_of_nonneg_left hu2 hp0
    nlinarith

theorem information_image_bddAbove (n k : ℕ) :
    BddAbove (information n k '' Set.Icc (0 : ℝ) 1) :=
  isCompact_Icc.bddAbove_image (continuous_information n k).continuousOn

theorem exists_information_maximizer (n k : ℕ) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (0 : ℝ) 1,
      information n k q ≤ information n k p := by
  exact isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num))
    (continuous_information n k).continuousOn

theorem capacity_le_of_pointwise_match (n k l : ℕ)
    (hmatch : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1,
      information n k p ≤ information n l q) :
    capacity n k ≤ capacity n l := by
  unfold capacity
  apply csSup_le
  · exact Set.Nonempty.image _ (Set.nonempty_Icc.mpr (by norm_num))
  · rintro y ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hle⟩ := hmatch p hp
    exact hle.trans (le_csSup (information_image_bddAbove n l) ⟨q, hq, rfl⟩)

end InformationChannelRegularity


namespace InformationLocalMeanmatched

theorem exists_local_meanmatched_curve (A0 A1 : ℝ → ℝ)
    (hA0 : ContDiff ℝ 1 A0) (hA1 : ContDiff ℝ 1 A1) (ρ0 p0 : ℝ)
    (hc : (1 - ρ0) * deriv A0 p0 + ρ0 * deriv A1 p0 ≠ 0) :
    ∃ g : ℝ → ℝ, g ρ0 = p0 ∧
      HasDerivAt g
        (-(A1 p0 - A0 p0) / ((1 - ρ0) * deriv A0 p0 + ρ0 * deriv A1 p0)) ρ0 ∧
      ∀ᶠ ρ in 𝓝 ρ0,
        (1 - ρ) * A0 (g ρ) + ρ * A1 (g ρ) =
          (1 - ρ0) * A0 p0 + ρ0 * A1 p0 := by
  let f : ℝ → ℝ → ℝ := fun ρ p => (1 - ρ) * A0 p + ρ * A1 p
  let f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ :=
    fun _ p => toSpanSingleton ℝ (A1 p - A0 p)
  let f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ :=
    fun ρ p => toSpanSingleton ℝ ((1 - ρ) * deriv A0 p + ρ * deriv A1 p)
  have df₁ : ∀ᶠ v : ℝ × ℝ in 𝓝 (ρ0, p0),
      HasFDerivAt (f · v.2) (f₁ v.1 v.2) v.1 := by
    apply Filter.Eventually.of_forall
    intro v
    apply HasDerivAt.hasFDerivAt
    have h := ((((hasDerivAt_const v.1 (1 : ℝ)).sub (hasDerivAt_id v.1)).mul_const
      (A0 v.2)).add ((hasDerivAt_id v.1).mul_const (A1 v.2)))
    exact h.congr_deriv (by ring)
  have df₂ : ∀ᶠ v : ℝ × ℝ in 𝓝 (ρ0, p0),
      HasFDerivAt (f v.1 ·) (f₂ v.1 v.2) v.2 := by
    apply Filter.Eventually.of_forall
    intro v
    exact (((hA0.differentiable (by norm_num) v.2).hasDerivAt.const_mul (1 - v.1)).add
      ((hA1.differentiable (by norm_num) v.2).hasDerivAt.const_mul v.1)).hasFDerivAt
  have cf₁ : ContinuousAt (Function.uncurry f₁) (ρ0, p0) := by
    have h : Continuous (fun v : ℝ × ℝ => A1 v.2 - A0 v.2) :=
      (hA1.continuous.comp continuous_snd).sub (hA0.continuous.comp continuous_snd)
    exact ((toSpanSingletonCLE : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ)).continuous.comp h).continuousAt
  have cf₂ : ContinuousAt (Function.uncurry f₂) (ρ0, p0) := by
    have h : Continuous (fun v : ℝ × ℝ =>
        (1 - v.1) * deriv A0 v.2 + v.1 * deriv A1 v.2) :=
      ((continuous_const.sub continuous_fst).mul
        (hA0.continuous_deriv_one.comp continuous_snd)).add
        (continuous_fst.mul (hA1.continuous_deriv_one.comp continuous_snd))
    exact ((toSpanSingletonCLE : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ)).continuous.comp h).continuousAt
  let c : ℝ := (1 - ρ0) * deriv A0 p0 + ρ0 * deriv A1 p0
  have hcn : c ≠ 0 := hc
  have hcomp : (toSpanSingleton ℝ c) ∘L (toSpanSingleton ℝ c⁻¹) =
      ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp [toSpanSingleton_apply, smul_eq_mul, hcn]
  have hcomp' : (toSpanSingleton ℝ c⁻¹) ∘L (toSpanSingleton ℝ c) =
      ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp [toSpanSingleton_apply, smul_eq_mul, hcn]
  have hi : (f₂ ρ0 p0).IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse hcomp hcomp'
  have hinv : (f₂ ρ0 p0).inverse = toSpanSingleton ℝ c⁻¹ :=
    ContinuousLinearMap.inverse_eq hcomp hcomp'
  let g := implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ hi
  refine ⟨g, ?_, ?_, ?_⟩
  · exact eq_of_tendsto_nhds (tendsto_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ hi)
  · have h := (hasStrictFDerivAt_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ hi).hasStrictDerivAt.hasDerivAt
    apply h.congr_deriv
    rw [hinv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      f₁, toSpanSingleton_apply, smul_eq_mul]
    dsimp [c]
    ring
  · exact eventually_apply_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ hi

end InformationLocalMeanmatched



namespace InformationMeanmatchedPath

lemma mixture_hasDerivAt (A₀ A₁ : ℝ → ℝ) (h₀ : Differentiable ℝ A₀)
    (h₁ : Differentiable ℝ A₁) (ρ p : ℝ) :
    HasDerivAt (fun x => (1 - ρ) * A₀ x + ρ * A₁ x)
      ((1 - ρ) * deriv A₀ p + ρ * deriv A₁ p) p :=
  ((h₀ p).hasDerivAt.const_mul (1 - ρ)).add ((h₁ p).hasDerivAt.const_mul ρ)

lemma mixture_deriv_neg (A₀ A₁ : ℝ → ℝ) (ρ p : ℝ)
    (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (h₀ : deriv A₀ p < 0) (h₁ : deriv A₁ p < 0) :
    (1 - ρ) * deriv A₀ p + ρ * deriv A₁ p < 0 := by
  have hleft := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hρ.2) h₀.le
  have hright := mul_nonpos_of_nonneg_of_nonpos hρ.1 h₁.le
  rcases eq_or_lt_of_le hρ.1 with hzero | hpos
  · rw [← hzero]
    simpa using h₀
  · have hstrict := mul_neg_of_pos_of_neg hpos h₁
    linarith

lemma mixture_strictAntiOn (A₀ A₁ : ℝ → ℝ)
    (h₀ : ContDiff ℝ 1 A₀) (h₁ : ContDiff ℝ 1 A₁)
    (hneg₀ : ∀ p ∈ Ioo (0 : ℝ) 1, deriv A₀ p < 0)
    (hneg₁ : ∀ p ∈ Ioo (0 : ℝ) 1, deriv A₁ p < 0)
    (ρ : ℝ) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    StrictAntiOn (fun p => (1 - ρ) * A₀ p + ρ * A₁ p) (Icc (0 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) 1)
  · exact ((h₀.continuous.const_mul (1 - ρ)).add (h₁.continuous.const_mul ρ)).continuousOn
  · intro p hp
    rw [interior_Icc] at hp
    rw [(mixture_hasDerivAt A₀ A₁ h₀.differentiable_one h₁.differentiable_one ρ p).deriv]
    exact mixture_deriv_neg A₀ A₁ ρ p hρ (hneg₀ p hp) (hneg₁ p hp)

lemma exists_interior_mean_root (A₀ A₁ : ℝ → ℝ) (lo hi a ρ : ℝ)
    (h₀ : Continuous A₀) (h₁ : Continuous A₁)
    (h₀zero : A₀ 0 = hi) (h₁zero : A₁ 0 = hi)
    (h₀one : A₀ 1 = lo) (h₁one : A₁ 1 = lo)
    (ha : a ∈ Ioo lo hi) :
    ∃ p ∈ Ioo (0 : ℝ) 1, (1 - ρ) * A₀ p + ρ * A₁ p = a := by
  let f : ℝ → ℝ := fun p => (1 - ρ) * A₀ p + ρ * A₁ p
  have hf : Continuous f := (h₀.const_mul (1 - ρ)).add (h₁.const_mul ρ)
  have hfzero : f 0 = hi := by dsimp [f]; rw [h₀zero, h₁zero]; ring
  have hfone : f 1 = lo := by dsimp [f]; rw [h₀one, h₁one]; ring
  have ha' : a ∈ Icc (f 1) (f 0) := by rw [hfzero, hfone]; exact ⟨ha.1.le, ha.2.le⟩
  obtain ⟨p, hp, hpa⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    hf.continuousOn ha'
  refine ⟨p, ⟨?_, ?_⟩, hpa⟩
  · by_contra hx
    have hpe : p = 0 := by linarith [hp.1]
    rw [hpe, hfzero] at hpa
    linarith [ha.2]
  · by_contra hx
    have hpe : p = 1 := by linarith [hp.2]
    rw [hpe, hfone] at hpa
    linarith [ha.1]

lemma mixture_along_hasDerivWithinAt (B₀ B₁ g : ℝ → ℝ)
    (h₀ : Differentiable ℝ B₀) (h₁ : Differentiable ℝ B₁)
    (ρ g' : ℝ) (D : Set ℝ) (hg : HasDerivWithinAt g g' D ρ) :
    HasDerivWithinAt (fun r => (1 - r) * B₀ (g r) + r * B₁ (g r))
      (B₁ (g ρ) - B₀ (g ρ) +
        ((1 - ρ) * deriv B₀ (g ρ) + ρ * deriv B₁ (g ρ)) * g') D ρ := by
  have hid : HasDerivWithinAt (fun r : ℝ => r) 1 D ρ := hasDerivWithinAt_id ρ D
  have hconst : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) 0 D ρ :=
    hasDerivWithinAt_const ρ D 1
  have hb₀ := (h₀ (g ρ)).hasDerivAt.comp_hasDerivWithinAt ρ hg
  have hb₁ := (h₁ (g ρ)).hasDerivAt.comp_hasDerivWithinAt ρ hg
  apply (((hconst.sub hid).mul hb₀).add (hid.mul hb₁)).congr_deriv
  dsimp only [Pi.sub_apply, Function.comp_apply]
  ring

lemma meanmatched_slope_nonpos (DA DB dA dB : ℝ) (hDA : DA < 0)
    (hdet : 0 ≤ dB * DA - DB * dA) :
    dB + DB * (-dA / DA) ≤ 0 := by
  have heq : dB + DB * (-dA / DA) = (dB * DA - DB * dA) / DA := by
    field_simp [ne_of_lt hDA]
    ring
  rw [heq]
  exact div_nonpos_of_nonneg_of_nonpos hdet hDA.le

end InformationMeanmatchedPath


namespace InformationMeanmatchedPath

lemma mean_root_hasDerivWithinAt (A₀ A₁ path : ℝ → ℝ) (a : ℝ)
    (h₀ : ContDiff ℝ 1 A₀) (h₁ : ContDiff ℝ 1 A₁)
    (hneg₀ : ∀ p ∈ Ioo (0 : ℝ) 1, deriv A₀ p < 0)
    (hneg₁ : ∀ p ∈ Ioo (0 : ℝ) 1, deriv A₁ p < 0)
    (hpath : ∀ ρ ∈ Icc (0 : ℝ) 1, path ρ ∈ Ioo (0 : ℝ) 1 ∧
      (1 - ρ) * A₀ (path ρ) + ρ * A₁ (path ρ) = a)
    (ρ : ℝ) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt path
      (-(A₁ (path ρ) - A₀ (path ρ)) /
        ((1 - ρ) * deriv A₀ (path ρ) + ρ * deriv A₁ (path ρ)))
      (Icc (0 : ℝ) 1) ρ := by
  have hDneg := mixture_deriv_neg A₀ A₁ ρ (path ρ) hρ
    (hneg₀ (path ρ) (hpath ρ hρ).1) (hneg₁ (path ρ) (hpath ρ hρ).1)
  obtain ⟨g, hbase, hg, hgeq⟩ := InformationLocalMeanmatched.exists_local_meanmatched_curve
    A₀ A₁ h₀ h₁ ρ (path ρ) (ne_of_lt hDneg)
  have hginside : ∀ᶠ r in 𝓝 ρ, g r ∈ Ioo (0 : ℝ) 1 := by
    apply hg.continuousAt.eventually
    apply isOpen_Ioo.mem_nhds
    rw [hbase]
    exact (hpath ρ hρ).1
  have heq : path =ᶠ[𝓝[Icc (0 : ℝ) 1] ρ] g := by
    filter_upwards [hginside.filter_mono nhdsWithin_le_nhds,
      hgeq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hgin hge hr
    apply (mixture_strictAntiOn A₀ A₁ h₀ h₁ hneg₀ hneg₁ r hr).injOn
      ⟨(hpath r hr).1.1.le, (hpath r hr).1.2.le⟩ ⟨hgin.1.le, hgin.2.le⟩
    dsimp only
    rw [(hpath r hr).2, hge, (hpath ρ hρ).2]
  exact hg.hasDerivWithinAt.congr_of_eventuallyEq heq hbase.symm

theorem interior_meanmatched_comparison (A₀ A₁ B₀ B₁ : ℝ → ℝ) (lo hi a : ℝ)
    (hA₀ : ContDiff ℝ 1 A₀) (hA₁ : ContDiff ℝ 1 A₁)
    (hB₀ : ContDiff ℝ 1 B₀) (hB₁ : ContDiff ℝ 1 B₁)
    (h₀zero : A₀ 0 = hi) (h₁zero : A₁ 0 = hi)
    (h₀one : A₀ 1 = lo) (h₁one : A₁ 1 = lo)
    (hneg₀ : ∀ p ∈ Ioo (0 : ℝ) 1, deriv A₀ p < 0)
    (hneg₁ : ∀ p ∈ Ioo (0 : ℝ) 1, deriv A₁ p < 0)
    (hdet : ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ p ∈ Ioo (0 : ℝ) 1,
      0 ≤ (B₁ p - B₀ p) * ((1 - ρ) * deriv A₀ p + ρ * deriv A₁ p) -
        ((1 - ρ) * deriv B₀ p + ρ * deriv B₁ p) * (A₁ p - A₀ p))
    (ha : a ∈ Ioo lo hi) :
    ∃ p₀ ∈ Ioo (0 : ℝ) 1, ∃ p₁ ∈ Ioo (0 : ℝ) 1,
      A₀ p₀ = a ∧ A₁ p₁ = a ∧ B₁ p₁ ≤ B₀ p₀ := by
  classical
  choose path hinside hmean using fun ρ : ℝ => exists_interior_mean_root A₀ A₁ lo hi a ρ
    hA₀.continuous hA₁.continuous h₀zero h₁zero h₀one h₁one ha
  have hpath : ∀ ρ ∈ Icc (0 : ℝ) 1, path ρ ∈ Ioo (0 : ℝ) 1 ∧
      (1 - ρ) * A₀ (path ρ) + ρ * A₁ (path ρ) = a :=
    fun ρ _ => ⟨hinside ρ, hmean ρ⟩
  have hpathD := mean_root_hasDerivWithinAt A₀ A₁ path a hA₀ hA₁ hneg₀ hneg₁ hpath
  have hpathC : ContinuousOn path (Icc (0 : ℝ) 1) :=
    fun ρ hρ => (hpathD ρ hρ).continuousWithinAt
  let Q : ℝ → ℝ := fun ρ => (1 - ρ) * B₀ (path ρ) + ρ * B₁ (path ρ)
  have hQC : ContinuousOn Q (Icc (0 : ℝ) 1) :=
    ((continuousOn_const.sub continuousOn_id).mul
      (hB₀.continuous.comp_continuousOn hpathC)).add
      (continuousOn_id.mul (hB₁.continuous.comp_continuousOn hpathC))
  let slope : ℝ → ℝ := fun ρ => B₁ (path ρ) - B₀ (path ρ) +
    ((1 - ρ) * deriv B₀ (path ρ) + ρ * deriv B₁ (path ρ)) *
      (-(A₁ (path ρ) - A₀ (path ρ)) /
        ((1 - ρ) * deriv A₀ (path ρ) + ρ * deriv A₁ (path ρ)))
  have hQD : ∀ ρ ∈ interior (Icc (0 : ℝ) 1),
      HasDerivWithinAt Q (slope ρ) (interior (Icc (0 : ℝ) 1)) ρ := by
    intro ρ hρ
    exact (mixture_along_hasDerivWithinAt B₀ B₁ path hB₀.differentiable_one
      hB₁.differentiable_one ρ _ _ (hpathD ρ (interior_subset hρ))).mono interior_subset
  have hslope : ∀ ρ ∈ interior (Icc (0 : ℝ) 1), slope ρ ≤ 0 := by
    intro ρ hρ
    exact meanmatched_slope_nonpos _ _ _ _
      (mixture_deriv_neg A₀ A₁ ρ (path ρ) (interior_subset hρ)
        (hneg₀ _ (hinside ρ)) (hneg₁ _ (hinside ρ)))
      (hdet ρ (interior_subset hρ) (path ρ) (hinside ρ))
  have hanti : AntitoneOn Q (Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1) hQC hQD hslope
  refine ⟨path 0, hinside 0, path 1, hinside 1, ?_, ?_, ?_⟩
  · simpa using hmean 0
  · simpa using hmean 1
  · simpa [Q] using hanti (by norm_num : (0 : ℝ) ∈ Icc 0 1)
      (by norm_num : (1 : ℝ) ∈ Icc 0 1) (by norm_num : (0 : ℝ) ≤ 1)

theorem interior_point_meanmatched_comparison (A₀ A₁ B₀ B₁ : ℝ → ℝ) (lo hi : ℝ)
    (hA₀ : ContDiff ℝ 1 A₀) (hA₁ : ContDiff ℝ 1 A₁)
    (hB₀ : ContDiff ℝ 1 B₀) (hB₁ : ContDiff ℝ 1 B₁)
    (h₀zero : A₀ 0 = hi) (h₁zero : A₁ 0 = hi)
    (h₀one : A₀ 1 = lo) (h₁one : A₁ 1 = lo)
    (hneg₀ : ∀ p ∈ Ioo (0 : ℝ) 1, deriv A₀ p < 0)
    (hneg₁ : ∀ p ∈ Ioo (0 : ℝ) 1, deriv A₁ p < 0)
    (hdet : ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ p ∈ Ioo (0 : ℝ) 1,
      0 ≤ (B₁ p - B₀ p) * ((1 - ρ) * deriv A₀ p + ρ * deriv A₁ p) -
        ((1 - ρ) * deriv B₀ p + ρ * deriv B₁ p) * (A₁ p - A₀ p))
    (p₀ : ℝ) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ p₁ ∈ Ioo (0 : ℝ) 1, A₁ p₁ = A₀ p₀ ∧ B₁ p₁ ≤ B₀ p₀ := by
  have hanti₀ : StrictAntiOn A₀ (Icc (0 : ℝ) 1) := by
    simpa using mixture_strictAntiOn A₀ A₁ hA₀ hA₁ hneg₀ hneg₁ 0
      (by norm_num : (0 : ℝ) ∈ Icc 0 1)
  have hp₀closed : p₀ ∈ Icc (0 : ℝ) 1 := ⟨hp₀.1.le, hp₀.2.le⟩
  have ha : A₀ p₀ ∈ Ioo lo hi := by
    constructor
    · rw [← h₀one]
      exact hanti₀ hp₀closed (by norm_num) hp₀.2
    · rw [← h₀zero]
      exact hanti₀ (by norm_num) hp₀closed hp₀.1
  obtain ⟨q₀, hq₀, p₁, hp₁, heq₀, heq₁, hcomp⟩ :=
    interior_meanmatched_comparison A₀ A₁ B₀ B₁ lo hi (A₀ p₀)
      hA₀ hA₁ hB₀ hB₁ h₀zero h₁zero h₀one h₁one hneg₀ hneg₁ hdet ha
  have hsame : q₀ = p₀ := hanti₀.injOn ⟨hq₀.1.le, hq₀.2.le⟩ hp₀closed heq₀
  rw [hsame] at hcomp
  exact ⟨p₁, hp₁, heq₁, hcomp⟩

end InformationMeanmatchedPath


namespace InformationReciprocalCapacity
open InformationReciprocal InformationChannelRegularity InformationChannelSmoothness
  InformationReciprocalDerivatives InformationChannelDeterminant InformationReciprocalRatio

lemma old_mean_deriv_negative (m k : ℕ) (hk : 1≤k) (p : ℝ) (hp : p∈Ioo (0:ℝ) 1) :
    deriv (inputMean (m+k+1) k) p < 0 := by
  rw [(hasDerivAt_inputMean_old m k p).deriv]
  exact neg_neg_of_pos (expectation_kernelG0_pos m k p hp.1 hp.2 hk)

lemma new_mean_deriv_negative (m k : ℕ) (p : ℝ) (hp : p∈Ioo (0:ℝ) 1) :
    deriv (inputMean (m+k+1) (k+1)) p < 0 := by
  rw [(hasDerivAt_inputMean_new m k p).deriv]
  exact neg_neg_of_pos (expectation_kernelG1_pos m k p hp.1 hp.2)

lemma mixed_channel_determinant_nonnegative (m k : ℕ) (hk : 1≤k) (ρ p : ℝ)
    (hρ : ρ∈Icc (0:ℝ) 1) (hp : p∈Ioo (0:ℝ) 1) :
    0 ≤ (inputEntropyMean (m+k+1) (k+1) p-inputEntropyMean (m+k+1) k p)*
        ((1-ρ)*deriv (inputMean (m+k+1) k) p+ρ*deriv (inputMean (m+k+1) (k+1)) p)-
      ((1-ρ)*deriv (inputEntropyMean (m+k+1) k) p+ρ*deriv (inputEntropyMean (m+k+1) (k+1)) p)*
        (inputMean (m+k+1) (k+1) p-inputMean (m+k+1) k p) := by
  rw [inputEntropyMean_merge_difference,inputMean_merge_difference,
    (hasDerivAt_inputMean_old m k p).deriv,(hasDerivAt_inputMean_new m k p).deriv,
    (hasDerivAt_inputEntropyMean_old m k p).deriv,(hasDerivAt_inputEntropyMean_new m k p).deriv]
  have h0 := determinant_zero_nonnegative m k p hp.1 hp.2 hk
  have h1 := determinant_one_nonnegative m k p hp.1 hp.2 hk
  have hmix := add_nonneg (mul_nonneg (sub_nonneg.mpr hρ.2) h0) (mul_nonneg hρ.1 h1)
  have hmul := mul_nonneg (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le)) hmix
  calc
    0 ≤ p*(1-p)*((1-ρ)*(expectation m p (fun s=>kernelJ0 m k p (5+s))*tiltNormalizer m k p-
        expectation m p (fun s=>kernelG0 m k p (5+s))*expectation m p (fun s=>mixedH k (5+s)))+
      ρ*(expectation m p (fun s=>kernelJ1 m k s)*tiltNormalizer m k p-
        expectation m p (fun s=>kernelG1 m k s)*expectation m p (fun s=>mixedH k (5+s)))) := hmul
    _ = _ := by ring

/-- Adjacent separately optimized channel capacities for the original fixed
reciprocal response q(s)=1/(s+5). -/
theorem capacity_step (m k : ℕ) (hk : 1≤k) :
    capacity (m+k+1) k ≤ capacity (m+k+1) (k+1) := by
  apply capacity_le_of_pointwise_match
  intro p hp
  by_cases hp0 : p=0
  · subst p
    exact ⟨0,by norm_num,by simp only [information_zero, le_refl]⟩
  by_cases hp1 : p=1
  · subst p
    exact ⟨1,by norm_num,by simp only [information_one (m+k+1) k (by omega), information_one (m+k+1) (k+1) (by omega), le_refl]⟩
  have hpi : p∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hp.1 (Ne.symm hp0),lt_of_le_of_ne hp.2 hp1⟩
  obtain ⟨q,hq,hmean,hentropy⟩ := InformationMeanmatchedPath.interior_point_meanmatched_comparison
    (inputMean (m+k+1) k) (inputMean (m+k+1) (k+1))
    (inputEntropyMean (m+k+1) k) (inputEntropyMean (m+k+1) (k+1))
    (InformationReciprocal.q (m+k+1)) (InformationReciprocal.q 0)
    (contDiff_inputMean _ _) (contDiff_inputMean _ _)
    (contDiff_inputEntropyMean _ _) (contDiff_inputEntropyMean _ _)
    (inputMean_zero _ _) (inputMean_zero _ _)
    (inputMean_one _ _ (by omega)) (inputMean_one _ _ (by omega))
    (fun x hx => old_mean_deriv_negative m k hk x hx)
    (fun x hx => new_mean_deriv_negative m k x hx)
    (fun ρ hρ p hp => mixed_channel_determinant_nonnegative m k hk ρ p hρ hp) p hpi
  refine ⟨q,⟨hq.1.le,hq.2.le⟩,?_⟩
  unfold information
  rw [hmean]
  exact sub_le_sub_left hentropy _

/-- The full all-n fixed reciprocal-channel capacity chain. -/
theorem capacity_chain (n k : ℕ) (hk : 1≤k) (hkn : k<n) :
    capacity n k ≤ capacity n (k+1) := by
  have hn : (n-k-1)+k+1=n := by omega
  simpa only [hn] using capacity_step (n-k-1) k hk

end InformationReciprocalCapacity


/-- Exact-type proof of the newly proposed original fixed-channel statement.
The imported statement placeholder is used only to fix the expected type. -/
theorem OMA.solution : type_of% @OMA.S_mo_418877_fixed_reciprocal.main := by
  intro n k hk hkn
  change InformationReciprocal.capacity n k ≤ InformationReciprocal.capacity n (k + 1)
  exact InformationReciprocalCapacity.capacity_chain n k hk hkn
