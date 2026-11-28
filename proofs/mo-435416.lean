import OMAStatements.S_mo_435416
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
For positive excess j, the profile is log(C(k+j,k))/j. This is a running
average of decreasing log increments. Its binomial-size-biased weights tilt
monotonically with p. Pairing opposite index orders in the products of the
two sums proves strict monotonicity whenever the profile is nonconstant.
Factoring out p^(k+1) removes the removable zero at the left endpoint.
-/
open OMA.S_mo_435416

/-! Shape of the excess-normalized log binomial coefficient. -/
namespace TruncatedBinomialProfile

noncomputable def profile (k j : ℕ) : ℝ :=
  Real.log ((k+j).choose k : ℝ) / (j : ℝ)

noncomputable def total (k j : ℕ) : ℝ := Real.log ((k+j).choose j : ℝ)

noncomputable def increment (k j : ℕ) : ℝ :=
  Real.log (((k : ℝ) + j + 1) / ((j : ℝ) + 1))

theorem profile_eq_total (k j : ℕ) : profile k j = total k j / (j : ℝ) := by
  rw [profile, total, Nat.choose_symm_add (a := k) (b := j)]

theorem total_succ (k j : ℕ) : total k (j+1) = total k j + increment k j := by
  have hp : (0 : ℝ) < ((k+j).choose j : ℝ) := by exact_mod_cast Nat.choose_pos (show j ≤ k+j by omega)
  have hn : (0 : ℝ) < ((k+j+1).choose (j+1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show j+1 ≤ k+j+1 by omega)
  have hm : ((k : ℝ) + j + 1) * ((k+j).choose j : ℝ) =
      ((k+j+1).choose (j+1) : ℝ) * ((j : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (k+j) j
  have hl := congrArg Real.log hm
  rw [Real.log_mul (by positivity) hp.ne', Real.log_mul hn.ne' (by positivity)] at hl
  change Real.log ((k+j+1).choose (j+1) : ℝ) = _ + _
  rw [total, increment, Real.log_div (by positivity) (by positivity)]
  linarith

theorem increment_strict_next {k : ℕ} (hk : 0 < k) (j : ℕ) :
    increment k (j+1) < increment k j := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold increment
  push_cast
  apply Real.log_lt_log (by positivity)
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

theorem total_dominates_next {k : ℕ} (hk : 0 < k) (j : ℕ) :
    (j : ℝ) * increment k j ≤ total k j := by
  induction j with
  | zero => simp [total]
  | succ j ih =>
    rw [total_succ]
    have hs := (increment_strict_next hk j).le
    have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ (j : ℝ)+1 by positivity)
    push_cast
    linarith

theorem total_strictly_dominates_next {k j : ℕ} (hk : 0 < k) (hj : 0 < j) :
    (j : ℝ) * increment k j < total k j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hs := increment_strict_next hk i
  have hmul := mul_lt_mul_of_pos_left hs (show 0 < (i : ℝ)+1 by positivity)
  have hi := total_dominates_next hk i
  rw [total_succ]
  push_cast
  linarith

theorem profile_succ_lt {k j : ℕ} (hk : 0 < k) (hj : 0 < j) :
    profile k (j+1) < profile k j := by
  rw [profile_eq_total,profile_eq_total,total_succ]
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  push_cast
  apply (div_lt_div_iff₀ (by positivity) hj').mpr
  nlinarith [total_strictly_dominates_next hk hj]

theorem profile_strict_decreasing {k i j : ℕ} (hk : 0 < k) (hi : 0 < i) (hij : i < j) :
    profile k j < profile k i := by
  have h : StrictAnti (fun s => profile k (s+1)) :=
    strictAnti_nat_of_succ_lt (fun s => profile_succ_lt hk (Nat.succ_pos s))
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt hij).ne'
  exact h (Nat.lt_of_succ_lt_succ hij)

theorem profile_weak_decreasing (k : ℕ) {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) :
    profile k j ≤ profile k i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [profile]
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (profile_strict_decreasing hk hi hlt).le

theorem profile_one (k : ℕ) : profile k 1 = Real.log ((k : ℝ) + 1) := by
  simp [profile_eq_total,total]

theorem profile_endpoint_bounds {n k j : ℕ} (hlo : 0 < j) (hhi : j ≤ n-k) :
    profile k (n-k) ≤ profile k j ∧ profile k j ≤ Real.log ((k : ℝ)+1) := by
  exact ⟨profile_weak_decreasing k hlo hhi, (profile_one k) ▸ profile_weak_decreasing k (i:=1) (by decide) hlo⟩

end TruncatedBinomialProfile


namespace TruncatedBinomialTilt
open Finset
open scoped BigOperators

theorem sum_cross {ι : Type*} [Fintype ι] (v w f : ι → ℝ) :
    (∑ i, ∑ j, (f i-f j)*(v i*w j-v j*w i)) =
      2*((∑ i, v i*f i)*(∑ j, w j) - (∑ i, w i*f i)*(∑ j, v j)) := by
  have flip (g : ι → ι → ℝ) : (∑ i, ∑ j, g i j) = ∑ i, ∑ j, g j i := Finset.sum_comm
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Fintype.sum_mul_sum]
  rw [flip (fun i j => f j * (v i * w j)), flip (fun i j => f j * (v j * w i))]
  simp_rw [mul_assoc, mul_left_comm, mul_comm]
  ring_nf
  simp_rw [show ∀ i j, v j * w i * f i = w i * v j * f i by intro i j; ring]

theorem determinant_nonneg (m i j : ℕ) (hi : i ≤ j) (hj : j ≤ m)
    (p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    (p^i*(1-p)^(m-i))*(q^j*(1-q)^(m-j)) -
      (p^j*(1-p)^(m-j))*(q^i*(1-q)^(m-i)) ≥ 0 := by
  have hpow := pow_le_pow_left₀ (mul_nonneg hp (sub_nonneg.mpr hq))
    (show p*(1-q) ≤ q*(1-p) by linarith) (j-i)
  have hc : 0 ≤ (p^i*q^i)*((1-p)^(m-j)*(1-q)^(m-j)) := by
    have := hpq.trans hq; have := hp.trans hpq
    positivity
  have h := mul_nonneg hc (sub_nonneg.mpr hpow)
  rw [mul_pow,mul_pow] at h
  have hj' : j = i + (j-i) := by omega
  have hm : m-i = m-j+(j-i) := by omega
  rw [hm, pow_add, pow_add]
  nth_rw 1 [show q^j = q^i*q^(j-i) by rw [← pow_add, ← hj']]
  nth_rw 1 [show p^j = p^i*p^(j-i) by rw [← pow_add, ← hj']]
  linarith only [h]

theorem determinant_pos_end (m : ℕ) (hm : 0 < m) (p q : ℝ)
    (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) :
    (1-p)^m*q^m - p^m*(1-q)^m > 0 := by
  have h := pow_lt_pow_left₀ (show p*(1-q) < (1-p)*q by linarith)
    (mul_nonneg hp (sub_nonneg.mpr hq)) hm.ne'
  simpa only [mul_pow, sub_pos] using h

end TruncatedBinomialTilt

namespace TruncatedBinomialLaw
open Finset TruncatedBinomialProfile
open scoped BigOperators

noncomputable def coefficient (k m : ℕ) (j : Fin (m+1)) : ℝ :=
  (j.val + 1 : ℕ) * (((k+1+m).choose (k+1+j.val) : ℕ) : ℝ)

noncomputable def shape (m : ℕ) (p : ℝ) (j : Fin (m+1)) : ℝ :=
  p^j.val * (1-p)^(m-j.val)

noncomputable def weight (k m : ℕ) (p : ℝ) (j : Fin (m+1)) : ℝ :=
  coefficient k m j * shape m p j

noncomputable def weightedRatio (k m : ℕ) (p : ℝ) : ℝ :=
  (∑ j : Fin (m+1), weight k m p j * profile k (j.val+1)) / ∑ j, weight k m p j

end TruncatedBinomialLaw

namespace TruncatedBinomialLaw
open Finset TruncatedBinomialProfile TruncatedBinomialTilt
open scoped BigOperators

theorem coefficient_pos (k m : ℕ) (i : Fin (m+1)) : 0 < coefficient k m i := by
  have hc : 0 < (k+1+m).choose (k+1+i.val) := Nat.choose_pos (by omega)
  unfold coefficient
  positivity

theorem weight_nonneg (k m : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (i : Fin (m+1)) : 0 ≤ weight k m p i := by
  unfold weight shape
  exact mul_nonneg (coefficient_pos k m i).le (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _))

theorem weight_sum_pos (k m : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 < ∑ i, weight k m p i := by
  apply Finset.sum_pos' (fun i _ => weight_nonneg k m p hp hp' i)
  rcases lt_or_eq_of_le hp' with h | rfl
  · refine ⟨0, mem_univ _, ?_⟩
    simp only [weight,shape,Fin.val_zero,pow_zero,one_mul,Nat.sub_zero]
    exact mul_pos (coefficient_pos _ _ _) (pow_pos (sub_pos.mpr h) _)
  · refine ⟨Fin.last m, mem_univ _, ?_⟩
    simpa only [weight,shape,Fin.val_last,Nat.sub_self,pow_zero,one_pow,mul_one] using coefficient_pos k m (Fin.last m)

theorem weighted_ratio_strict {k m : ℕ} (hk : 0<k) (hm : 0<m)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) :
    weightedRatio k m q < weightedRatio k m p := by
  let v := weight k m p
  let w := weight k m q
  let f (i : Fin (m+1)) := profile k (i.val + 1)
  let t (i j : Fin (m+1)) := (f i-f j)*(v i*w j-v j*w i)
  have term (i j : Fin (m+1)) (hij : i ≤ j) : 0 ≤ t i j := by
    have hr : f j ≤ f i := profile_weak_decreasing k (by omega) (by simpa using hij)
    have hdet := determinant_nonneg m i.val j.val hij (by omega) p q hp hpq.le hq
    have hs : 0 ≤ coefficient k m i * coefficient k m j :=
      mul_nonneg (coefficient_pos _ _ _).le (coefficient_pos _ _ _).le
    unfold t
    apply mul_nonneg (sub_nonneg.mpr hr)
    dsimp only [v,w,weight,shape]
    convert mul_nonneg hs hdet using 1 <;> ring
  have all (i j : Fin (m+1)) : 0 ≤ t i j := by
    rcases le_total i j with h | h
    · exact term i j h
    · have heq : t i j = t j i := by dsimp [t]; ring
      exact heq ▸ term j i h
  have endpos : 0 < t 0 (Fin.last m) := by
    have h0 : f (Fin.last m) < f 0 := profile_strict_decreasing hk (by simp) (by simpa using hm)
    apply mul_pos (sub_pos.mpr h0)
    dsimp only [v,w,weight,shape,Fin.val_zero,Fin.val_last,Nat.sub_zero,Nat.sub_self,pow_zero,one_mul,mul_one]
    simp only [Nat.sub_self, pow_zero, mul_one]
    have hc := mul_pos (coefficient_pos k m 0) (coefficient_pos k m (Fin.last m))
    convert mul_pos hc (determinant_pos_end m hm p q hp hpq hq) using 1 <;> ring
  have hsum : 0 < ∑ i, ∑ j, t i j := by
    apply sum_pos' (fun i _ => sum_nonneg (fun j _ => all i j))
    exact ⟨0, mem_univ _, sum_pos' (fun j _ => all 0 j) ⟨Fin.last m, mem_univ _, endpos⟩⟩
  have heq := sum_cross v w f
  change 0 < ∑ i, ∑ j, (f i-f j)*(v i*w j-v j*w i) at hsum
  rw [heq] at hsum
  have hv := weight_sum_pos k m p hp (hpq.le.trans hq)
  have hw := weight_sum_pos k m q (hp.trans hpq.le) hq
  apply (div_lt_div_iff₀ hw hv).mpr
  change (∑ i, w i * f i) * ∑ i, v i < (∑ i, v i * f i) * ∑ i, w i
  linarith

end TruncatedBinomialLaw

namespace TruncatedBinomialLaw
open Finset TruncatedBinomialProfile
open scoped BigOperators

theorem sum_from_excess (k m : ℕ) (f : ℕ → ℝ) (hz : ∀ x, x ≤ k → f x = 0) :
    ∑ x ∈ range (k+1+m+1), f x = ∑ j : Fin (m+1), f (k+1+j.val) := by
  rw [show k+1+m+1 = (k+1)+(m+1) by omega, Finset.sum_range_add]
  have head : ∑ x ∈ range (k+1), f x = 0 :=
    Finset.sum_eq_zero (fun i hi => hz i (by have := mem_range.mp hi; omega))
  rw [head, zero_add]
  exact (Fin.sum_univ_eq_sum_range (fun i => f (k+1+i)) (m+1)).symm

theorem sourceDenominator_eq (k m : ℕ) (p : ℝ) :
    sourceDenominator (k+1+m) k p = p^(k+1) * ∑ j, weight k m p j := by
  unfold sourceDenominator
  rw [sum_from_excess k m _ (fun x hx => by simp [Nat.sub_eq_zero_of_le hx]), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mass,weight,coefficient,shape, Nat.cast_add,Nat.cast_one]
  rw [show k+1+j.val-k=j.val+1 by omega,
    show k+1+m-(k+1+j.val)=m-j.val by omega, pow_add]
  push_cast
  ring

theorem sourceNumerator_eq (k m : ℕ) (p : ℝ) :
    sourceNumerator (k+1+m) k p =
      p^(k+1) * ∑ j, weight k m p j * profile k (j.val+1) := by
  unfold sourceNumerator
  rw [sum_from_excess k m _ (fun x hx => by simp [Nat.sub_eq_zero_of_le hx]), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [profile_eq_total]
  simp only [mass,weight,coefficient,shape,total]
  rw [show k+1+j.val-k=j.val+1 by omega,
    show k+1+m-(k+1+j.val)=m-j.val by omega, pow_add,
    show k+(j.val+1)=k+1+j.val by omega]
  have hj : (j.val+1 : ℕ) ≠ 0 := by omega
  have hh : (((j.val+1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast hj
  field_simp

theorem sourceRatio_eq (k m : ℕ) (p : ℝ) (hp : 0 < p) :
    sourceRatio (k+1+m) k p = weightedRatio k m p := by
  rw [sourceRatio, sourceDenominator_eq, sourceNumerator_eq, weightedRatio,
    mul_div_mul_left _ _ (pow_ne_zero _ hp.ne')]

theorem denominator_pos (k m : ℕ) {p : ℝ} (hp : 0<p) (hq : p ≤ 1) :
    0 < sourceDenominator (k+1+m) k p := by
  rw [sourceDenominator_eq]
  exact mul_pos (pow_pos hp _) (weight_sum_pos k m p hp.le hq)

theorem endpoint_zero (k m : ℕ) : weightedRatio k m 0 = Real.log ((k:ℝ)+1) := by
  have off (j : Fin (m+1)) (hj : j ≠ 0) : weight k m 0 j = 0 := by
    have h : j.val ≠ 0 := by intro h; apply hj; apply Fin.ext; simpa using h
    simp [weight,shape,zero_pow h]
  have a := sum_eq_single (s := (univ : Finset (Fin (m+1)))) (f := weight k m 0) 0
    (fun j _ hj => off j hj) (by simp)
  have b := sum_eq_single (s := (univ : Finset (Fin (m+1))))
    (f := fun j => weight k m 0 j * profile k (j.val+1)) 0
    (fun j _ hj => by simp [off j hj]) (by simp)
  have h0 : weight k m 0 0 ≠ 0 := by simpa [weight, shape] using (coefficient_pos k m 0).ne'
  rw [weightedRatio, a, b, mul_div_cancel_left₀ _ h0]
  simpa using profile_one k

theorem endpoint_one (k m : ℕ) : weightedRatio k m 1 = profile k (m+1) := by
  have off (j : Fin (m+1)) (hj : j ≠ Fin.last m) : weight k m 1 j = 0 := by
    have h : m-j.val ≠ 0 := by intro h; apply hj; apply Fin.ext; simp; omega
    simp [weight,shape,zero_pow h]
  have a := sum_eq_single (s := (univ : Finset (Fin (m+1)))) (f := weight k m 1) (Fin.last m)
    (fun j _ hj => off j hj) (by simp)
  have b := sum_eq_single (s := (univ : Finset (Fin (m+1))))
    (f := fun j => weight k m 1 j * profile k (j.val+1)) (Fin.last m)
    (fun j _ hj => by simp [off j hj]) (by simp)
  have h1 : weight k m 1 (Fin.last m) ≠ 0 := by simpa [weight,shape] using (coefficient_pos k m (Fin.last m)).ne'
  rw [weightedRatio, a, b, mul_div_cancel_left₀ _ h1]
  rfl

end TruncatedBinomialLaw

namespace TruncatedBinomialLaw
open Finset TruncatedBinomialProfile Filter Set
open scoped BigOperators Topology

theorem weighted_continuousAt (k m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    ContinuousAt (weightedRatio k m) p := by
  unfold weightedRatio weight shape
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  · exact (weight_sum_pos k m p hp hq).ne'

theorem zero_limit (k m : ℕ) :
    Tendsto (sourceRatio (k+1+m) k) (𝓝[>] (0:ℝ)) (𝓝 (Real.log ((k:ℝ)+1))) := by
  have h : Tendsto (weightedRatio k m) (𝓝[>] (0:ℝ)) (𝓝 (weightedRatio k m 0)) :=
    (weighted_continuousAt k m (p:=0) (by norm_num) (by norm_num)).continuousWithinAt
  rw [endpoint_zero] at h
  apply Filter.Tendsto.congr' _ h
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (sourceRatio_eq k m p hp).symm

theorem one_limit (k m : ℕ) :
    Tendsto (sourceRatio (k+1+m) k) (𝓝[<] (1:ℝ)) (𝓝 (profile k (m+1))) := by
  have h : Tendsto (weightedRatio k m) (𝓝[<] (1:ℝ)) (𝓝 (weightedRatio k m 1)) :=
    (weighted_continuousAt k m (p:=1) (by norm_num) (by norm_num)).continuousWithinAt
  rw [endpoint_one] at h
  apply Filter.Tendsto.congr' _ h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))] with p hp
  exact (sourceRatio_eq k m p hp).symm

theorem source_strict (k m : ℕ) (hk : 0<k) (hm : 0<m) {p q : ℝ}
    (hp : 0<p) (hpq : p<q) (hq : q≤1) :
    sourceRatio (k+1+m) k q < sourceRatio (k+1+m) k p := by
  rw [sourceRatio_eq k m q (hp.trans hpq), sourceRatio_eq k m p hp]
  exact weighted_ratio_strict hk hm hp.le hpq hq

/-- The endpoint probability masses improve the two sharp uniform bounds throughout
the interior. Computing these bounds requires no expected logarithm. -/
theorem refined_bounds (k m : ℕ) {p : ℝ} (hp : 0<p) (hq : p≤1) :
    let L := profile k (m+1)
    let U := Real.log ((k:ℝ)+1)
    let D := ∑ j : Fin (m+1), weight k m p j
    L + (U-L)*weight k m p 0/D ≤ sourceRatio (k+1+m) k p ∧
    sourceRatio (k+1+m) k p ≤ U - (U-L)*weight k m p (Fin.last m)/D := by
  dsimp only
  rw [sourceRatio_eq k m p hp, weightedRatio]
  let w := weight k m p
  let f (i : Fin (m+1)) := profile k (i.val+1)
  let L := profile k (m+1)
  let U := Real.log ((k:ℝ)+1)
  let D := ∑ j, w j
  have hD : 0 < D := weight_sum_pos _ _ _ hp.le hq
  have hlo (i : Fin (m+1)) : L ≤ f i :=
    profile_weak_decreasing k (by omega) (by have := i.isLt; simp; omega)
  have hhi (i : Fin (m+1)) : f i ≤ U := by
    change profile k (i.val+1) ≤ Real.log ((k:ℝ)+1)
    rw [← profile_one] ; exact profile_weak_decreasing k (by decide) (by omega)
  have lo := single_le_sum (f := fun i => w i*(f i-L))
    (fun i _ => mul_nonneg (weight_nonneg _ _ _ hp.le hq i) (sub_nonneg.mpr (hlo i)))
    (mem_univ (0:Fin (m+1)))
  have hi := single_le_sum (f := fun i => w i*(U-f i))
    (fun i _ => mul_nonneg (weight_nonneg _ _ _ hp.le hq i) (sub_nonneg.mpr (hhi i)))
    (mem_univ (Fin.last m))
  have h0 : f 0 = U := by simpa [f,U] using profile_one k
  have hm : f (Fin.last m) = L := rfl
  rw [h0] at lo
  rw [hm] at hi
  simp_rw [mul_sub, Finset.sum_sub_distrib, ←Finset.sum_mul] at lo hi
  change L + (U-L)*w 0/D ≤ (∑ i,w i*f i)/D ∧ (∑ i,w i*f i)/D ≤ U-(U-L)*w (Fin.last m)/D
  constructor
  · apply (le_div_iff₀ hD).mpr
    rw [add_mul,div_mul_cancel₀ _ hD.ne']
    dsimp [D]
    linarith
  · apply (div_le_iff₀ hD).mpr
    rw [sub_mul,div_mul_cancel₀ _ hD.ne']
    dsimp [D]
    linarith

end TruncatedBinomialLaw


namespace TruncatedBinomialLaw
open TruncatedBinomialProfile Finset
open scoped BigOperators Topology

theorem lower_eq (k m : ℕ) : lowerBound (k+1+m) k = profile k (m+1) := by
  simp only [lowerBound, profile, show k+1+m-k=m+1 by omega,
    show k+(m+1)=k+1+m by omega]

theorem first_weight (k m : ℕ) (p : ℝ) :
    p^(k+1)*weight k m p 0 = mass (k+1+m) p (k+1) := by
  simp [weight, shape, coefficient, mass, show k+1+m-(k+1)=m by omega]
  ring

theorem last_weight (k m : ℕ) (p : ℝ) :
    p^(k+1)*weight k m p (Fin.last m) = ((m+1:ℕ):ℝ)*p^(k+1+m) := by
  simp [weight, shape, coefficient, pow_add]
  ring

theorem normalized_mass (k m : ℕ) (p c : ℝ) (hp : 0<p) (i : Fin (m+1)) :
    c*(p^(k+1)*weight k m p i)/sourceDenominator (k+1+m) k p =
      c*weight k m p i/(∑ j, weight k m p j) := by
  rw [sourceDenominator_eq, show c*(p^(k+1)*weight k m p i) = p^(k+1)*(c*weight k m p i) by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ hp.ne')]

end TruncatedBinomialLaw

open TruncatedBinomialLaw TruncatedBinomialProfile Filter Set
open scoped BigOperators Topology

theorem OMA.solution : type_of% @OMA.S_mo_435416.main := by
  intro n k hkn
  obtain ⟨m,rfl⟩ : ∃ m, n = k+1+m := ⟨n-(k+1), by omega⟩
  have hdiff : k+1+m-k = m+1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp hq
    refine ⟨denominator_pos k m hp hq, ?_⟩
    rw [hdiff, lower_eq, upperBound, ← first_weight k m p, normalized_mass k m p _ hp,
      mul_assoc (Real.log ((k:ℝ)+1) - profile k (m+1)), ← last_weight k m p,
      normalized_mass k m p _ hp]
    exact refined_bounds k m hp hq
  · intro p q hk hm hp hpq hq
    exact source_strict k m hk (by omega) hp hpq hq
  · exact zero_limit k m
  · rw [lower_eq]
    exact one_limit k m
