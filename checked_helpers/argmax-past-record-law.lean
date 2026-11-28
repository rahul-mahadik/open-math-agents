import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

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

namespace ArgmaxPastRecord

lemma prefix_sum_reversed_increments (f : ℕ → ℝ) (n : ℕ) (k : Fin n) (d : ℝ) :
    (∑ i ∈ Finset.univ.filter (fun j : Fin n => j ≤ k),
      (f (i.rev.val + 1) - f i.rev.val - d)) =
      (f n - d * (n : ℝ)) -
        (f (n - (k.val + 1)) - d * ((n - (k.val + 1) : ℕ) : ℝ)) := by
  let g : Fin (n + 1) → ℝ := fun j => -f (n - j.val) + d * ((n - j.val : ℕ) : ℝ)
  have hfilter : Finset.univ.filter (fun j : Fin n => j ≤ k) = Finset.Iic k := by
    ext i
    simp
  rw [hfilter]
  calc
    _ = ∑ i ∈ Finset.Iic k, (g i.succ - g i.castSucc) := by
      apply Finset.sum_congr rfl
      intro i _
      have hidx : n - (i.val + 1) + 1 = n - i.val := by omega
      simp only [g, Fin.val_succ, Fin.val_castSucc, Fin.val_rev]
      rw [← hidx]
      push_cast
      ring
    _ = g k.succ - g 0 := Fin.sum_Iic_sub k g
    _ = _ := by simp only [g, Fin.val_succ, Fin.val_zero, Nat.sub_zero]; ring

lemma positive_reversed_prefixes_iff_past_record (f : ℕ → ℝ) (n : ℕ) (d : ℝ) :
    (∀ k : Fin n, 0 < ∑ i ∈ Finset.univ.filter (fun j : Fin n => j ≤ k),
      (f (i.rev.val + 1) - f i.rev.val - d)) ↔
      (∀ k : Fin n, f k.val - d * (k.val : ℝ) < f n - d * (n : ℝ)) := by
  constructor
  · intro h k
    have hk := h k.rev
    rw [prefix_sum_reversed_increments] at hk
    have hidx : n - (k.rev.val + 1) = k.val := by
      simpa only [Fin.val_rev] using congrArg Fin.val (Fin.rev_rev k)
    rw [hidx] at hk
    linarith
  · intro h k
    rw [prefix_sum_reversed_increments]
    have hk := h k.rev
    simpa only [Fin.val_rev, sub_pos] using hk

theorem reversed_drifted_unit_increments_hasLaw_pi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : NNReal → Ω → ℝ} (hB : IsPreBrownianReal B P) (d : ℝ) (n : ℕ) :
    HasLaw (fun ω (i : Fin n) =>
      B ((i.rev.val + 1 : ℕ) : NNReal) ω - B (i.rev.val : NNReal) ω - d)
      (Measure.pi (fun _ : Fin n => gaussianReal (-d) 1)) P := by
  exact ((ArgmaxBrownianIncrements.drifted_unit_increments_iIndepFun hB d n).precomp
    (g := Fin.rev) Fin.rev_injective).hasLaw_pi
    (fun i => ArgmaxBrownianIncrements.drifted_unit_increment_hasLaw hB d i.rev.val)

lemma measurableSet_positive_prefixes (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | ∀ k : Fin n,
      0 < ∑ i ∈ Finset.univ.filter (fun j => j ≤ k), x i} := by
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  exact (isOpen_lt continuous_const (by fun_prop)).measurableSet

/-- Exact probability of a strict finite past record, for every pre-Brownian
realization, equals the canonical finite Gaussian positive-survival probability. -/
theorem past_record_probability
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : NNReal → Ω → ℝ} (hB : IsPreBrownianReal B P) (d : ℝ) (n : ℕ) :
    P.real {ω | ∀ k : Fin n,
      B (k.val : NNReal) ω - d * (k.val : ℝ) < B (n : NNReal) ω - d * (n : ℝ)} =
      (Measure.pi (fun _ : Fin n => gaussianReal (-d) 1)).real
        {x : Fin n → ℝ | ∀ k : Fin n,
          0 < ∑ i ∈ Finset.univ.filter (fun j => j ≤ k), x i} := by
  have hevent :
      {ω | ∀ k : Fin n,
        B (k.val : NNReal) ω - d * (k.val : ℝ) < B (n : NNReal) ω - d * (n : ℝ)} =
      {ω | ∀ k : Fin n,
        0 < ∑ i ∈ Finset.univ.filter (fun j : Fin n => j ≤ k),
          (B ((i.rev.val + 1 : ℕ) : NNReal) ω - B (i.rev.val : NNReal) ω - d)} := by
    ext ω
    exact (positive_reversed_prefixes_iff_past_record (fun j => B (j : NNReal) ω) n d).symm
  rw [hevent]
  exact (reversed_drifted_unit_increments_hasLaw_pi hB d n).measureReal_eq
    (measurableSet_positive_prefixes n)

end ArgmaxPastRecord
