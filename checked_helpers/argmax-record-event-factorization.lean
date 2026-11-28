import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FunProp

/-! Actual Brownian event factorization for sampled argmax lower bounds.
The finite past, shifted infinite future and opposite arm are factored using
the existing Brownian weak Markov and original half-path independence APIs. -/

open MeasureTheory ProbabilityTheory

namespace ArgmaxRecordFactorization

lemma measurableSet_past_record_path (n : ℕ) (d : ℝ) :
    MeasurableSet {f : NNReal → ℝ | ∀ k : Fin n,
      f (k.val : NNReal) - d * (k.val : ℝ) < f (n : NNReal) - d * (n : ℝ)} := by
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  exact measurableSet_lt (by fun_prop) (by fun_prop)

lemma measurableSet_strict_future_path (n : ℕ) (d : ℝ) :
    MeasurableSet {f : NNReal → ℝ | ∀ m : ℕ,
      f ((n : NNReal) + ((m + 1 : ℕ) : NNReal)) - f (n : NNReal) -
        d * (m + 1 : ℕ) < 0} := by
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro m
  exact measurableSet_lt (by fun_prop) measurable_const

lemma measurableSet_weak_survival_path (d : ℝ) :
    MeasurableSet {f : NNReal → ℝ | ∀ m : ℕ,
      f ((m + 1 : ℕ) : NNReal) - d * (m + 1 : ℕ) ≤ 0} := by
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro m
  exact measurableSet_le (by fun_prop) measurable_const

/-- A finite past record is independent of all strict future nonincrease
inequalities, for the actual pre-Brownian process on its given space. -/
theorem past_record_strict_future_factorization
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : NNReal → Ω → ℝ} (hB : IsPreBrownianReal B P) (n : ℕ) (d : ℝ) :
    P.real
      ({ω | ∀ k : Fin n,
        B (k.val : NNReal) ω - d * (k.val : ℝ) < B (n : NNReal) ω - d * (n : ℝ)} ∩
      {ω | ∀ m : ℕ,
        B ((n : NNReal) + ((m + 1 : ℕ) : NNReal)) ω - B (n : NNReal) ω -
          d * (m + 1 : ℕ) < 0}) =
      P.real {ω | ∀ k : Fin n,
        B (k.val : NNReal) ω - d * (k.val : ℝ) < B (n : NNReal) ω - d * (n : ℝ)} *
      P.real {ω | ∀ m : ℕ,
        B ((n : NNReal) + ((m + 1 : ℕ) : NNReal)) ω - B (n : NNReal) ω -
          d * (m + 1 : ℕ) < 0} := by
  let F : Set (NNReal → ℝ) := {f | ∀ m : ℕ,
    f ((m + 1 : ℕ) : NNReal) - d * (m + 1 : ℕ) < 0}
  let E : Set (Set.Iic (n : NNReal) → ℝ) := {g | ∀ k : Fin n,
    g ⟨(k.val : NNReal), by
      change (k.val : NNReal) ≤ (n : NNReal)
      exact Nat.cast_le.mpr k.isLt.le⟩ - d * (k.val : ℝ) <
      g ⟨(n : NNReal), by simp⟩ - d * (n : ℝ)}
  have hF : MeasurableSet F := by
    simp only [F, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro m
    exact measurableSet_lt (by fun_prop) measurable_const
  have hE : MeasurableSet E := by
    simp only [E, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro k
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  have h := (hB.indepFun_shift (n : NNReal)).measure_inter_preimage_eq_mul F E hF hE
  have hr := congrArg ENNReal.toReal h
  simpa only [F, E, Set.preimage_ofPred_eq, measureReal_def, ENNReal.toReal_mul, Set.inter_comm, mul_comm] using hr

/-- Two binary independence statements give the full record/future/opposite-arm
factorization. No inference of joint independence from pairwise independence is used. -/
theorem two_arm_record_event_factorization
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : NNReal → Ω → ℝ} (hU : IsPreBrownianReal U P)
    (hUV : IndepFun (fun ω t => U t ω) (fun ω t => V t ω) P)
    (n : ℕ) (d : ℝ) :
    P.real
      (({ω | ∀ k : Fin n,
        U (k.val : NNReal) ω - d * (k.val : ℝ) < U (n : NNReal) ω - d * (n : ℝ)} ∩
      {ω | ∀ m : ℕ,
        U ((n : NNReal) + ((m + 1 : ℕ) : NNReal)) ω - U (n : NNReal) ω -
          d * (m + 1 : ℕ) < 0}) ∩
      {ω | ∀ m : ℕ, V ((m + 1 : ℕ) : NNReal) ω - d * (m + 1 : ℕ) ≤ 0}) =
      P.real {ω | ∀ k : Fin n,
        U (k.val : NNReal) ω - d * (k.val : ℝ) < U (n : NNReal) ω - d * (n : ℝ)} *
      P.real {ω | ∀ m : ℕ,
        U ((n : NNReal) + ((m + 1 : ℕ) : NNReal)) ω - U (n : NNReal) ω -
          d * (m + 1 : ℕ) < 0} *
      P.real {ω | ∀ m : ℕ, V ((m + 1 : ℕ) : NNReal) ω - d * (m + 1 : ℕ) ≤ 0} := by
  let E : Set (NNReal → ℝ) := {f | ∀ k : Fin n,
    f (k.val : NNReal) - d * (k.val : ℝ) < f (n : NNReal) - d * (n : ℝ)}
  let F : Set (NNReal → ℝ) := {f | ∀ m : ℕ,
    f ((n : NNReal) + ((m + 1 : ℕ) : NNReal)) - f (n : NNReal) - d * (m + 1 : ℕ) < 0}
  let L : Set (NNReal → ℝ) := {f | ∀ m : ℕ,
    f ((m + 1 : ℕ) : NNReal) - d * (m + 1 : ℕ) ≤ 0}
  have h := hUV.measure_inter_preimage_eq_mul (E ∩ F) L
    ((measurableSet_past_record_path n d).inter (measurableSet_strict_future_path n d))
    (measurableSet_weak_survival_path d)
  have hr := congrArg ENNReal.toReal h
  have hreal :
      P.real
        (({ω | ∀ k : Fin n,
          U (k.val : NNReal) ω - d * (k.val : ℝ) < U (n : NNReal) ω - d * (n : ℝ)} ∩
        {ω | ∀ m : ℕ,
          U ((n : NNReal) + ((m + 1 : ℕ) : NNReal)) ω - U (n : NNReal) ω -
            d * (m + 1 : ℕ) < 0}) ∩
        {ω | ∀ m : ℕ, V ((m + 1 : ℕ) : NNReal) ω - d * (m + 1 : ℕ) ≤ 0}) =
        P.real
          ({ω | ∀ k : Fin n,
            U (k.val : NNReal) ω - d * (k.val : ℝ) < U (n : NNReal) ω - d * (n : ℝ)} ∩
          {ω | ∀ m : ℕ,
            U ((n : NNReal) + ((m + 1 : ℕ) : NNReal)) ω - U (n : NNReal) ω -
              d * (m + 1 : ℕ) < 0}) *
        P.real {ω | ∀ m : ℕ, V ((m + 1 : ℕ) : NNReal) ω - d * (m + 1 : ℕ) ≤ 0} := by
    simpa only [E, F, L, Set.preimage_ofPred_eq, measureReal_def, ENNReal.toReal_mul, Set.preimage_inter] using hr
  rw [hreal, past_record_strict_future_factorization hU n d]

end ArgmaxRecordFactorization
