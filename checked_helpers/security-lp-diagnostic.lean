import FormalConjecturesForMathlib.Computability.Complexity
import FormalConjecturesForMathlib.Computability.BitstringEncoding
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith


-- Machine stack-growth helpers reused from the merged proof
-- proofs/PolyTime.isPolyTime_squareRootSumTwoSided.R1.H2.lean.
-- Only generic stack-growth helpers are used; the upstream proof_wanted
-- composition declaration is never used.

namespace SecurityOutputSize

open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators

local instance instKFin (M : FinTM2) : Fintype M.K := M.kFin
local instance instΛFin (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instσFin (M : FinTM2) : Fintype M.σ := M.σFin
local instance instΓk₀Fin (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin

private lemma iterate_bind_none {σ : Type*} (step : σ → Option σ) (t : ℕ) :
    (flip bind step)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private lemma flip_bind_some {σ : Type*} (step : σ → Option σ) (x : σ) :
    flip bind step (some x) = step x := rfl

private def stmtPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes q
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h1
      have htail : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h1
      exact h1
  | load a q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases p v
    · simp only [Bool.cond_false]
      have h2 := ih₂ v S
      omega
    · simp only [Bool.cond_true]
      have h1 := ih₁ v S
      omega
  | goto _ =>
    simp [stmtPushes]
  | halt =>
    simp [stmtPushes]

private def maxPushes (tm : FinTM2) : ℕ :=
  Finset.univ.sup fun l : tm.Λ => stmtPushes (tm.m l)

private lemma evals_stk_length_le (tm : FinTM2) (s : ℕ) (c c' : tm.Cfg)
    (heval : (flip bind tm.step)^[s] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + s * maxPushes tm := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq, zero_mul, add_zero] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval
    rcases c with ⟨l_opt, v, S⟩
    rcases l_opt with _ | l
    · change (flip bind tm.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval
      cases heval
    · change (flip bind tm.step)^[s] (some (TM2.stepAux (tm.m l) v S)) = some c' at heval
      have hrec := ih (TM2.stepAux (tm.m l) v S) heval
      have hstep := stepAux_stk_length_le (tm.m l) v S k
      have hle : stmtPushes (tm.m l) ≤ maxPushes tm :=
        Finset.le_sup (f := fun l : tm.Λ => stmtPushes (tm.m l)) (Finset.mem_univ l)
      dsimp only
      rw [Nat.succ_mul]
      omega

private lemma initList_stk_length_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  by_cases hk : k = tm.k₀
  · subst hk
    simp [initList]
  · simp [initList, hk]

private lemma haltList_stk_k1 (tm : FinTM2) (L : List (tm.Γ tm.k₁)) :
    (haltList tm L).stk tm.k₁ = L := by
  simp [haltList]

theorem polytime_output_size {α β : Type}
    [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) :
    ∃ P : Polynomial ℕ, ∀ x : α,
      (bitEncode (f x)).length ≤ P.eval (bitEncode x).length := by
  rcases hf with ⟨M⟩
  let B : ℕ := maxPushes M.tm
  refine ⟨Polynomial.X + M.time * Polynomial.C B, ?_⟩
  intro x
  let L : List Bool := bitEncode x
  let Y : List Bool := bitEncode (f x)
  have hout : TM2OutputsInTime M.tm (L.map M.inputAlphabet.invFun)
      (some (Y.map M.outputAlphabet.invFun)) (M.time.eval L.length) := M.outputsFun x
  have hlen := evals_stk_length_le M.tm hout.steps _ _ hout.evals_in_steps M.tm.k₁
  rw [haltList_stk_k1, List.length_map] at hlen
  have hinit := initList_stk_length_le M.tm (L.map M.inputAlphabet.invFun) M.tm.k₁
  rw [List.length_map] at hinit
  have hsteps : hout.steps * B ≤ M.time.eval L.length * B :=
    Nat.mul_le_mul_right B hout.steps_le_m
  change Y.length ≤ (Polynomial.X + M.time * Polynomial.C B).eval L.length
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  dsimp [B] at hsteps ⊢
  omega

end SecurityOutputSize



namespace SecurityInputSize

open Computability BitstringEncoding

def powerTwoPos : ℕ → PosNum
  | 0 => .one
  | n + 1 => .bit0 (powerTwoPos n)

theorem powerTwoPos_val (n : ℕ) : (powerTwoPos n : ℕ) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [powerTwoPos, PosNum.cast_bit0, ih, pow_succ]
    omega

theorem encode_powerTwoPos_length (n : ℕ) :
    (encodePosNum (powerTwoPos n)).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [powerTwoPos, encodePosNum, List.length_cons, ih]

theorem encodeNat_power_two_length (n : ℕ) :
    (encodeNat (2 ^ n)).length = n + 1 := by
  rw [← powerTwoPos_val]
  change (encodeNum (((Num.pos (powerTwoPos n) : Num) : ℕ) : Num)).length = n + 1
  rw [Num.of_to_nat]
  exact encode_powerTwoPos_length n

theorem bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

theorem bitEncode_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

theorem bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl

theorem list_length_le_bitEncode_length {α : Type} [BitstringEncoding α] (xs : List α) :
    xs.length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons a xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons]
    omega

theorem elem_encoding_le_list_encoding {α : Type} [BitstringEncoding α]
    {x : α} {xs : List α} (hx : x ∈ xs) :
    (bitEncode x).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have h := ih hx
      omega

theorem format_dimension_le_encoded_length (n : ℕ) (cons : List (List ℚ × ℚ))
    (hrows : ∀ r ∈ cons, r.1.length = n) (hnonempty : n = 0 ∨ cons ≠ []) :
    n ≤ (bitEncode (n, cons)).length := by
  rcases hnonempty with rfl | hnonempty
  · exact Nat.zero_le _
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil cons hnonempty
  have hn := hrows r hr
  have hrow := list_length_le_bitEncode_length r.1
  have hcons := elem_encoding_le_list_encoding hr
  rw [bitEncode_pair, List.length_append, length_delimit] at hcons
  rw [bitEncode_pair, List.length_append, length_delimit]
  omega

theorem encoded_empty_lp_length (m : ℕ) :
    (bitEncode (2 ^ m, ([] : List (List ℚ × ℚ)))).length = 2 * m + 3 := by
  rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nil]
  change 2 * (encodeNat (2 ^ m)).length + 1 + 0 = 2 * m + 3
  rw [encodeNat_power_two_length]
  omega

end SecurityInputSize



namespace SecurityGrowth

lemma eval_le_eval_one_mul_pow (P : Polynomial ℕ) {y : ℕ} (hy : 1 ≤ y) :
    P.eval y ≤ P.eval 1 * y ^ P.natDegree := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum, one_pow, mul_one]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega : 0 < y) (Polynomial.le_natDegree_of_mem_supp i hi))

theorem exists_eval_affine_lt_two_pow (P : Polynomial ℕ) :
    ∃ m : ℕ, P.eval (2 * m + 3) < 2 ^ m := by
  let S : ℕ := P.eval 1
  let d : ℕ := P.natDegree
  let k : ℕ := d + S + 10
  let m : ℕ := 2 ^ (2 * k)
  have hk : k = d + S + 10 := rfl
  have hquadratic : 2 * k ^ 2 + 1 ≤ m :=
    Nat.two_mul_sq_add_one_le_two_pow_two_mul k
  have hgap : S + (2 * k + 2) * d < m := by
    dsimp [k] at hquadratic ⊢
    nlinarith [Nat.zero_le (d * S)]
  have hm : 3 ≤ m := by
    have hklarge : 10 ≤ k := by omega
    have hfour : 2 ^ 2 ≤ m := by
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hy : 2 * m + 3 ≤ 2 ^ (2 * k + 2) := by
    calc
      2 * m + 3 ≤ 4 * m := by omega
      _ = 2 ^ (2 * k + 2) := by simp [m, pow_add, Nat.mul_comm]
  have hcoeff : S ≤ 2 ^ S := (Nat.lt_two_pow_self (n := S)).le
  refine ⟨m, ?_⟩
  calc
    P.eval (2 * m + 3) ≤ S * (2 * m + 3) ^ d :=
      eval_le_eval_one_mul_pow P (by omega)
    _ ≤ S * (2 ^ (2 * k + 2)) ^ d :=
      Nat.mul_le_mul_left S (Nat.pow_le_pow_left hy d)
    _ = S * 2 ^ ((2 * k + 2) * d) := by rw [pow_mul]
    _ ≤ 2 ^ S * 2 ^ ((2 * k + 2) * d) :=
      Nat.mul_le_mul_right _ hcoeff
    _ = 2 ^ (S + (2 * k + 2) * d) := (pow_add _ _ _).symm
    _ < 2 ^ m := Nat.pow_lt_pow_right (by decide) hgap

end SecurityGrowth

namespace SecurityLegacy
open ComplexityTheory
open scoped BigOperators
def H1 : Prop := ∃ lpSolve : (ℕ × List (List ℚ × ℚ)) → List ℚ,
    IsPolyTime lpSolve ∧
    ∀ (n : ℕ) (cons : List (List ℚ × ℚ)),
      (∃ x : List ℚ, x.length = n ∧
        ∀ r ∈ cons, (∑ j : Fin n, r.1[j.val]?.getD 0 * x[j.val]?.getD 0) ≤ r.2) →
      (lpSolve (n, cons)).length = n ∧
      ∀ r ∈ cons, (∑ j : Fin n, r.1[j.val]?.getD 0 * (lpSolve (n, cons))[j.val]?.getD 0) ≤ r.2
end SecurityLegacy

open scoped BigOperators
theorem SecurityDiagnostic.oldH1_false :
    ¬ SecurityLegacy.H1 := by
  rintro ⟨lpSolve, hpoly, hspec⟩
  obtain ⟨P, hP⟩ := SecurityOutputSize.polytime_output_size hpoly
  obtain ⟨m, hm⟩ := SecurityGrowth.exists_eval_affine_lt_two_pow P
  have hlen : (lpSolve (2 ^ m, [])).length = 2 ^ m := by
    have hfeasible : ∃ x : List ℚ, x.length = 2 ^ m ∧
        ∀ r ∈ ([] : List (List ℚ × ℚ)),
          (∑ j : Fin (2 ^ m), r.1[j.val]?.getD 0 * x[j.val]?.getD 0) ≤ r.2 := by
      exact ⟨List.replicate (2 ^ m) 0, by simp⟩
    exact (hspec (2 ^ m) [] hfeasible).1
  have hle : 2 ^ m ≤ P.eval (2 * m + 3) := by
    calc
      2 ^ m = (lpSolve (2 ^ m, [])).length := hlen.symm
      _ ≤ (BitstringEncoding.bitEncode (lpSolve (2 ^ m, []))).length :=
        SecurityInputSize.list_length_le_bitEncode_length _
      _ ≤ P.eval (BitstringEncoding.bitEncode (2 ^ m, ([] : List (List ℚ × ℚ)))).length :=
        hP _
      _ = P.eval (2 * m + 3) := by rw [SecurityInputSize.encoded_empty_lp_length]
  exact (Nat.not_lt_of_ge hle) hm

