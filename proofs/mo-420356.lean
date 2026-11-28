import OMAStatements.S_mo_420356
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Permutation
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

/-!
A five-candidate counterexample to convergence for Gro-Tsen's recursive runoff
rules, together with a uniform bound on eventual periodicity. The finite
certificate records every restricted menu. Its sequence of winners from
level three is A,A,E,E, and its strict extrema persist on an open set of
profiles. The author's earlier four-candidate example already has a genuine
two-cycle. The examples and Perl implementation are
at https://gist.github.com/Gro-Tsen/4c5c6eda84a7d7e503bc119a188c9d63 .
-/

namespace OMA.S_mo_420356

namespace RecursiveRunoff

/-- Plurality score on a restricted menu, for a finite weighted list of ballots. -/
def ballotScores {n : ℕ} {α : Type*} [AddMonoid α]
    (ballots : List (List (Fin n) × α)) : Scores n α :=
  fun S i => (ballots.map (fun entry => if firstOn entry.1 S = some i then entry.2 else 0)).sum

end RecursiveRunoff

namespace RecursiveRunoff.Five
open RecursiveRunoff

def ballots : List (List (Fin 5) × ℕ) :=
  [
    ([0, 2, 1, 4, 3], 1),
    ([0, 2, 4, 1, 3], 2),
    ([1, 0, 3, 4, 2], 2),
    ([1, 0, 4, 3, 2], 1),
    ([1, 2, 0, 4, 3], 1),
    ([1, 3, 0, 4, 2], 1),
    ([2, 0, 1, 4, 3], 1),
    ([2, 3, 1, 0, 4], 1),
    ([3, 0, 2, 4, 1], 1),
    ([3, 2, 0, 4, 1], 3),
    ([4, 0, 2, 1, 3], 1),
    ([4, 0, 3, 2, 1], 1),
    ([4, 1, 2, 0, 3], 1),
    ([4, 1, 3, 2, 0], 1),
    ([4, 2, 3, 1, 0], 2),
    ([4, 3, 1, 2, 0], 1)]

/-- Every row is a complete strict ranking and the weights sum to 21. -/
theorem profile_valid : (∀ entry ∈ ballots, entry.1.Perm (List.finRange 5)) ∧
    (ballots.map Prod.snd).sum = 21 := by decide

def mask (S : Menu 5) : ℕ := ((List.finRange 5).map (fun i => if i ∈ S then 2^i.val else 0)).sum

def readTable (data : List ℕ) : Table 5 := fun S =>
  let y := data[mask S]?.getD 5
  if h : y < 5 then some ⟨y,h⟩ else none

def readState (data : List ℕ × List ℕ) : State 5 := (readTable data.1, readTable data.2)

def state0 : State 5 := readState
  ([5, 0, 1, 1, 2, 2, 2, 1, 3, 0, 1, 3, 3, 0, 2, 1, 4, 0, 4, 0, 4, 0, 2, 4, 4, 0, 4, 4, 4, 4, 4, 4],
    [5, 0, 1, 0, 2, 0, 1, 0, 3, 3, 3, 0, 2, 2, 3, 2, 4, 4, 1, 1, 2, 2, 1, 0, 3, 3, 3, 0, 2, 2, 3, 2])

def state1 : State 5 := readState
  ([5, 0, 1, 1, 2, 2, 2, 2, 3, 0, 1, 1, 3, 0, 2, 1, 4, 0, 4, 0, 4, 0, 4, 4, 4, 0, 4, 4, 4, 0, 4, 4],
    [5, 0, 1, 0, 2, 0, 1, 0, 3, 3, 3, 0, 2, 2, 3, 2, 4, 4, 1, 1, 2, 2, 1, 0, 3, 3, 3, 0, 2, 2, 3, 2])

def state2 : State 5 := readState
  ([5, 0, 1, 1, 2, 2, 2, 2, 3, 0, 1, 1, 3, 0, 2, 1, 4, 0, 4, 0, 4, 0, 4, 4, 4, 0, 4, 4, 4, 0, 4, 4],
    [5, 0, 1, 0, 2, 0, 1, 0, 3, 3, 3, 3, 2, 2, 3, 2, 4, 4, 1, 1, 2, 2, 1, 0, 3, 3, 3, 3, 2, 2, 3, 2])

def state3 : State 5 := readState
  ([5, 0, 1, 1, 2, 2, 2, 2, 3, 0, 1, 1, 3, 0, 2, 1, 4, 0, 4, 0, 4, 0, 4, 4, 4, 0, 4, 0, 4, 0, 4, 0],
    [5, 0, 1, 0, 2, 0, 1, 0, 3, 3, 3, 3, 2, 2, 3, 2, 4, 4, 1, 1, 2, 2, 1, 0, 3, 3, 3, 3, 2, 2, 3, 2])

def state4 : State 5 := readState
  ([5, 0, 1, 1, 2, 2, 2, 2, 3, 0, 1, 1, 3, 0, 2, 1, 4, 0, 4, 0, 4, 0, 4, 4, 4, 0, 4, 0, 4, 0, 4, 0],
    [5, 0, 1, 0, 2, 0, 1, 0, 3, 3, 3, 3, 2, 2, 3, 2, 4, 4, 1, 1, 2, 2, 1, 0, 3, 3, 3, 3, 2, 2, 3, 3])

def state5 : State 5 := readState
  ([5, 0, 1, 1, 2, 2, 2, 2, 3, 0, 1, 1, 3, 0, 2, 1, 4, 0, 4, 0, 4, 0, 4, 4, 4, 0, 4, 0, 4, 0, 4, 4],
    [5, 0, 1, 0, 2, 0, 1, 0, 3, 3, 3, 3, 2, 2, 3, 2, 4, 4, 1, 1, 2, 2, 1, 0, 3, 3, 3, 3, 2, 2, 3, 3])

def state6 : State 5 := readState
  ([5, 0, 1, 1, 2, 2, 2, 2, 3, 0, 1, 1, 3, 0, 2, 1, 4, 0, 4, 0, 4, 0, 4, 4, 4, 0, 4, 0, 4, 0, 4, 4],
    [5, 0, 1, 0, 2, 0, 1, 0, 3, 3, 3, 3, 2, 2, 3, 2, 4, 4, 1, 1, 2, 2, 1, 0, 3, 3, 3, 3, 2, 2, 3, 2])

theorem all_well_defined :
    ∀ S : Menu 5, S.Nonempty →
      ((initial (ballotScores ballots)).1 S).isSome = true ∧
      ((initial (ballotScores ballots)).2 S).isSome = true := by decide

private theorem eq_of_table_check {x y : State 5}
    (h : ∀ S : Menu 5, x.1 S = y.1 S ∧ x.2 S = y.2 S) : x = y :=
  Prod.ext (funext (fun S => (h S).1)) (funext (fun S => (h S).2))

theorem initial_verified : initial (ballotScores ballots) = state0 :=
  eq_of_table_check (by decide)

theorem transition0 : step state0 = state1 :=
  eq_of_table_check (by decide)

theorem transition1 : step state1 = state2 :=
  eq_of_table_check (by decide)

theorem transition2 : step state2 = state3 :=
  eq_of_table_check (by decide)

theorem transition3 : step state3 = state4 :=
  eq_of_table_check (by decide)

theorem transition4 : step state4 = state5 :=
  eq_of_table_check (by decide)

theorem transition5 : step state5 = state6 :=
  eq_of_table_check (by decide)

theorem transition6 : step state6 = state3 :=
  eq_of_table_check (by decide)


theorem iter_add (x : State 5) (a b : ℕ) : evolve x (a+b) = evolve (evolve x a) b := by
  induction b with
  | zero => rfl
  | succ k ih => exact congrArg step ih

theorem at_three : evolve (initial (ballotScores ballots)) 3 = state3 := by
  rw [initial_verified]
  change step (step (step state0)) = _
  rw [transition0,transition1,transition2]

theorem loop : evolve state3 4 = state3 := by
  change step (step (step (step state3))) = _
  rw [transition3,transition4,transition5,transition6]

theorem loop_repeats (k : ℕ) : evolve state3 (4*k) = state3 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, iter_add, ih,loop]

theorem winners_by_phase (k : ℕ) :
    winner (initial (ballotScores ballots)) (3+4*k) = some 0 ∧
    winner (initial (ballotScores ballots)) (3+4*k+1) = some 0 ∧
    winner (initial (ballotScores ballots)) (3+4*k+2) = some 4 ∧
    winner (initial (ballotScores ballots)) (3+4*k+3) = some 4 := by
  have h0 : evolve (initial (ballotScores ballots)) (3+4*k) = state3 := by
    rw [iter_add,at_three,loop_repeats]
  unfold winner
  rw [iter_add _ (3+4*k) 3,iter_add _ (3+4*k) 2,iter_add _ (3+4*k) 1,h0]
  change state3.1 _ = _ ∧ (step state3).1 _ = _ ∧ (step (step state3)).1 _ = _ ∧
    (step (step (step state3))).1 _ = _
  rw [transition3, transition4, transition5]
  decide

theorem no_eventual_two_cycle :
    ¬ ∃ K : ℕ, ∀ k ≥ K, winner (initial (ballotScores ballots)) (k+2) =
       winner (initial (ballotScores ballots)) k := by
  rintro ⟨K,h⟩
  have hr := h (3+4*K) (by omega)
  rw [(winners_by_phase K).2.2.1,(winners_by_phase K).1] at hr
  contradiction

end RecursiveRunoff.Five

namespace RecursiveRunoff

/-- Each nonempty menu has a chosen candidate from that menu. -/
def Good {n : ℕ} (f : Table n) : Prop :=
  ∀ S : Menu n, S.Nonempty → ∃ i ∈ S, f S = some i

private theorem find_member {n : ℕ} (S : Menu n) (hs : S.Nonempty) :
    ∃ i ∈ S, (List.finRange n).find? (fun j => decide (j ∈ S)) = some i := by
  obtain ⟨j,hj⟩ := hs
  cases h : (List.finRange n).find? (fun i => decide (i ∈ S)) with
  | none =>
    have hx := List.find?_eq_none.mp h j (List.mem_finRange j)
    simp [hj] at hx
  | some i =>
    exact ⟨i, of_decide_eq_true (List.find?_some (p := fun j => decide (j ∈ S)) h), rfl⟩

theorem survivorAux_good {n : ℕ} (f : Table n) (hf : Good f) (k : ℕ)
    (S : Menu n) (hs : S.Nonempty) (hcard : S.card ≤ k+1) :
    ∃ i ∈ S, survivorAux f k S = some i := by
  induction k generalizing S with
  | zero =>
    have h1 : S.card = 1 := by have := hs.card_pos; omega
    simpa only [survivorAux,h1,if_pos] using find_member S hs
  | succ k ih =>
    by_cases h1 : S.card = 1
    · simpa only [survivorAux,h1,if_pos] using find_member S hs
    obtain ⟨j,hj,hfS⟩ := hf S hs
    have hc := Finset.card_erase_of_mem hj
    have hs' : (S.erase j).Nonempty := Finset.card_pos.mp (by have := hs.card_pos; omega)
    obtain ⟨i,hi,hrem⟩ := ih (S.erase j) hs' (by omega)
    exact ⟨i,Finset.mem_of_mem_erase hi, by simpa [survivorAux,h1,hfS,hj] using hrem⟩

theorem survivor_good {n : ℕ} (f : Table n) (hf : Good f) : Good (survivor f) := by
  intro S hs
  apply survivorAux_good f hf n S hs
  have hu := Finset.card_le_univ S
  simpa only [Fintype.card_fin] using (Nat.le_succ_of_le hu)

theorem evolve_good {n : ℕ} (x : State n) (hx : Good x.1 ∧ Good x.2) (k : ℕ) :
    Good (evolve x k).1 ∧ Good (evolve x k).2 := by
  induction k with
  | zero => exact hx
  | succ k ih => exact ⟨survivor_good _ ih.2, survivor_good _ ih.1⟩

theorem extreme_mem {n : ℕ} {α : Type*} [LinearOrder α] (b : Bool) (s : Scores n α)
    (S : Menu n) (i : Fin n) (h : extreme b s S = some i) : i ∈ S := by
  unfold extreme at h
  have hall := List.find?_some h
  by_contra hni
  simp [hni] at hall

theorem initial_good_of_defined {n : ℕ} {α : Type*} [LinearOrder α] (s : Scores n α)
    (h : ∀ S : Menu n, S.Nonempty → ((initial s).1 S).isSome = true ∧
      ((initial s).2 S).isSome = true) : Good (initial s).1 ∧ Good (initial s).2 := by
  constructor
  · intro S hs
    obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp (h S hs).1
    exact ⟨i,extreme_mem true s S i hi, hi⟩
  · intro S hs
    obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp (h S hs).2
    exact ⟨i,extreme_mem false s S i hi,hi⟩

theorem winner_defined {n : ℕ} (hn : 0 < n) (x : State n) (hx : Good x.1 ∧ Good x.2)
    (k : ℕ) : (winner x k).isSome = true := by
  have hs : (Finset.univ : Menu n).Nonempty := ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := (evolve_good x hx k).1 Finset.univ hs
  exact Option.isSome_iff_exists.mpr ⟨i,hi⟩

end RecursiveRunoff

namespace RecursiveRunoff

/-- Cardinality of a pair of choice tables, allowing an undefined answer. -/
def tableBound (n : ℕ) : ℕ := ((n+1)^(2^n))^2

theorem bounded_orbit {T : Type*} [Fintype T] (u : ℕ → T) (f : T → T)
    (hstep : ∀ k, u (k+1) = f (u k)) :
    ∃ a d : ℕ, 0 < d ∧ a + d ≤ Fintype.card T ∧ ∀ k, u (a+k+d) = u (a+k) := by
  classical
  let v : Fin (Fintype.card T + 1) → T := fun i => u i.val
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt v (by simp)
  have pair : ∃ a b : ℕ, a < b ∧ b ≤ Fintype.card T ∧ u a = u b := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i.val, j.val, h, Nat.le_of_lt_succ j.isLt, heq⟩
    · exact ⟨j.val, i.val, h, Nat.le_of_lt_succ i.isLt, heq.symm⟩
  obtain ⟨a, b, hab, hb, hu⟩ := pair
  refine ⟨a, b-a, by omega, by omega, ?_⟩
  intro k
  induction k with
  | zero =>
    simpa only [Nat.add_zero, Nat.add_sub_of_le hab.le] using hu.symm
  | succ k ih =>
    rw [show a + (k+1) + (b-a) = (a+k+(b-a))+1 by omega,
        show a + (k+1) = (a+k)+1 by omega, hstep, hstep, ih]

theorem uniform_period {n : ℕ} (state : State n) :
    ∃ a d : ℕ, 0 < d ∧ a+d ≤ tableBound n ∧
      ∀ k, winner state (a+k+d) = winner state (a+k) := by
  classical
  have hcard : Fintype.card (State n) = tableBound n := by
    simp [State, Table, Menu, tableBound, Fintype.card_fun, pow_two]
  obtain ⟨a,d,hd,had,h⟩ := bounded_orbit (evolve state) step (fun _ => rfl)
  exact ⟨a,d,hd,hcard ▸ had, fun k => congrArg (fun x : State n => x.1 Finset.univ) (h k)⟩

end RecursiveRunoff

namespace RecursiveRunoff
open Set
private def passes {n : ℕ} {α : Type*} [LinearOrder α]
    (top : Bool) (s : Scores n α) (S : Menu n) (i : Fin n) : Bool :=
  decide (i ∈ S) && (List.finRange n).all (fun j =>
    decide (j ∉ S ∨ i = j) || if top then decide (s S j < s S i)
          else decide (s S i < s S j))

private def Best {n : ℕ} {α : Type*} [LinearOrder α]
    (top : Bool) (s : Scores n α) (S : Menu n) (i : Fin n) : Prop :=
  i ∈ S ∧ ∀ j, j ∉ S ∨ i = j ∨ (if top then s S j < s S i else s S i < s S j)

private theorem passes_iff {n : ℕ} {α : Type*} [LinearOrder α]
    (top : Bool) (s : Scores n α) (S : Menu n) (i : Fin n) :
    passes top s S i = true ↔ Best top s S i := by
  cases top <;> simp [passes, Best, List.all_eq_true, or_assoc]

private theorem best_unique {n : ℕ} {α : Type*} [LinearOrder α]
    {top : Bool} {s : Scores n α} {S : Menu n} {i j : Fin n}
    (h : Best top s S i) (g : Best top s S j) : i = j := by
  by_contra hij
  have hi := (h.2 j).resolve_left (not_not.mpr g.1)
  have hj := (g.2 i).resolve_left (not_not.mpr h.1)
  have h1 := hi.resolve_left hij
  have h2 := hj.resolve_left (Ne.symm hij)
  cases top <;> exact (lt_asymm h1 h2)

private theorem best_iff_extreme {n : ℕ} {α : Type*} [LinearOrder α]
    (top : Bool) (s : Scores n α) (S : Menu n) (i : Fin n) :
    Best top s S i ↔ extreme top s S = some i := by
  change Best top s S i ↔ (List.finRange n).find? (passes top s S) = some i
  constructor
  · intro hi
    cases he : (List.finRange n).find? (passes top s S) with
    | none =>
      have h := List.find?_eq_none.mp he i (by simp)
      exact False.elim (h ((passes_iff _ _ _ _).mpr hi))
    | some j =>
      have hj := (passes_iff _ _ _ _).mp (List.find?_some he)
      exact congrArg some (best_unique hj hi)
  · exact fun h => (passes_iff _ _ _ _).mp (List.find?_some h)

def Refines {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (s : Scores n α) (v : Scores n β) : Prop :=
  ∀ S i j, s S i < s S j → v S i < v S j

private theorem extreme_preserved {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {s : Scores n α} {v : Scores n β} (refines : Refines s v) (top : Bool)
    (S : Menu n) (i : Fin n) (hi : extreme top s S = some i) :
    extreme top v S = some i := by
  obtain ⟨hm, hb⟩ := (best_iff_extreme _ _ _ _).mpr hi
  apply (best_iff_extreme _ _ _ _).mp
  refine ⟨hm, fun j => ?_⟩
  rcases hb j with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (by cases top <;> exact refines _ _ _ h))

theorem initial_refined {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {s : Scores n α} {v : Scores n β} (href : Refines s v)
    (hdef : ∀ S : Menu n, S.Nonempty →
      ((initial s).1 S).isSome = true ∧ ((initial s).2 S).isSome = true) :
    initial v = initial s := by
  have hex (top : Bool) (S : Menu n) : extreme top v S = extreme top s S := by
    by_cases hs : S.Nonempty
    · have hsome : (extreme top s S).isSome = true := by
        cases top
        · exact (hdef S hs).2
        · exact (hdef S hs).1
      cases he : extreme top s S with
      | none => simp [he] at hsome
      | some i => exact extreme_preserved href top S i he
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp [extreme]
  exact Prod.ext (funext (hex true)) (funext (hex false))

theorem refinement_open {n : ℕ} {α : Type*} [LinearOrder α] (s : Scores n α) :
    IsOpen {w : Ranking n → ℝ | Refines s (profileScores w)} := by
  classical
  have hcont (S : Menu n) (i : Fin n) : Continuous (fun w : Ranking n → ℝ => profileScores w S i) := by
    unfold profileScores
    fun_prop
  have hopen (S : Menu n) (i j : Fin n) :
      IsOpen {w : Ranking n → ℝ | s S i < s S j → profileScores w S i < profileScores w S j} := by
    by_cases h : s S i < s S j
    · simpa only [h, true_implies] using isOpen_lt (hcont S i) (hcont S j)
    · simpa [h] using (isOpen_univ : IsOpen (Set.univ : Set (Ranking n → ℝ)))
  change IsOpen {w : Ranking n → ℝ | ∀ S i j, s S i < s S j → profileScores w S i < profileScores w S j}
  simp only [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun S => isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => isOpen_lt (hcont S i) (hcont S j)

end RecursiveRunoff

/-! Generic unnormalized weights in an open voting chamber. -/
namespace GenericWeights
open Set Filter Topology
open scoped BigOperators

variable {ι κ : Type*} [Fintype ι]

noncomputable def score (c w : ι → ℝ) : ℝ := ∑ i, c i * w i

noncomputable def linearScore (c : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun := score c
  map_add' x y := by simp [score, mul_add, Finset.sum_add_distrib]
  map_smul' t x := by
    simp only [score, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem continuous_score (c : ι → ℝ) : Continuous (score c) := by
  unfold score
  fun_prop

theorem dense_nonzero_score (c : ι → ℝ) (hc : ∃ i, c i ≠ 0) :
    Dense {w | score c w ≠ 0} := by
  classical
  let L := linearScore c
  have hker : (L.ker : Submodule ℝ (ι → ℝ)) ≠ ⊤ := by
    intro h
    obtain ⟨j,hj⟩ := hc
    let e : ι → ℝ := fun i => if i=j then 1 else 0
    have he : e ∈ L.ker := by rw [h]; trivial
    change score c e=0 at he
    apply hj
    simpa [score, e, mul_ite] using he
  have hi : interior (L.ker : Set (ι → ℝ)) = ∅ := by
    by_contra h
    exact hker (L.ker.eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr h))
  exact interior_eq_empty_iff_dense_compl.mp hi

theorem avoid_countably_many [Countable κ] (c : κ → ι → ℝ)
    (hc : ∀ k, ∃ i, c k i ≠ 0) (U : Set (ι → ℝ)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ w ∈ U, ∀ k, (∑ i, c k i * w i) ≠ 0 := by
  let V : κ → Set (ι → ℝ) := fun k => {w | score (c k) w ≠ 0}
  have hopen (k : κ) : IsOpen (V k) := isOpen_ne_fun (continuous_score _) continuous_const
  have hd := dense_iInter_of_isOpen hopen (fun k => dense_nonzero_score _ (hc k))
  obtain ⟨w,hv,hw⟩ := hd.exists_mem_open hU hne
  exact ⟨w, hw, Set.mem_iInter.mp hv⟩

end GenericWeights

namespace RunoffTopology
open Set
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

theorem generic_weights_in_open (c : ℕ → ι → ℝ) (hc : ∀ n, ∃ i, c n i ≠ 0)
    (U : Set (ι → ℝ)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ w ∈ U, ∀ n, (∑ i, c n i * w i) ≠ 0 :=
  GenericWeights.avoid_countably_many c hc U hU hne

theorem positive_generic_weights_in_open (c : ℕ → ι → ℝ) (hc : ∀ n, ∃ i, c n i ≠ 0)
    (U : Set (ι → ℝ)) (hU : IsOpen U) (x : ι → ℝ) (hx : x ∈ U) (hx0 : ∀ i, 0 ≤ x i) :
    ∃ w ∈ U, (∀ i, 0 < w i) ∧ ∀ n, (∑ i, c n i * w i) ≠ 0 := by
  let P : Set (ι → ℝ) := ⋂ i, {w | 0 < w i}
  have hP : IsOpen P := isOpen_iInter_of_finite (fun _ => isOpen_lt continuous_const (continuous_apply _))
  let f : ℝ → ι → ℝ := fun t i => x i + t
  have hf : Continuous f := by unfold f; fun_prop
  have hzero : (0:ℝ) ∈ f ⁻¹' U := by simpa [f] using hx
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp ((hU.preimage hf).mem_nhds hzero)
  have ht : r/2 ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have hp : f (r/2) ∈ P := Set.mem_iInter.mpr (fun i => by
    change 0 < x i + r/2
    linarith [hx0 i])
  obtain ⟨w,hw,hg⟩ := generic_weights_in_open c hc (U ∩ P) (hU.inter hP)
    ⟨f (r/2), hball ht, hp⟩
  exact ⟨w, hw.1, Set.mem_iInter.mp hw.2, hg⟩

end RunoffTopology

namespace RecursiveRunoff

/-- Sum the weights of identical ballots at their corresponding ranking. -/
def weightOfBallots {n : ℕ} : List (List (Fin n) × ℕ) → Ranking n → ℝ
  | [], _ => 0
  | e :: xs, r => (if e.1 = r.val then (e.2 : ℝ) else 0) + weightOfBallots xs r

theorem weightOfBallots_nonneg {n : ℕ} (xs : List (List (Fin n) × ℕ)) (r : Ranking n) :
    0 ≤ weightOfBallots xs r := by
  induction xs with
  | nil => exact le_rfl
  | cons b xs ih =>
    unfold weightOfBallots
    exact add_nonneg (by split <;> positivity) ih

theorem profileScores_weightOfBallots {n : ℕ} (xs : List (List (Fin n) × ℕ))
    (hvalid : ∀ e ∈ xs, e.1.Perm (List.finRange n)) (S : Menu n) (i : Fin n) :
    profileScores (weightOfBallots xs) S i = ((ballotScores xs S i : ℕ) : ℝ) := by
  classical
  induction xs with
  | nil => simp [profileScores, weightOfBallots, ballotScores]
  | cons e xs ih =>
    have he := hvalid e (List.mem_cons_self)
    let r₀ : Ranking n := ⟨e.1, List.mem_toFinset.mpr (List.mem_permutations.mpr he)⟩
    have htail := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx))
    have hsingle :
        (∑ r : Ranking n, (if firstOn r.val S = some i then (1:ℝ) else 0) *
          (if e.1 = r.val then (e.2:ℝ) else 0)) =
        (if firstOn e.1 S = some i then (e.2:ℝ) else 0) := by
      rw [Finset.sum_eq_single r₀]
      · simp only [r₀, if_true]; split <;> simp_all
      · intro r _ hr
        have hx : e.1 ≠ r.val := fun h => hr (Subtype.ext h.symm)
        simp [hx]
      · simp
    unfold profileScores at htail ⊢
    simp only [weightOfBallots, mul_add, Finset.sum_add_distrib, hsingle, htail]
    by_cases h : firstOn e.1 S = some i <;> simp [ballotScores,h]

namespace Five
def rawWeight : Ranking 5 → ℝ := weightOfBallots ballots

theorem rawWeight_nonneg (r : Ranking 5) : 0 ≤ rawWeight r := weightOfBallots_nonneg _ _

theorem profileScores_rawWeight (S : Menu 5) (i : Fin 5) :
    profileScores rawWeight S i = ((ballotScores ballots S i : ℕ) : ℝ) :=
  profileScores_weightOfBallots _ profile_valid.1 S i

end Five
end RecursiveRunoff

namespace RecursiveRunoff
open Set

theorem generic_cell {n : ℕ} {α : Type*} [LinearOrder α]
    (s : Scores n α)
    (hdef : ∀ S : Menu n, S.Nonempty →
      ((initial s).1 S).isSome = true ∧ ((initial s).2 S).isSome = true)
    (w₀ : Ranking n → ℝ) (h₀ : Refines s (profileScores w₀)) (h₀pos : ∀ r, 0 ≤ w₀ r)
    (a : ℕ → Ranking n → ℝ) (b : ℕ → ℝ)
    (hproper : ∀ j, ∃ r, a j r ≠ b j) :
    ∃ p : Ranking n → ℝ, (∀ r, 0 < p r) ∧ (∑ r, p r) = 1 ∧
      (∀ j, ∑ r, a j r * p r ≠ b j) ∧ initial (profileScores p) = initial s := by
  classical
  let c := fun j r => a j r - b j
  have hc : ∀ j, ∃ r, c j r ≠ 0 := fun j => by
    obtain ⟨r, hr⟩ := hproper j
    exact ⟨r, sub_ne_zero.mpr hr⟩
  obtain ⟨w,href,hpos,hav⟩ := RunoffTopology.positive_generic_weights_in_open c hc
    {v | Refines s (profileScores v)} (refinement_open s) w₀ h₀ h₀pos
  have hwr : Refines s (profileScores w) := href
  let m := ∑ r, w r
  obtain ⟨r₀,_⟩ := hproper 0
  have hm : 0 < m := Finset.sum_pos' (fun r _ => (hpos r).le) ⟨r₀,Finset.mem_univ _,hpos r₀⟩
  let p := fun r => w r / m
  refine ⟨p, fun r => div_pos (hpos r) hm, ?_, ?_, ?_⟩
  · change (∑ r, w r / m) = 1
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hm.ne'
  · intro j h
    apply hav j
    have hscale : (∑ r, a j r * w r) / m = b j := by
      simpa only [p, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul] using h
    have hmul := (div_eq_iff hm.ne').mp hscale
    change (∑ r, (a j r - b j) * w r) = 0
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact sub_eq_zero.mpr hmul
  · apply initial_refined _ hdef
    intro S i j h
    have sc (k : Fin n) : profileScores p S k = profileScores w S k / m := by
      simp only [profileScores, p, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    rw [sc,sc]
    exact div_lt_div_of_pos_right (hwr S i j h) hm

end RecursiveRunoff

namespace RecursiveRunoff.Five

/-- Every prescribed countable collection of proper affine hyperplanes misses
a profile with the same four-phase orbit as the explicit 21-voter profile. -/
theorem generic_four_phase_witness (c : ℕ → Ranking 5 → ℝ) (b : ℕ → ℝ)
    (hproper : ∀ j, ∃ r, c j r ≠ b j) :
    ∃ p : Ranking 5 → ℝ, Simplex p ∧ (∀ j, ∑ r, c j r * p r ≠ b j) ∧
      UniqueExtrema p ∧ FourPhases p ∧ ¬ Stabilizes p := by
  classical
  have href : Refines (ballotScores ballots) (profileScores rawWeight) := by
    intro S i j hij
    rw [profileScores_rawWeight, profileScores_rawWeight]
    exact_mod_cast hij
  obtain ⟨p, hp, hsum, havoid, heq⟩ := generic_cell (ballotScores ballots)
    all_well_defined rawWeight href rawWeight_nonneg c b hproper
  refine ⟨p, ⟨fun i => (hp i).le, hsum⟩, havoid, ?_, ?_, ?_⟩
  · unfold UniqueExtrema
    rw [heq]
    exact all_well_defined
  · intro k
    simpa only [result, heq] using winners_by_phase k
  · rintro ⟨i, K, hs⟩
    apply no_eventual_two_cycle
    refine ⟨K, fun k hk => ?_⟩
    have hm := hs k hk
    have hm' := hs (k + 2) (by omega)
    unfold result at hm hm'
    rw [heq] at hm hm'
    exact hm'.trans hm.symm

end RecursiveRunoff.Five

end OMA.S_mo_420356

open OMA.S_mo_420356.RecursiveRunoff in
theorem OMA.solution : type_of% @OMA.S_mo_420356.main := by
  classical
  constructor
  · exact Five.generic_four_phase_witness
  · refine ⟨tableBound, ?_⟩
    intro n hn p _ h
    exact ⟨winner_defined hn _ (initial_good_of_defined (profileScores p) h),
      uniform_period (initial (profileScores p))⟩
