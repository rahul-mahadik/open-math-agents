/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
A high-deficit adjacent-pair response strategy for Catch-Up.
This is an infinite-parameter special case, not a proof of the interval conjecture.
The small-deficit regime (g < number of pairs) remains outside the theorem.

Minimal-import audit: PinnedCatchUp below copies the exact pinned Outcome,
Outcome.neg, Outcome.best and valueAux bodies from
FormalConjectures/Paper/CatchUpConjecture.lean, with a namespace change only.
The original import currently depends on the unfinished whole-Mathlib prewarm.
No claim of an original-import audit is made by this file.

Credit: pairUnion and pair API are adapted from Daniel Puri's
https://github.com/danielpuri1901/erdos-lean-formalization/tree/deep/catchup
Solution/Reduction.lean and Solution/Pairs.lean (MIT), commit
9c848b0a35cc23a71b43d77c38b8e4177ea46b2d.

MIT License

Copyright (c) 2026 Daniel Puri

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.


The Outcome.best fold lemmas are adapted from @tatashbar's site reduction R1.
The high-deficit invariant and proof were developed independently here.
-/

open scoped Classical

namespace PinnedCatchUp

inductive Outcome
  | win
  | loss
  | draw
deriving DecidableEq, Repr

/-- Negates an outcome, swapping win and loss. Used when switching player perspectives. -/
def Outcome.neg : Outcome → Outcome
  | win => loss
  | loss => win
  | draw => draw

/--
Computes the best outcome for the current player from a list of possible outcomes.
Win > Draw > Loss.
-/
def Outcome.best (os : List Outcome) : Outcome :=
  os.foldl (fun
    | .win,  _     => .win
    | _,     .win  => .win
    | .draw, _     => .draw
    | _,     .draw => .draw
    | _,     _     => .loss) .loss


/-
Define the recursive game value functions.
-/

/--
`value remaining s_me s_opp isFirstMove` evaluates the position where:

* `remaining` is the set `S'` of numbers not yet taken.
* `s_me` is the current score of the player who is about to act (the “current player”).
* `s_opp` is the opponent’s current score.
* `isFirstMove` indicates whether we are in the special very first move of the whole game,
  where the rules force exactly one pick and then the turn passes.

The result is the game-theoretic value from the current player’s point of view:
`.win` / `.loss` / `.draw`, assuming optimal play from both sides.

We model a single *turn* (which may consist of several picks `$x_1,...,x_k$`) by recursion:
the current player chooses one number `x`; if they are still strictly behind after taking it, they must
continue the same turn (so the recursive call keeps the same “current player”);
once they catch up (score ≥ opponent), the turn ends and we swap players.
-/
noncomputable def valueAux (remaining : Finset ℕ) (s_me s_opp : ℕ) (isFirstMove : Bool) : Outcome :=
  -- If no numbers remain, the game is over. Compare final scores.
  if remaining = ∅ then
    if s_me > s_opp then
      -- Current player ends with strictly larger score.
      .win
    else if s_opp > s_me then
      -- Opponent ends with strictly larger score.
      .loss
    else
      -- Scores are equal.
      .draw
  else
    -- Terminal rule / pruning:
    -- If even taking *all* remaining numbers would still leave the current player behind,
    -- then there is no legal catch-up sequence (in the TeX: no `$x_1,...,x_k$` with final sum ≥ gap).
    -- By the rules, the current player takes everything and the game ends immediately,
    -- but under this inequality they must still lose.
    if s_me + remaining.sum (fun x => x) < s_opp then
      .loss
    else
      -- Otherwise, the current player can pick some `$x \in$ remaining`.
      -- We evaluate every possible next pick under optimal play, then take the best outcome.
      let moves := remaining.attach.toList
      let outcomes := moves.map (fun ⟨x, _⟩ =>
        -- Take `x`: update current player's score and remove `x` from the set.
        let s_me' := s_me + x
        let remaining' := remaining.erase x

        if isFirstMove then
          -- First move rule (TeX item (1)):
          -- On the first move, `p1` must take exactly one element and then the turn passes.
          -- We therefore swap roles, evaluate from the opponent’s perspective, and negate
          -- to convert back to the current player's perspective.
          (valueAux remaining' s_opp s_me' false).neg
        else
          -- Subsequent move rule (TeX item (2)):
          -- On a turn, the current player must keep taking numbers while strictly behind,
          -- and stops as soon as they reach or exceed the opponent.
          if s_me' ≥ s_opp then
            -- We have caught up (or overtaken) on this pick: the turn ends and the opponent moves next.
            -- Swap players and negate to return to the current player's perspective.
            (valueAux remaining' s_opp s_me' false).neg
          else
            -- Still strictly behind after taking `x`: rules force us to continue the same turn,
            -- so the same player remains “current” in the recursive call.
            valueAux remaining' s_me' s_opp false
      )
      -- Optimal play: choose the best outcome among all legal next picks.
      .best outcomes
termination_by remaining.card
decreasing_by
  all_goals
    simpa [remaining'] using Finset.card_erase_lt_of_mem ‹_›


end PinnedCatchUp

namespace CatchUpHighDeficit

open PinnedCatchUp

lemma best_ne_loss_aux (os : List Outcome) : ∀ acc : Outcome,
    (acc ≠ .loss ∨ ∃ o ∈ os, o ≠ .loss) →
    os.foldl (fun
      | .win,  _     => .win
      | _,     .win  => .win
      | .draw, _     => .draw
      | _,     .draw => .draw
      | _,     _     => .loss) acc ≠ .loss := by
  induction os with
  | nil => intro acc h; simpa using h
  | cons o os ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨o', ho', hne⟩
    · left; cases acc <;> cases o <;> simp_all
    · simp only [List.mem_cons] at ho'
      rcases ho' with rfl | ho'
      · left; cases acc <;> cases o' <;> simp_all
      · by_cases hx : (match acc, o with
          | .win,  _     => Outcome.win
          | _,     .win  => .win
          | .draw, _     => .draw
          | _,     .draw => .draw
          | _,     _     => .loss) = .loss
        · right; exact ⟨o', ho', hne⟩
        · left; exact hx

lemma best_ne_loss {os : List Outcome} {o : Outcome} (ho : o ∈ os) (hne : o ≠ .loss) :
    Outcome.best os ≠ .loss :=
  best_ne_loss_aux os .loss (Or.inr ⟨o, ho, hne⟩)

lemma best_ne_win_aux (os : List Outcome) : ∀ acc : Outcome, acc ≠ .win →
    (∀ o ∈ os, o ≠ .win) →
    os.foldl (fun
      | .win,  _     => .win
      | _,     .win  => .win
      | .draw, _     => .draw
      | _,     .draw => .draw
      | _,     _     => .loss) acc ≠ .win := by
  induction os with
  | nil => intro acc h _; simpa using h
  | cons o os ih =>
    intro acc hacc hall
    simp only [List.foldl_cons]
    apply ih
    · have := hall o (by simp)
      cases acc <;> cases o <;> simp_all
    · intro o' ho'; exact hall o' (by simp [ho'])

lemma best_ne_win {os : List Outcome} (h : ∀ o ∈ os, o ≠ .win) : Outcome.best os ≠ .win :=
  best_ne_win_aux os .loss (by decide) h

lemma neg_ne_loss {o : Outcome} (h : o ≠ .win) : o.neg ≠ .loss := by
  cases o <;> simp_all [Outcome.neg]

lemma neg_ne_win {o : Outcome} (h : o ≠ .loss) : o.neg ≠ .win := by
  cases o <;> simp_all [Outcome.neg]


def PairStarts (A : Finset ℕ) : Prop := 0 ∉ A ∧ ∀ a ∈ A, a + 1 ∉ A

def pairUnion (A : Finset ℕ) : Finset ℕ := A ∪ A.image (· + 1)

theorem mem_pairUnion {A : Finset ℕ} {x : ℕ} : x ∈ pairUnion A ↔ x ∈ A ∨ ∃ a ∈ A, x = a + 1 := by
  simp only [pairUnion, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨a, ha, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, ha, rfl⟩
  · rintro (h | ⟨a, ha, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, ha, rfl⟩

theorem pairUnion_empty : pairUnion (∅ : Finset ℕ) = ∅ := by simp [pairUnion]

theorem zero_notMem_pairUnion {A : Finset ℕ} (hA : PairStarts A) : 0 ∉ pairUnion A := by
  rw [mem_pairUnion]
  rintro (h | ⟨a, _, h⟩)
  · exact hA.1 h
  · omega

theorem pairStarts_erase {A : Finset ℕ} (hA : PairStarts A) (a : ℕ) : PairStarts (A.erase a) :=
  ⟨fun h => hA.1 (Finset.mem_of_mem_erase h),
   fun b hb h => hA.2 b (Finset.mem_of_mem_erase hb) (Finset.mem_of_mem_erase h)⟩

/-- Removing a whole pair from a pair union. -/
theorem pairUnion_erase_erase {A : Finset ℕ} (hA : PairStarts A) {a : ℕ} (ha : a ∈ A) :
    ((pairUnion A).erase a).erase (a + 1) = pairUnion (A.erase a) := by
  ext x
  simp only [Finset.mem_erase, mem_pairUnion]
  constructor
  · rintro ⟨hx1, hx2, hx | ⟨b, hb, rfl⟩⟩
    · exact Or.inl ⟨hx2, hx⟩
    · refine Or.inr ⟨b, ⟨?_, hb⟩, rfl⟩
      omega
  · rintro (⟨hx1, hx⟩ | ⟨b, ⟨hb1, hb⟩, rfl⟩)
    · refine ⟨?_, hx1, Or.inl hx⟩
      rintro rfl
      exact hA.2 a ha hx
    · refine ⟨?_, ?_, Or.inr ⟨b, hb, rfl⟩⟩
      · omega
      · intro h
        exact hA.2 b hb (by rw [h]; exact ha)


lemma value_unfold (R : Finset ℕ) (s t : ℕ) (hR : R ≠ ∅)
    (hsum : ¬ s + R.sum (fun x => x) < t) :
    valueAux R s t false = Outcome.best (R.attach.toList.map (fun x =>
      if s + x.1 ≥ t then (valueAux (R.erase x.1) t (s + x.1) false).neg
      else valueAux (R.erase x.1) (s + x.1) t false)) := by
  rw [valueAux]
  simp [hR, hsum]

lemma best_eq_loss {os : List Outcome} (h : ∀ o ∈ os, o = .loss) :
    Outcome.best os = .loss := by
  have aux : ∀ os : List Outcome, (∀ o ∈ os, o = .loss) →
      os.foldl (fun
        | .win, _ => .win
        | _, .win => .win
        | .draw, _ => .draw
        | _, .draw => .draw
        | _, _ => .loss) (Outcome.loss) = Outcome.loss := by
    intro os
    induction os with
    | nil => simp
    | cons o os ih =>
      intro hh
      have ho := hh o (by simp)
      subst o
      simp only [List.foldl_cons]
      exact ih (fun o ho => hh o (by simp [ho]))
  exact aux os h

lemma best_eq_win_of_mem {os : List Outcome} (h : Outcome.win ∈ os) :
    Outcome.best os = .win := by
  have aux : ∀ os : List Outcome, ∀ acc : Outcome,
      (acc = .win ∨ .win ∈ os) →
      os.foldl (fun
        | .win, _ => .win
        | _, .win => .win
        | .draw, _ => .draw
        | _, .draw => .draw
        | _, _ => .loss) acc = .win := by
    intro os
    induction os with
    | nil => intro acc hh; simpa using hh
    | cons o os ih =>
      intro acc hh
      simp only [List.foldl_cons]
      apply ih
      rcases hh with rfl | hh
      · left; cases o <;> rfl
      · rcases List.mem_cons.mp hh with rfl | hh
        · left; cases acc <;> rfl
        · exact Or.inr hh
  exact aux os .loss (Or.inr h)

lemma catching_move_not_loss {R : Finset ℕ} {s t x : ℕ}
    (hx : x ∈ R) (hcatch : t ≤ s + x)
    (hchild : valueAux (R.erase x) t (s + x) false ≠ .win) :
    valueAux R s t false ≠ .loss := by
  have hR : R ≠ ∅ := Finset.ne_empty_of_mem hx
  have hxsum : x ≤ R.sum (fun x => x) :=
    Finset.single_le_sum (fun a _ => Nat.zero_le a) hx
  rw [value_unfold R s t hR (by omega)]
  apply best_ne_loss (o := (valueAux (R.erase x) t (s + x) false).neg)
  · apply List.mem_map.mpr
    exact ⟨⟨x, hx⟩, by simp, by simp [hcatch]⟩
  · exact neg_ne_loss hchild

lemma catching_move_win {R : Finset ℕ} {s t x : ℕ}
    (hx : x ∈ R) (hcatch : t ≤ s + x)
    (hchild : valueAux (R.erase x) t (s + x) false = .loss) :
    valueAux R s t false = .win := by
  have hR : R ≠ ∅ := Finset.ne_empty_of_mem hx
  have hxsum : x ≤ R.sum (fun x => x) :=
    Finset.single_le_sum (fun a _ => Nat.zero_le a) hx
  rw [value_unfold R s t hR (by omega)]
  apply best_eq_win_of_mem
  apply List.mem_map.mpr
  exact ⟨⟨x, hx⟩, by simp, by simp [hcatch, hchild, Outcome.neg]⟩

lemma paired_reply_data {A : Finset ℕ} (hA : PairStarts A) {x : ℕ}
    (hx : x ∈ pairUnion A) :
    ∃ a ∈ A, ∃ y ∈ (pairUnion A).erase x,
      a ≤ x ∧ x ≤ y + 1 ∧ y ≤ x + 1 ∧
      ((pairUnion A).erase x).erase y = pairUnion (A.erase a) := by
  rcases mem_pairUnion.mp hx with ha | ⟨a, ha, rfl⟩
  · refine ⟨x, ha, x + 1, ?_, le_rfl, by omega, by omega, ?_⟩
    · simp only [Finset.mem_erase]
      exact ⟨by omega, mem_pairUnion.mpr (Or.inr ⟨x, ha, rfl⟩)⟩
    · exact pairUnion_erase_erase hA ha
  · refine ⟨a, ha, a, ?_, by omega, by omega, by omega, ?_⟩
    · simp only [Finset.mem_erase]
      exact ⟨by omega, mem_pairUnion.mpr (Or.inl ha)⟩
    · rw [Finset.erase_right_comm]
      exact pairUnion_erase_erase hA ha

/-- A paired response prevents a win when the deficit is at least the number
of remaining pairs and each start is at least deficit + pair count - 1.
Strict inequality between deficit and pair count forces a strict loss. -/
theorem high_deficit (A : Finset ℕ) (hA : PairStarts A) (s t : ℕ)
    (hgap : s + A.card ≤ t)
    (hmin : ∀ a ∈ A, t + A.card ≤ s + a + 1) :
    valueAux (pairUnion A) s t false ≠ .win ∧
      (s + A.card < t → valueAux (pairUnion A) s t false = .loss) := by
  induction A using Finset.strongInductionOn generalizing s t with
  | _ A ih =>
    by_cases hAz : A = ∅
    · subst A
      have hval : valueAux (pairUnion ∅) s t false =
          (if s > t then .win else if t > s then .loss else .draw) := by
        rw [pairUnion_empty, valueAux]
        simp only [ite_true]
      rw [hval]
      simp only [Finset.card_empty, Nat.add_zero] at hgap ⊢
      simp only [show ¬ s > t by omega, if_false]
      constructor
      · split_ifs <;> decide
      · intro hst
        simp only [show t > s by omega, if_true]
    have hcard : 0 < A.card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hAz)
    have hR : pairUnion A ≠ ∅ := by
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hAz
      exact Finset.ne_empty_of_mem (mem_pairUnion.mpr (Or.inl ha))
    by_cases hprune : s + (pairUnion A).sum (fun x => x) < t
    · rw [valueAux]
      simp [hR, hprune]
    rw [value_unfold _ _ _ hR hprune]
    have hall : ∀ o ∈ (pairUnion A).attach.toList.map (fun x =>
        if s + x.1 ≥ t then
          (valueAux ((pairUnion A).erase x.1) t (s + x.1) false).neg
        else valueAux ((pairUnion A).erase x.1) (s + x.1) t false),
        o ≠ .win ∧ (s + A.card < t → o = .loss) := by
      intro o ho
      obtain ⟨⟨x, hx⟩, _, rfl⟩ := List.mem_map.mp ho
      obtain ⟨a, ha, y, hy, hax, hxy, hyx, herase⟩ := paired_reply_data hA hx
      have hcard' : (A.erase a).card + 1 = A.card := by
        exact Finset.card_erase_add_one ha
      have hcatch : t ≤ s + x := by have := hmin a ha; omega
      have hmate : s + x ≤ t + y := by omega
      have hgap' : s + x + (A.erase a).card ≤ t + y := by omega
      have hmin' : ∀ b ∈ A.erase a,
          t + y + (A.erase a).card ≤ s + x + b + 1 := by
        intro b hb
        have := hmin b (Finset.mem_of_mem_erase hb)
        omega
      have hi := ih (A.erase a) (Finset.erase_ssubset ha)
        (pairStarts_erase hA a) (s + x) (t + y) hgap' hmin'
      simp only [hcatch, if_true]
      constructor
      · apply neg_ne_win
        apply catching_move_not_loss hy hmate
        simpa only [herase] using hi.1
      · intro hstrict
        have hstrict' : s + x + (A.erase a).card < t + y := by omega
        have hw := catching_move_win hy hmate (by
          simpa only [herase] using hi.2 hstrict')
        simp only [hw, Outcome.neg]
    constructor
    · exact best_ne_win (fun o ho => (hall o ho).1)
    · intro hstrict
      exact best_eq_loss (fun o ho => (hall o ho).2 hstrict)

/-- The high-deficit theorem with the lower bound stated as a gap. -/
theorem high_deficit_subtraction (A : Finset ℕ) (hA : PairStarts A) (s t : ℕ)
    (hgap : s + A.card ≤ t)
    (hmin : ∀ a ∈ A, t - s + A.card - 1 ≤ a) :
    valueAux (pairUnion A) s t false ≠ .win ∧
      (s + A.card < t → valueAux (pairUnion A) s t false = .loss) := by
  apply high_deficit A hA s t hgap
  intro a ha
  have hcard : 0 < A.card := Finset.card_pos.mpr ⟨a, ha⟩
  have := hmin a ha
  omega

/-- A gap-only formulation, including the empty pair union. -/
theorem high_deficit_gap (A : Finset ℕ) (hA : PairStarts A) (g : ℕ)
    (hgap : A.card ≤ g) (hmin : ∀ a ∈ A, g + A.card - 1 ≤ a) :
    valueAux (pairUnion A) 0 g false ≠ .win ∧
      (A.card < g → valueAux (pairUnion A) 0 g false = .loss) := by
  simpa only [Nat.zero_add, Nat.sub_zero] using
    high_deficit_subtraction A hA 0 g (by simpa only [Nat.zero_add] using hgap)
      (by simpa only [Nat.sub_zero] using hmin)


end CatchUpHighDeficit
