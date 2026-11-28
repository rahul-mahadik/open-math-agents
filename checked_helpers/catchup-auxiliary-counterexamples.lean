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
import Mathlib.Algebra.Ring.Parity

/-!
A strict win/loss strategy-certificate checker for the exact pinned Catch-Up recurrence.
A finite counterexample to an external stronger structural claim will be appended.
This file makes no claim to refute the interval conjecture or the site H1/H2.

Minimal-import audit: PinnedCatchUp below copies the exact pinned Outcome,
Outcome.neg, Outcome.best and valueAux bodies from
FormalConjectures/Paper/CatchUpConjecture.lean, with a namespace change only.
The original import currently depends on the unfinished whole-Mathlib prewarm.
No claim of an original-import audit is made by this file.

Credit: pairUnion and pair API are adapted from Daniel Puri's
https://github.com/danielpuri1901/erdos-lean-formalization/tree/deep/catchup
Solution/Reduction.lean and Solution/Pairs.lean (MIT), source commit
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
The strict certificate checker and soundness proof were developed independently here.
Counterexamples and certificate search by the local collaborative scout, independently
validated against the absolute-score pinned recurrence.

The source copied below is Apache-2.0 Formal Conjectures code (authors credited
in the pinned upstream file); the substantial adapted pair API is covered by the
MIT notice above.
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

end CatchUpHighDeficit

namespace CatchUpCertificate

open PinnedCatchUp CatchUpHighDeficit

inductive Cert where
  | leaf : Cert
  | pick : ℕ → Cert → Cert
  | all : (ℕ → Cert) → Cert

def remove (l : List ℕ) (x : ℕ) : List ℕ := l.filter (fun y => y != x)

lemma remove_nodup {l : List ℕ} (x : ℕ) (h : l.Nodup) : (remove l x).Nodup :=
  h.filter _

lemma remove_toFinset (l : List ℕ) (x : ℕ) : (remove l x).toFinset = l.toFinset.erase x := by
  ext y
  simp [remove, and_comm]

lemma sum_toFinset {l : List ℕ} (h : l.Nodup) :
    l.toFinset.sum (fun x => x) = l.sum := by
  simpa using List.sum_toFinset (fun x : ℕ => x) h

def check : ℕ → List ℕ → ℕ → ℕ → Bool → Cert → Bool
  | fuel, l, s, t, wantWin, cert =>
    if l = [] then
      if wantWin then decide (t < s) else decide (s < t)
    else if s + l.sum < t then !wantWin
    else
      match fuel, wantWin, cert with
      | n + 1, true, .pick x child =>
        decide (x ∈ l) &&
          if s + x ≥ t then check n (remove l x) t (s + x) false child
          else check n (remove l x) (s + x) t true child
      | n + 1, false, .all children =>
        l.all (fun x =>
          if s + x ≥ t then check n (remove l x) t (s + x) true (children x)
          else check n (remove l x) (s + x) t false (children x))
      | _, _, _ => false

lemma check_nil (fuel s t : ℕ) (w : Bool) (c : Cert) :
    check fuel [] s t w c = if w then decide (t < s) else decide (s < t) := by
  cases fuel <;> cases w <;> cases c <;> rfl

lemma check_pruned (fuel : ℕ) (l : List ℕ) (s t : ℕ) (w : Bool) (c : Cert)
    (hl : l ≠ []) (hs : s + l.sum < t) : check fuel l s t w c = !w := by
  cases fuel <;> cases w <;> cases c <;> simp [check, hl, hs]

theorem check_sound (fuel : ℕ) (l : List ℕ) (s t : ℕ) (wantWin : Bool) (cert : Cert)
    (hn : l.Nodup) (h : check fuel l s t wantWin cert = true) :
    valueAux l.toFinset s t false = if wantWin then .win else .loss := by
  induction fuel generalizing l s t wantWin cert with
  | zero =>
    by_cases hl : l = []
    · subst l
      rw [check_nil] at h
      cases wantWin <;> simp only [Bool.false_eq_true, if_false,
        if_true, decide_eq_true_eq] at h
      · simp [valueAux, h, Nat.not_lt.mpr (Nat.le_of_lt h)]
      · simp [valueAux, h]
    · have hR : l.toFinset ≠ ∅ := by simpa using hl
      by_cases hs : s + l.sum < t
      · rw [check_pruned _ _ _ _ _ _ hl hs] at h
        cases wantWin <;> simp at h ⊢
        rw [valueAux]
        simp [hR, sum_toFinset hn, hs]
      · simp [check, hl, hs] at h
  | succ n ih =>
    by_cases hl : l = []
    · subst l
      rw [check_nil] at h
      cases wantWin <;> simp only [Bool.false_eq_true, if_false,
        if_true, decide_eq_true_eq] at h
      · simp [valueAux, h, Nat.not_lt.mpr (Nat.le_of_lt h)]
      · simp [valueAux, h]
    · have hR : l.toFinset ≠ ∅ := by simpa using hl
      by_cases hs : s + l.sum < t
      · rw [check_pruned _ _ _ _ _ _ hl hs] at h
        cases wantWin <;> simp at h ⊢
        rw [valueAux]
        simp [hR, sum_toFinset hn, hs]
      · have hsR : ¬ s + l.toFinset.sum (fun x => x) < t := by
          simpa [sum_toFinset hn] using hs
        cases wantWin with
        | true =>
          cases cert with
          | leaf => simp [check, hl, hs] at h
          | all cs => simp [check, hl, hs] at h
          | pick x child =>
            simp only [check, if_neg hl, if_neg hs, Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨hx, hc⟩ := h
            have hm : (if s + x ≥ t then
                (valueAux (l.toFinset.erase x) t (s + x) false).neg
                else valueAux (l.toFinset.erase x) (s + x) t false) = .win := by
              by_cases hcatch : s + x ≥ t
              · simp only [if_pos hcatch] at hc ⊢
                have hv := ih (remove l x) t (s + x) false child (remove_nodup x hn) hc
                simpa only [remove_toFinset, Bool.false_eq_true, if_false, Outcome.neg] using
                  congrArg Outcome.neg hv
              · simp only [if_neg hcatch] at hc ⊢
                simpa only [remove_toFinset, if_true] using
                  ih (remove l x) (s + x) t true child (remove_nodup x hn) hc
            rw [value_unfold l.toFinset s t hR hsR]
            apply best_eq_win_of_mem
            apply List.mem_map.mpr
            exact ⟨⟨x, List.mem_toFinset.mpr hx⟩, by simp, hm⟩
        | false =>
          cases cert with
          | leaf => simp [check, hl, hs] at h
          | pick x c => simp [check, hl, hs] at h
          | all cs =>
            simp only [check, if_neg hl, if_neg hs, List.all_eq_true] at h
            rw [value_unfold l.toFinset s t hR hsR]
            apply best_eq_loss
            intro o ho
            obtain ⟨x, _, rfl⟩ := List.mem_map.mp ho
            have hc := h x.1 (List.mem_toFinset.mp x.2)
            by_cases hcatch : s + x.1 ≥ t
            · simp only [if_pos hcatch] at hc ⊢
              have hv := ih (remove l x.1) t (s + x.1) true (cs x.1)
                (remove_nodup x.1 hn) hc
              simpa only [remove_toFinset, if_true, Outcome.neg] using
                congrArg Outcome.neg hv
            · simp only [if_neg hcatch] at hc ⊢
              simpa only [remove_toFinset, Bool.false_eq_true, if_false] using
                ih (remove l x.1) (s + x.1) t false (cs x.1) (remove_nodup x.1 hn) hc

-- Strict win/loss strategy DAG generated from the exact gap solver.
-- Paste within the namespace containing Cert; all children reference earlier definitions.
-- Input: [1, 2, 97, 98, 106, 107, 113, 114, 134, 135, 172, 173], initial scores 0 and 2, wantWin=true.
def cert0 : Cert := .leaf
def cert1 : Cert := .pick 173 cert0
def cert2 : Cert := .leaf
def cert3 : Cert := .pick 172 cert2
def cert4 : Cert := .all (fun x => if x = 172 then cert1 else if x = 173 then cert3 else .leaf)
def cert5 : Cert := .pick 135 cert4
def cert6 : Cert := .pick 173 cert2
def cert7 : Cert := .leaf
def cert8 : Cert := .pick 172 cert7
def cert9 : Cert := .all (fun x => if x = 172 then cert6 else if x = 173 then cert8 else .leaf)
def cert10 : Cert := .pick 134 cert9
def cert11 : Cert := .leaf
def cert12 : Cert := .pick 173 cert11
def cert13 : Cert := .pick 134 cert12
def cert14 : Cert := .leaf
def cert15 : Cert := .pick 172 cert14
def cert16 : Cert := .pick 134 cert15
def cert17 : Cert := .all (fun x => if x = 134 then cert5 else if x = 135 then cert10 else if x = 172 then cert13 else if x = 173 then cert16 else .leaf)
def cert18 : Cert := .pick 114 cert17
def cert19 : Cert := .pick 135 cert9
def cert20 : Cert := .pick 173 cert7
def cert21 : Cert := .leaf
def cert22 : Cert := .pick 172 cert21
def cert23 : Cert := .all (fun x => if x = 172 then cert20 else if x = 173 then cert22 else .leaf)
def cert24 : Cert := .pick 134 cert23
def cert25 : Cert := .pick 173 cert14
def cert26 : Cert := .pick 134 cert25
def cert27 : Cert := .leaf
def cert28 : Cert := .pick 172 cert27
def cert29 : Cert := .pick 134 cert28
def cert30 : Cert := .all (fun x => if x = 134 then cert19 else if x = 135 then cert24 else if x = 172 then cert26 else if x = 173 then cert29 else .leaf)
def cert31 : Cert := .pick 113 cert30
def cert32 : Cert := .leaf
def cert33 : Cert := .pick 173 cert32
def cert34 : Cert := .leaf
def cert35 : Cert := .pick 172 cert34
def cert36 : Cert := .all (fun x => if x = 114 then cert9 else if x = 172 then cert33 else if x = 173 then cert35 else .leaf)
def cert37 : Cert := .pick 135 cert36
def cert38 : Cert := .pick 113 cert37
def cert39 : Cert := .pick 173 cert34
def cert40 : Cert := .leaf
def cert41 : Cert := .pick 172 cert40
def cert42 : Cert := .all (fun x => if x = 114 then cert23 else if x = 172 then cert39 else if x = 173 then cert41 else .leaf)
def cert43 : Cert := .pick 134 cert42
def cert44 : Cert := .pick 113 cert43
def cert45 : Cert := .pick 135 cert2
def cert46 : Cert := .pick 134 cert7
def cert47 : Cert := .all (fun x => if x = 134 then cert45 else if x = 135 then cert46 else .leaf)
def cert48 : Cert := .pick 135 cert32
def cert49 : Cert := .pick 134 cert34
def cert50 : Cert := .all (fun x => if x = 114 then cert47 else if x = 134 then cert48 else if x = 135 then cert49 else .leaf)
def cert51 : Cert := .pick 173 cert50
def cert52 : Cert := .pick 113 cert51
def cert53 : Cert := .pick 135 cert7
def cert54 : Cert := .pick 134 cert21
def cert55 : Cert := .all (fun x => if x = 134 then cert53 else if x = 135 then cert54 else .leaf)
def cert56 : Cert := .pick 135 cert34
def cert57 : Cert := .pick 134 cert40
def cert58 : Cert := .all (fun x => if x = 114 then cert55 else if x = 134 then cert56 else if x = 135 then cert57 else .leaf)
def cert59 : Cert := .pick 172 cert58
def cert60 : Cert := .pick 113 cert59
def cert61 : Cert := .all (fun x => if x = 113 then cert18 else if x = 114 then cert31 else if x = 134 then cert38 else if x = 135 then cert44 else if x = 172 then cert52 else if x = 173 then cert60 else .leaf)
def cert62 : Cert := .pick 106 cert61
def cert63 : Cert := .leaf
def cert64 : Cert := .pick 173 cert63
def cert65 : Cert := .leaf
def cert66 : Cert := .pick 172 cert65
def cert67 : Cert := .all (fun x => if x = 172 then cert64 else if x = 173 then cert66 else .leaf)
def cert68 : Cert := .pick 135 cert67
def cert69 : Cert := .pick 173 cert65
def cert70 : Cert := .leaf
def cert71 : Cert := .pick 172 cert70
def cert72 : Cert := .all (fun x => if x = 172 then cert69 else if x = 173 then cert71 else .leaf)
def cert73 : Cert := .pick 134 cert72
def cert74 : Cert := .leaf
def cert75 : Cert := .pick 173 cert74
def cert76 : Cert := .pick 134 cert75
def cert77 : Cert := .leaf
def cert78 : Cert := .pick 172 cert77
def cert79 : Cert := .pick 134 cert78
def cert80 : Cert := .all (fun x => if x = 134 then cert68 else if x = 135 then cert73 else if x = 172 then cert76 else if x = 173 then cert79 else .leaf)
def cert81 : Cert := .pick 114 cert80
def cert82 : Cert := .pick 135 cert72
def cert83 : Cert := .leaf
def cert84 : Cert := .pick 172 cert83
def cert85 : Cert := .pick 134 cert70
def cert86 : Cert := .all (fun x => if x = 134 then cert84 else if x = 172 then cert85 else .leaf)
def cert87 : Cert := .pick 173 cert86
def cert88 : Cert := .pick 173 cert77
def cert89 : Cert := .pick 134 cert88
def cert90 : Cert := .leaf
def cert91 : Cert := .pick 172 cert90
def cert92 : Cert := .pick 135 cert91
def cert93 : Cert := .all (fun x => if x = 134 then cert82 else if x = 135 then cert87 else if x = 172 then cert89 else if x = 173 then cert92 else .leaf)
def cert94 : Cert := .pick 113 cert93
def cert95 : Cert := .leaf
def cert96 : Cert := .pick 173 cert95
def cert97 : Cert := .leaf
def cert98 : Cert := .pick 172 cert97
def cert99 : Cert := .all (fun x => if x = 114 then cert72 else if x = 172 then cert96 else if x = 173 then cert98 else .leaf)
def cert100 : Cert := .pick 135 cert99
def cert101 : Cert := .pick 113 cert100
def cert102 : Cert := .leaf
def cert103 : Cert := .pick 173 cert102
def cert104 : Cert := .leaf
def cert105 : Cert := .pick 172 cert104
def cert106 : Cert := .all (fun x => if x = 113 then cert72 else if x = 172 then cert103 else if x = 173 then cert105 else .leaf)
def cert107 : Cert := .pick 134 cert106
def cert108 : Cert := .pick 114 cert107
def cert109 : Cert := .pick 135 cert65
def cert110 : Cert := .all (fun x => if x = 134 then cert109 else if x = 135 then cert85 else .leaf)
def cert111 : Cert := .pick 135 cert95
def cert112 : Cert := .pick 134 cert97
def cert113 : Cert := .all (fun x => if x = 114 then cert110 else if x = 134 then cert111 else if x = 135 then cert112 else .leaf)
def cert114 : Cert := .pick 173 cert113
def cert115 : Cert := .pick 113 cert114
def cert116 : Cert := .pick 135 cert102
def cert117 : Cert := .pick 134 cert104
def cert118 : Cert := .all (fun x => if x = 113 then cert110 else if x = 134 then cert116 else if x = 135 then cert117 else .leaf)
def cert119 : Cert := .pick 172 cert118
def cert120 : Cert := .pick 114 cert119
def cert121 : Cert := .all (fun x => if x = 113 then cert81 else if x = 114 then cert94 else if x = 134 then cert101 else if x = 135 then cert108 else if x = 172 then cert115 else if x = 173 then cert120 else .leaf)
def cert122 : Cert := .pick 98 cert121
def cert123 : Cert := .leaf
def cert124 : Cert := .pick 173 cert123
def cert125 : Cert := .leaf
def cert126 : Cert := .pick 172 cert125
def cert127 : Cert := .all (fun x => if x = 106 then cert67 else if x = 172 then cert124 else if x = 173 then cert126 else .leaf)
def cert128 : Cert := .pick 135 cert127
def cert129 : Cert := .pick 173 cert125
def cert130 : Cert := .leaf
def cert131 : Cert := .pick 172 cert130
def cert132 : Cert := .all (fun x => if x = 106 then cert72 else if x = 172 then cert129 else if x = 173 then cert131 else .leaf)
def cert133 : Cert := .pick 134 cert132
def cert134 : Cert := .pick 135 cert63
def cert135 : Cert := .pick 134 cert65
def cert136 : Cert := .all (fun x => if x = 134 then cert134 else if x = 135 then cert135 else .leaf)
def cert137 : Cert := .pick 135 cert123
def cert138 : Cert := .pick 134 cert125
def cert139 : Cert := .all (fun x => if x = 106 then cert136 else if x = 134 then cert137 else if x = 135 then cert138 else .leaf)
def cert140 : Cert := .pick 173 cert139
def cert141 : Cert := .pick 135 cert125
def cert142 : Cert := .pick 134 cert130
def cert143 : Cert := .all (fun x => if x = 106 then cert110 else if x = 134 then cert141 else if x = 135 then cert142 else .leaf)
def cert144 : Cert := .pick 172 cert143
def cert145 : Cert := .all (fun x => if x = 106 then cert80 else if x = 134 then cert128 else if x = 135 then cert133 else if x = 172 then cert140 else if x = 173 then cert144 else .leaf)
def cert146 : Cert := .pick 114 cert145
def cert147 : Cert := .pick 98 cert146
def cert148 : Cert := .pick 106 cert30
def cert149 : Cert := .pick 98 cert93
def cert150 : Cert := .pick 135 cert132
def cert151 : Cert := .pick 98 cert150
def cert152 : Cert := .leaf
def cert153 : Cert := .pick 173 cert152
def cert154 : Cert := .leaf
def cert155 : Cert := .pick 172 cert154
def cert156 : Cert := .all (fun x => if x = 98 then cert23 else if x = 172 then cert153 else if x = 173 then cert155 else .leaf)
def cert157 : Cert := .pick 134 cert156
def cert158 : Cert := .pick 106 cert157
def cert159 : Cert := .pick 173 cert143
def cert160 : Cert := .pick 98 cert159
def cert161 : Cert := .pick 135 cert152
def cert162 : Cert := .pick 134 cert154
def cert163 : Cert := .all (fun x => if x = 98 then cert55 else if x = 134 then cert161 else if x = 135 then cert162 else .leaf)
def cert164 : Cert := .pick 172 cert163
def cert165 : Cert := .pick 106 cert164
def cert166 : Cert := .all (fun x => if x = 98 then cert148 else if x = 106 then cert149 else if x = 134 then cert151 else if x = 135 then cert158 else if x = 172 then cert160 else if x = 173 then cert165 else .leaf)
def cert167 : Cert := .pick 113 cert166
def cert168 : Cert := .pick 114 cert67
def cert169 : Cert := .pick 113 cert72
def cert170 : Cert := .pick 113 cert96
def cert171 : Cert := .pick 113 cert98
def cert172 : Cert := .all (fun x => if x = 113 then cert168 else if x = 114 then cert169 else if x = 172 then cert170 else if x = 173 then cert171 else .leaf)
def cert173 : Cert := .pick 114 cert127
def cert174 : Cert := .pick 113 cert132
def cert175 : Cert := .leaf
def cert176 : Cert := .pick 114 cert175
def cert177 : Cert := .pick 106 cert176
def cert178 : Cert := .all (fun x => if x = 106 then cert96 else if x = 114 then cert129 else if x = 173 then cert177 else .leaf)
def cert179 : Cert := .pick 113 cert178
def cert180 : Cert := .all (fun x => if x = 106 then cert98 else if x = 114 then cert131 else if x = 172 then cert177 else .leaf)
def cert181 : Cert := .pick 113 cert180
def cert182 : Cert := .all (fun x => if x = 106 then cert172 else if x = 113 then cert173 else if x = 114 then cert174 else if x = 172 then cert179 else if x = 173 then cert181 else .leaf)
def cert183 : Cert := .pick 135 cert182
def cert184 : Cert := .pick 98 cert183
def cert185 : Cert := .leaf
def cert186 : Cert := .pick 173 cert185
def cert187 : Cert := .leaf
def cert188 : Cert := .pick 172 cert187
def cert189 : Cert := .all (fun x => if x = 172 then cert186 else if x = 173 then cert188 else .leaf)
def cert190 : Cert := .pick 114 cert189
def cert191 : Cert := .pick 106 cert23
def cert192 : Cert := .pick 106 cert39
def cert193 : Cert := .pick 106 cert41
def cert194 : Cert := .all (fun x => if x = 106 then cert190 else if x = 114 then cert191 else if x = 172 then cert192 else if x = 173 then cert193 else .leaf)
def cert195 : Cert := .leaf
def cert196 : Cert := .pick 172 cert195
def cert197 : Cert := .pick 98 cert70
def cert198 : Cert := .all (fun x => if x = 98 then cert196 else if x = 172 then cert197 else .leaf)
def cert199 : Cert := .pick 173 cert198
def cert200 : Cert := .pick 173 cert97
def cert201 : Cert := .pick 98 cert200
def cert202 : Cert := .leaf
def cert203 : Cert := .pick 172 cert202
def cert204 : Cert := .pick 114 cert203
def cert205 : Cert := .all (fun x => if x = 98 then cert190 else if x = 114 then cert199 else if x = 172 then cert201 else if x = 173 then cert204 else .leaf)
def cert206 : Cert := .pick 173 cert130
def cert207 : Cert := .pick 98 cert206
def cert208 : Cert := .pick 106 cert155
def cert209 : Cert := .all (fun x => if x = 98 then cert191 else if x = 106 then cert199 else if x = 172 then cert207 else if x = 173 then cert208 else .leaf)
def cert210 : Cert := .leaf
def cert211 : Cert := .pick 114 cert210
def cert212 : Cert := .pick 106 cert211
def cert213 : Cert := .all (fun x => if x = 106 then cert200 else if x = 114 then cert206 else if x = 173 then cert212 else .leaf)
def cert214 : Cert := .pick 98 cert213
def cert215 : Cert := .pick 98 cert211
def cert216 : Cert := .all (fun x => if x = 98 then cert41 else if x = 114 then cert155 else if x = 172 then cert215 else .leaf)
def cert217 : Cert := .pick 106 cert216
def cert218 : Cert := .all (fun x => if x = 98 then cert194 else if x = 106 then cert205 else if x = 114 then cert209 else if x = 172 then cert214 else if x = 173 then cert217 else .leaf)
def cert219 : Cert := .pick 134 cert218
def cert220 : Cert := .pick 113 cert219
def cert221 : Cert := .pick 135 cert178
def cert222 : Cert := .pick 134 cert213
def cert223 : Cert := .pick 135 cert175
def cert224 : Cert := .pick 134 cert210
def cert225 : Cert := .all (fun x => if x = 134 then cert223 else if x = 135 then cert224 else .leaf)
def cert226 : Cert := .pick 114 cert225
def cert227 : Cert := .pick 106 cert226
def cert228 : Cert := .all (fun x => if x = 106 then cert114 else if x = 114 then cert159 else if x = 134 then cert221 else if x = 135 then cert222 else if x = 173 then cert227 else .leaf)
def cert229 : Cert := .pick 113 cert228
def cert230 : Cert := .pick 98 cert229
def cert231 : Cert := .pick 172 cert102
def cert232 : Cert := .pick 113 cert175
def cert233 : Cert := .pick 106 cert232
def cert234 : Cert := .all (fun x => if x = 106 then cert231 else if x = 113 then cert126 else if x = 172 then cert233 else .leaf)
def cert235 : Cert := .pick 135 cert234
def cert236 : Cert := .pick 113 cert210
def cert237 : Cert := .pick 106 cert236
def cert238 : Cert := .all (fun x => if x = 106 then cert105 else if x = 113 then cert131 else if x = 172 then cert237 else .leaf)
def cert239 : Cert := .pick 134 cert238
def cert240 : Cert := .pick 113 cert225
def cert241 : Cert := .pick 106 cert240
def cert242 : Cert := .all (fun x => if x = 106 then cert119 else if x = 113 then cert144 else if x = 134 then cert235 else if x = 135 then cert239 else if x = 172 then cert241 else .leaf)
def cert243 : Cert := .pick 114 cert242
def cert244 : Cert := .pick 98 cert243
def cert245 : Cert := .all (fun x => if x = 98 then cert62 else if x = 106 then cert122 else if x = 113 then cert147 else if x = 114 then cert167 else if x = 134 then cert184 else if x = 135 then cert220 else if x = 172 then cert230 else if x = 173 then cert244 else .leaf)
def cert246 : Cert := .pick 107 cert245
def cert247 : Cert := .leaf
def cert248 : Cert := .pick 173 cert247
def cert249 : Cert := .pick 172 cert185
def cert250 : Cert := .all (fun x => if x = 172 then cert248 else if x = 173 then cert249 else .leaf)
def cert251 : Cert := .pick 135 cert250
def cert252 : Cert := .pick 134 cert189
def cert253 : Cert := .leaf
def cert254 : Cert := .pick 173 cert253
def cert255 : Cert := .pick 134 cert254
def cert256 : Cert := .leaf
def cert257 : Cert := .pick 172 cert256
def cert258 : Cert := .pick 134 cert257
def cert259 : Cert := .all (fun x => if x = 134 then cert251 else if x = 135 then cert252 else if x = 172 then cert255 else if x = 173 then cert258 else .leaf)
def cert260 : Cert := .pick 114 cert259
def cert261 : Cert := .leaf
def cert262 : Cert := .pick 173 cert261
def cert263 : Cert := .leaf
def cert264 : Cert := .pick 172 cert263
def cert265 : Cert := .all (fun x => if x = 172 then cert262 else if x = 173 then cert264 else .leaf)
def cert266 : Cert := .pick 134 cert265
def cert267 : Cert := .leaf
def cert268 : Cert := .pick 172 cert267
def cert269 : Cert := .pick 97 cert70
def cert270 : Cert := .all (fun x => if x = 97 then cert268 else if x = 172 then cert269 else .leaf)
def cert271 : Cert := .pick 173 cert270
def cert272 : Cert := .pick 173 cert90
def cert273 : Cert := .pick 97 cert272
def cert274 : Cert := .leaf
def cert275 : Cert := .pick 172 cert274
def cert276 : Cert := .pick 134 cert275
def cert277 : Cert := .all (fun x => if x = 97 then cert266 else if x = 134 then cert271 else if x = 172 then cert273 else if x = 173 then cert276 else .leaf)
def cert278 : Cert := .pick 135 cert277
def cert279 : Cert := .leaf
def cert280 : Cert := .pick 173 cert279
def cert281 : Cert := .leaf
def cert282 : Cert := .pick 172 cert281
def cert283 : Cert := .all (fun x => if x = 97 then cert250 else if x = 172 then cert280 else if x = 173 then cert282 else .leaf)
def cert284 : Cert := .pick 135 cert283
def cert285 : Cert := .pick 114 cert284
def cert286 : Cert := .pick 173 cert281
def cert287 : Cert := .leaf
def cert288 : Cert := .pick 172 cert287
def cert289 : Cert := .all (fun x => if x = 97 then cert189 else if x = 172 then cert286 else if x = 173 then cert288 else .leaf)
def cert290 : Cert := .pick 134 cert289
def cert291 : Cert := .pick 114 cert290
def cert292 : Cert := .pick 135 cert247
def cert293 : Cert := .pick 134 cert185
def cert294 : Cert := .all (fun x => if x = 134 then cert292 else if x = 135 then cert293 else .leaf)
def cert295 : Cert := .pick 135 cert279
def cert296 : Cert := .pick 134 cert281
def cert297 : Cert := .all (fun x => if x = 97 then cert294 else if x = 134 then cert295 else if x = 135 then cert296 else .leaf)
def cert298 : Cert := .pick 173 cert297
def cert299 : Cert := .pick 114 cert298
def cert300 : Cert := .pick 135 cert185
def cert301 : Cert := .pick 134 cert187
def cert302 : Cert := .all (fun x => if x = 134 then cert300 else if x = 135 then cert301 else .leaf)
def cert303 : Cert := .pick 135 cert281
def cert304 : Cert := .pick 134 cert287
def cert305 : Cert := .all (fun x => if x = 97 then cert302 else if x = 134 then cert303 else if x = 135 then cert304 else .leaf)
def cert306 : Cert := .pick 172 cert305
def cert307 : Cert := .pick 114 cert306
def cert308 : Cert := .all (fun x => if x = 97 then cert260 else if x = 114 then cert278 else if x = 134 then cert285 else if x = 135 then cert291 else if x = 172 then cert299 else if x = 173 then cert307 else .leaf)
def cert309 : Cert := .pick 113 cert308
def cert310 : Cert := .pick 106 cert17
def cert311 : Cert := .pick 97 cert93
def cert312 : Cert := .pick 97 cert150
def cert313 : Cert := .leaf
def cert314 : Cert := .pick 173 cert313
def cert315 : Cert := .leaf
def cert316 : Cert := .pick 172 cert315
def cert317 : Cert := .all (fun x => if x = 97 then cert9 else if x = 172 then cert314 else if x = 173 then cert316 else .leaf)
def cert318 : Cert := .pick 134 cert317
def cert319 : Cert := .pick 106 cert318
def cert320 : Cert := .pick 97 cert159
def cert321 : Cert := .pick 135 cert313
def cert322 : Cert := .pick 134 cert315
def cert323 : Cert := .all (fun x => if x = 97 then cert47 else if x = 134 then cert321 else if x = 135 then cert322 else .leaf)
def cert324 : Cert := .pick 172 cert323
def cert325 : Cert := .pick 106 cert324
def cert326 : Cert := .all (fun x => if x = 97 then cert310 else if x = 106 then cert311 else if x = 134 then cert312 else if x = 135 then cert319 else if x = 172 then cert320 else if x = 173 then cert325 else .leaf)
def cert327 : Cert := .pick 114 cert326
def cert328 : Cert := .pick 135 cert317
def cert329 : Cert := .pick 106 cert328
def cert330 : Cert := .pick 173 cert315
def cert331 : Cert := .leaf
def cert332 : Cert := .pick 172 cert331
def cert333 : Cert := .all (fun x => if x = 97 then cert23 else if x = 172 then cert330 else if x = 173 then cert332 else .leaf)
def cert334 : Cert := .pick 134 cert333
def cert335 : Cert := .pick 106 cert334
def cert336 : Cert := .pick 173 cert323
def cert337 : Cert := .pick 106 cert336
def cert338 : Cert := .pick 135 cert315
def cert339 : Cert := .pick 134 cert331
def cert340 : Cert := .all (fun x => if x = 97 then cert55 else if x = 134 then cert338 else if x = 135 then cert339 else .leaf)
def cert341 : Cert := .pick 172 cert340
def cert342 : Cert := .pick 106 cert341
def cert343 : Cert := .all (fun x => if x = 97 then cert148 else if x = 106 then cert278 else if x = 134 then cert329 else if x = 135 then cert335 else if x = 172 then cert337 else if x = 173 then cert342 else .leaf)
def cert344 : Cert := .pick 113 cert343
def cert345 : Cert := .pick 114 cert250
def cert346 : Cert := .pick 106 cert9
def cert347 : Cert := .pick 106 cert33
def cert348 : Cert := .pick 106 cert35
def cert349 : Cert := .all (fun x => if x = 106 then cert345 else if x = 114 then cert346 else if x = 172 then cert347 else if x = 173 then cert348 else .leaf)
def cert350 : Cert := .pick 97 cert200
def cert351 : Cert := .pick 114 cert282
def cert352 : Cert := .all (fun x => if x = 97 then cert345 else if x = 114 then cert271 else if x = 172 then cert350 else if x = 173 then cert351 else .leaf)
def cert353 : Cert := .pick 97 cert206
def cert354 : Cert := .pick 106 cert316
def cert355 : Cert := .all (fun x => if x = 97 then cert346 else if x = 106 then cert271 else if x = 172 then cert353 else if x = 173 then cert354 else .leaf)
def cert356 : Cert := .pick 97 cert213
def cert357 : Cert := .pick 97 cert211
def cert358 : Cert := .all (fun x => if x = 97 then cert35 else if x = 114 then cert316 else if x = 172 then cert357 else .leaf)
def cert359 : Cert := .pick 106 cert358
def cert360 : Cert := .all (fun x => if x = 97 then cert349 else if x = 106 then cert352 else if x = 114 then cert355 else if x = 172 then cert356 else if x = 173 then cert359 else .leaf)
def cert361 : Cert := .pick 135 cert360
def cert362 : Cert := .pick 113 cert361
def cert363 : Cert := .pick 113 cert189
def cert364 : Cert := .leaf
def cert365 : Cert := .pick 173 cert364
def cert366 : Cert := .pick 106 cert365
def cert367 : Cert := .leaf
def cert368 : Cert := .pick 172 cert367
def cert369 : Cert := .pick 106 cert368
def cert370 : Cert := .all (fun x => if x = 106 then cert363 else if x = 113 then cert346 else if x = 172 then cert366 else if x = 173 then cert369 else .leaf)
def cert371 : Cert := .pick 173 cert104
def cert372 : Cert := .pick 97 cert371
def cert373 : Cert := .pick 113 cert288
def cert374 : Cert := .all (fun x => if x = 97 then cert363 else if x = 113 then cert271 else if x = 172 then cert372 else if x = 173 then cert373 else .leaf)
def cert375 : Cert := .leaf
def cert376 : Cert := .pick 113 cert375
def cert377 : Cert := .pick 106 cert376
def cert378 : Cert := .all (fun x => if x = 106 then cert371 else if x = 113 then cert206 else if x = 173 then cert377 else .leaf)
def cert379 : Cert := .pick 97 cert378
def cert380 : Cert := .pick 97 cert376
def cert381 : Cert := .all (fun x => if x = 97 then cert368 else if x = 113 then cert316 else if x = 172 then cert380 else .leaf)
def cert382 : Cert := .pick 106 cert381
def cert383 : Cert := .all (fun x => if x = 97 then cert370 else if x = 106 then cert374 else if x = 113 then cert355 else if x = 172 then cert379 else if x = 173 then cert382 else .leaf)
def cert384 : Cert := .pick 134 cert383
def cert385 : Cert := .pick 114 cert384
def cert386 : Cert := .pick 173 cert118
def cert387 : Cert := .all (fun x => if x = 106 then cert103 else if x = 113 then cert129 else if x = 173 then cert237 else .leaf)
def cert388 : Cert := .pick 135 cert387
def cert389 : Cert := .pick 134 cert378
def cert390 : Cert := .pick 135 cert210
def cert391 : Cert := .pick 134 cert375
def cert392 : Cert := .all (fun x => if x = 134 then cert390 else if x = 135 then cert391 else .leaf)
def cert393 : Cert := .pick 113 cert392
def cert394 : Cert := .pick 106 cert393
def cert395 : Cert := .all (fun x => if x = 106 then cert386 else if x = 113 then cert159 else if x = 134 then cert388 else if x = 135 then cert389 else if x = 173 then cert394 else .leaf)
def cert396 : Cert := .pick 114 cert395
def cert397 : Cert := .pick 97 cert396
def cert398 : Cert := .pick 135 cert358
def cert399 : Cert := .pick 114 cert375
def cert400 : Cert := .pick 97 cert399
def cert401 : Cert := .all (fun x => if x = 97 then cert41 else if x = 114 then cert332 else if x = 172 then cert400 else .leaf)
def cert402 : Cert := .pick 134 cert401
def cert403 : Cert := .pick 114 cert392
def cert404 : Cert := .pick 97 cert403
def cert405 : Cert := .all (fun x => if x = 97 then cert59 else if x = 114 then cert341 else if x = 134 then cert398 else if x = 135 then cert402 else if x = 172 then cert404 else .leaf)
def cert406 : Cert := .pick 113 cert405
def cert407 : Cert := .pick 106 cert406
def cert408 : Cert := .all (fun x => if x = 97 then cert62 else if x = 106 then cert309 else if x = 113 then cert327 else if x = 114 then cert344 else if x = 134 then cert362 else if x = 135 then cert385 else if x = 172 then cert397 else if x = 173 then cert407 else .leaf)
def cert409 : Cert := .pick 107 cert408
def cert410 : Cert := .pick 135 cert23
def cert411 : Cert := .pick 173 cert21
def cert412 : Cert := .leaf
def cert413 : Cert := .pick 172 cert412
def cert414 : Cert := .all (fun x => if x = 172 then cert411 else if x = 173 then cert413 else .leaf)
def cert415 : Cert := .pick 134 cert414
def cert416 : Cert := .pick 173 cert27
def cert417 : Cert := .pick 134 cert416
def cert418 : Cert := .leaf
def cert419 : Cert := .pick 172 cert418
def cert420 : Cert := .pick 134 cert419
def cert421 : Cert := .all (fun x => if x = 134 then cert410 else if x = 135 then cert415 else if x = 172 then cert417 else if x = 173 then cert420 else .leaf)
def cert422 : Cert := .pick 113 cert421
def cert423 : Cert := .pick 107 cert80
def cert424 : Cert := .leaf
def cert425 : Cert := .pick 173 cert424
def cert426 : Cert := .all (fun x => if x = 113 then cert67 else if x = 172 then cert425 else if x = 173 then cert231 else .leaf)
def cert427 : Cert := .pick 135 cert426
def cert428 : Cert := .pick 107 cert427
def cert429 : Cert := .pick 107 cert107
def cert430 : Cert := .pick 135 cert424
def cert431 : Cert := .pick 134 cert102
def cert432 : Cert := .all (fun x => if x = 113 then cert136 else if x = 134 then cert430 else if x = 135 then cert431 else .leaf)
def cert433 : Cert := .pick 173 cert432
def cert434 : Cert := .pick 107 cert433
def cert435 : Cert := .pick 107 cert119
def cert436 : Cert := .all (fun x => if x = 107 then cert422 else if x = 113 then cert423 else if x = 134 then cert428 else if x = 135 then cert429 else if x = 172 then cert434 else if x = 173 then cert435 else .leaf)
def cert437 : Cert := .pick 98 cert436
def cert438 : Cert := .pick 135 cert414
def cert439 : Cert := .pick 173 cert412
def cert440 : Cert := .leaf
def cert441 : Cert := .pick 172 cert440
def cert442 : Cert := .all (fun x => if x = 172 then cert439 else if x = 173 then cert441 else .leaf)
def cert443 : Cert := .pick 134 cert442
def cert444 : Cert := .pick 173 cert418
def cert445 : Cert := .pick 134 cert444
def cert446 : Cert := .leaf
def cert447 : Cert := .pick 172 cert446
def cert448 : Cert := .pick 134 cert447
def cert449 : Cert := .all (fun x => if x = 134 then cert438 else if x = 135 then cert443 else if x = 172 then cert445 else if x = 173 then cert448 else .leaf)
def cert450 : Cert := .pick 113 cert449
def cert451 : Cert := .pick 107 cert93
def cert452 : Cert := .pick 135 cert106
def cert453 : Cert := .pick 107 cert452
def cert454 : Cert := .leaf
def cert455 : Cert := .pick 173 cert454
def cert456 : Cert := .leaf
def cert457 : Cert := .pick 172 cert456
def cert458 : Cert := .all (fun x => if x = 107 then cert442 else if x = 172 then cert455 else if x = 173 then cert457 else .leaf)
def cert459 : Cert := .pick 134 cert458
def cert460 : Cert := .pick 113 cert459
def cert461 : Cert := .pick 107 cert386
def cert462 : Cert := .pick 135 cert412
def cert463 : Cert := .pick 134 cert440
def cert464 : Cert := .all (fun x => if x = 134 then cert462 else if x = 135 then cert463 else .leaf)
def cert465 : Cert := .pick 135 cert454
def cert466 : Cert := .pick 134 cert456
def cert467 : Cert := .all (fun x => if x = 107 then cert464 else if x = 134 then cert465 else if x = 135 then cert466 else .leaf)
def cert468 : Cert := .pick 172 cert467
def cert469 : Cert := .pick 113 cert468
def cert470 : Cert := .all (fun x => if x = 107 then cert450 else if x = 113 then cert451 else if x = 134 then cert453 else if x = 135 then cert460 else if x = 172 then cert461 else if x = 173 then cert469 else .leaf)
def cert471 : Cert := .pick 97 cert470
def cert472 : Cert := .pick 173 cert154
def cert473 : Cert := .leaf
def cert474 : Cert := .pick 172 cert473
def cert475 : Cert := .all (fun x => if x = 98 then cert414 else if x = 172 then cert472 else if x = 173 then cert474 else .leaf)
def cert476 : Cert := .pick 135 cert475
def cert477 : Cert := .pick 173 cert473
def cert478 : Cert := .leaf
def cert479 : Cert := .pick 172 cert478
def cert480 : Cert := .all (fun x => if x = 98 then cert442 else if x = 172 then cert477 else if x = 173 then cert479 else .leaf)
def cert481 : Cert := .pick 134 cert480
def cert482 : Cert := .leaf
def cert483 : Cert := .pick 135 cert482
def cert484 : Cert := .pick 98 cert483
def cert485 : Cert := .all (fun x => if x = 98 then cert444 else if x = 135 then cert477 else if x = 173 then cert484 else .leaf)
def cert486 : Cert := .pick 134 cert485
def cert487 : Cert := .all (fun x => if x = 98 then cert447 else if x = 135 then cert479 else if x = 172 then cert484 else .leaf)
def cert488 : Cert := .pick 134 cert487
def cert489 : Cert := .all (fun x => if x = 98 then cert449 else if x = 134 then cert476 else if x = 135 then cert481 else if x = 172 then cert486 else if x = 173 then cert488 else .leaf)
def cert490 : Cert := .pick 113 cert489
def cert491 : Cert := .pick 97 cert490
def cert492 : Cert := .leaf
def cert493 : Cert := .pick 173 cert492
def cert494 : Cert := .leaf
def cert495 : Cert := .pick 172 cert494
def cert496 : Cert := .all (fun x => if x = 97 then cert67 else if x = 172 then cert493 else if x = 173 then cert495 else .leaf)
def cert497 : Cert := .pick 135 cert496
def cert498 : Cert := .pick 173 cert494
def cert499 : Cert := .leaf
def cert500 : Cert := .pick 172 cert499
def cert501 : Cert := .all (fun x => if x = 97 then cert72 else if x = 172 then cert498 else if x = 173 then cert500 else .leaf)
def cert502 : Cert := .pick 134 cert501
def cert503 : Cert := .leaf
def cert504 : Cert := .pick 135 cert503
def cert505 : Cert := .pick 97 cert504
def cert506 : Cert := .all (fun x => if x = 97 then cert75 else if x = 135 then cert498 else if x = 173 then cert505 else .leaf)
def cert507 : Cert := .pick 134 cert506
def cert508 : Cert := .all (fun x => if x = 97 then cert78 else if x = 135 then cert500 else if x = 172 then cert505 else .leaf)
def cert509 : Cert := .pick 134 cert508
def cert510 : Cert := .all (fun x => if x = 97 then cert80 else if x = 134 then cert497 else if x = 135 then cert502 else if x = 172 then cert507 else if x = 173 then cert509 else .leaf)
def cert511 : Cert := .pick 107 cert510
def cert512 : Cert := .pick 98 cert511
def cert513 : Cert := .pick 113 cert414
def cert514 : Cert := .pick 107 cert72
def cert515 : Cert := .pick 107 cert103
def cert516 : Cert := .pick 107 cert105
def cert517 : Cert := .all (fun x => if x = 107 then cert513 else if x = 113 then cert514 else if x = 172 then cert515 else if x = 173 then cert516 else .leaf)
def cert518 : Cert := .pick 113 cert475
def cert519 : Cert := .leaf
def cert520 : Cert := .pick 173 cert519
def cert521 : Cert := .leaf
def cert522 : Cert := .pick 172 cert521
def cert523 : Cert := .all (fun x => if x = 98 then cert72 else if x = 172 then cert520 else if x = 173 then cert522 else .leaf)
def cert524 : Cert := .pick 107 cert523
def cert525 : Cert := .leaf
def cert526 : Cert := .pick 113 cert525
def cert527 : Cert := .pick 98 cert526
def cert528 : Cert := .all (fun x => if x = 98 then cert103 else if x = 113 then cert520 else if x = 173 then cert527 else .leaf)
def cert529 : Cert := .pick 107 cert528
def cert530 : Cert := .all (fun x => if x = 98 then cert105 else if x = 113 then cert522 else if x = 172 then cert527 else .leaf)
def cert531 : Cert := .pick 107 cert530
def cert532 : Cert := .all (fun x => if x = 98 then cert517 else if x = 107 then cert518 else if x = 113 then cert524 else if x = 172 then cert529 else if x = 173 then cert531 else .leaf)
def cert533 : Cert := .pick 135 cert532
def cert534 : Cert := .pick 97 cert533
def cert535 : Cert := .pick 173 cert331
def cert536 : Cert := .leaf
def cert537 : Cert := .pick 172 cert536
def cert538 : Cert := .all (fun x => if x = 97 then cert414 else if x = 172 then cert535 else if x = 173 then cert537 else .leaf)
def cert539 : Cert := .pick 113 cert538
def cert540 : Cert := .pick 107 cert501
def cert541 : Cert := .pick 113 cert83
def cert542 : Cert := .pick 97 cert541
def cert543 : Cert := .all (fun x => if x = 97 then cert103 else if x = 113 then cert498 else if x = 173 then cert542 else .leaf)
def cert544 : Cert := .pick 107 cert543
def cert545 : Cert := .all (fun x => if x = 97 then cert105 else if x = 113 then cert500 else if x = 172 then cert542 else .leaf)
def cert546 : Cert := .pick 107 cert545
def cert547 : Cert := .all (fun x => if x = 97 then cert517 else if x = 107 then cert539 else if x = 113 then cert540 else if x = 172 then cert544 else if x = 173 then cert546 else .leaf)
def cert548 : Cert := .pick 134 cert547
def cert549 : Cert := .pick 98 cert548
def cert550 : Cert := .pick 173 cert521
def cert551 : Cert := .pick 98 cert504
def cert552 : Cert := .all (fun x => if x = 98 then cert88 else if x = 135 then cert550 else if x = 173 then cert551 else .leaf)
def cert553 : Cert := .pick 134 cert552
def cert554 : Cert := .pick 135 cert528
def cert555 : Cert := .pick 98 cert541
def cert556 : Cert := .all (fun x => if x = 98 then cert371 else if x = 113 then cert550 else if x = 173 then cert555 else .leaf)
def cert557 : Cert := .pick 134 cert556
def cert558 : Cert := .pick 135 cert525
def cert559 : Cert := .pick 134 cert83
def cert560 : Cert := .all (fun x => if x = 134 then cert558 else if x = 135 then cert559 else .leaf)
def cert561 : Cert := .pick 113 cert560
def cert562 : Cert := .pick 98 cert561
def cert563 : Cert := .all (fun x => if x = 98 then cert386 else if x = 113 then cert553 else if x = 134 then cert554 else if x = 135 then cert557 else if x = 173 then cert562 else .leaf)
def cert564 : Cert := .pick 107 cert563
def cert565 : Cert := .pick 97 cert564
def cert566 : Cert := .pick 172 cert454
def cert567 : Cert := .pick 107 cert525
def cert568 : Cert := .pick 98 cert567
def cert569 : Cert := .all (fun x => if x = 98 then cert566 else if x = 107 then cert474 else if x = 172 then cert568 else .leaf)
def cert570 : Cert := .pick 135 cert569
def cert571 : Cert := .pick 107 cert83
def cert572 : Cert := .pick 98 cert571
def cert573 : Cert := .all (fun x => if x = 98 then cert457 else if x = 107 then cert479 else if x = 172 then cert572 else .leaf)
def cert574 : Cert := .pick 134 cert573
def cert575 : Cert := .pick 107 cert560
def cert576 : Cert := .pick 98 cert575
def cert577 : Cert := .all (fun x => if x = 98 then cert468 else if x = 107 then cert488 else if x = 134 then cert570 else if x = 135 then cert574 else if x = 172 then cert576 else .leaf)
def cert578 : Cert := .pick 113 cert577
def cert579 : Cert := .pick 97 cert578
def cert580 : Cert := .all (fun x => if x = 97 then cert437 else if x = 98 then cert471 else if x = 107 then cert491 else if x = 113 then cert512 else if x = 134 then cert534 else if x = 135 then cert549 else if x = 172 then cert565 else if x = 173 then cert579 else .leaf)
def cert581 : Cert := .pick 114 cert580
def cert582 : Cert := .pick 106 cert93
def cert583 : Cert := .pick 106 cert452
def cert584 : Cert := .leaf
def cert585 : Cert := .pick 173 cert584
def cert586 : Cert := .leaf
def cert587 : Cert := .pick 172 cert586
def cert588 : Cert := .all (fun x => if x = 106 then cert414 else if x = 172 then cert585 else if x = 173 then cert587 else .leaf)
def cert589 : Cert := .pick 134 cert588
def cert590 : Cert := .pick 113 cert589
def cert591 : Cert := .pick 106 cert386
def cert592 : Cert := .pick 135 cert21
def cert593 : Cert := .pick 134 cert412
def cert594 : Cert := .all (fun x => if x = 134 then cert592 else if x = 135 then cert593 else .leaf)
def cert595 : Cert := .pick 135 cert584
def cert596 : Cert := .pick 134 cert586
def cert597 : Cert := .all (fun x => if x = 106 then cert594 else if x = 134 then cert595 else if x = 135 then cert596 else .leaf)
def cert598 : Cert := .pick 172 cert597
def cert599 : Cert := .pick 113 cert598
def cert600 : Cert := .all (fun x => if x = 106 then cert422 else if x = 113 then cert582 else if x = 134 then cert583 else if x = 135 then cert590 else if x = 172 then cert591 else if x = 173 then cert599 else .leaf)
def cert601 : Cert := .pick 98 cert600
def cert602 : Cert := .leaf
def cert603 : Cert := .pick 173 cert602
def cert604 : Cert := .leaf
def cert605 : Cert := .pick 172 cert604
def cert606 : Cert := .all (fun x => if x = 172 then cert603 else if x = 173 then cert605 else .leaf)
def cert607 : Cert := .pick 134 cert606
def cert608 : Cert := .pick 172 cert482
def cert609 : Cert := .pick 106 cert70
def cert610 : Cert := .all (fun x => if x = 106 then cert608 else if x = 172 then cert609 else .leaf)
def cert611 : Cert := .pick 173 cert610
def cert612 : Cert := .pick 106 cert272
def cert613 : Cert := .leaf
def cert614 : Cert := .pick 172 cert613
def cert615 : Cert := .pick 134 cert614
def cert616 : Cert := .all (fun x => if x = 106 then cert607 else if x = 134 then cert611 else if x = 172 then cert612 else if x = 173 then cert615 else .leaf)
def cert617 : Cert := .pick 135 cert616
def cert618 : Cert := .pick 135 cert588
def cert619 : Cert := .pick 113 cert618
def cert620 : Cert := .pick 173 cert586
def cert621 : Cert := .leaf
def cert622 : Cert := .pick 172 cert621
def cert623 : Cert := .all (fun x => if x = 106 then cert442 else if x = 172 then cert620 else if x = 173 then cert622 else .leaf)
def cert624 : Cert := .pick 134 cert623
def cert625 : Cert := .pick 113 cert624
def cert626 : Cert := .pick 173 cert597
def cert627 : Cert := .pick 113 cert626
def cert628 : Cert := .pick 135 cert586
def cert629 : Cert := .pick 134 cert621
def cert630 : Cert := .all (fun x => if x = 106 then cert464 else if x = 134 then cert628 else if x = 135 then cert629 else .leaf)
def cert631 : Cert := .pick 172 cert630
def cert632 : Cert := .pick 113 cert631
def cert633 : Cert := .all (fun x => if x = 106 then cert450 else if x = 113 then cert617 else if x = 134 then cert619 else if x = 135 then cert625 else if x = 172 then cert627 else if x = 173 then cert632 else .leaf)
def cert634 : Cert := .pick 97 cert633
def cert635 : Cert := .leaf
def cert636 : Cert := .pick 173 cert635
def cert637 : Cert := .pick 172 cert602
def cert638 : Cert := .all (fun x => if x = 172 then cert636 else if x = 173 then cert637 else .leaf)
def cert639 : Cert := .pick 134 cert638
def cert640 : Cert := .pick 106 cert72
def cert641 : Cert := .leaf
def cert642 : Cert := .pick 173 cert641
def cert643 : Cert := .pick 106 cert642
def cert644 : Cert := .pick 106 cert91
def cert645 : Cert := .all (fun x => if x = 106 then cert639 else if x = 134 then cert640 else if x = 172 then cert643 else if x = 173 then cert644 else .leaf)
def cert646 : Cert := .pick 98 cert645
def cert647 : Cert := .pick 97 cert616
def cert648 : Cert := .pick 98 cert638
def cert649 : Cert := .pick 97 cert606
def cert650 : Cert := .leaf
def cert651 : Cert := .pick 173 cert650
def cert652 : Cert := .pick 97 cert651
def cert653 : Cert := .leaf
def cert654 : Cert := .pick 172 cert653
def cert655 : Cert := .pick 97 cert654
def cert656 : Cert := .all (fun x => if x = 97 then cert648 else if x = 98 then cert649 else if x = 172 then cert652 else if x = 173 then cert655 else .leaf)
def cert657 : Cert := .pick 134 cert656
def cert658 : Cert := .pick 106 cert501
def cert659 : Cert := .pick 98 cert658
def cert660 : Cert := .leaf
def cert661 : Cert := .pick 134 cert660
def cert662 : Cert := .pick 98 cert661
def cert663 : Cert := .all (fun x => if x = 98 then cert272 else if x = 134 then cert550 else if x = 173 then cert662 else .leaf)
def cert664 : Cert := .pick 106 cert663
def cert665 : Cert := .pick 97 cert664
def cert666 : Cert := .pick 97 cert661
def cert667 : Cert := .all (fun x => if x = 97 then cert91 else if x = 134 then cert500 else if x = 172 then cert666 else .leaf)
def cert668 : Cert := .pick 106 cert667
def cert669 : Cert := .pick 98 cert668
def cert670 : Cert := .all (fun x => if x = 97 then cert646 else if x = 98 then cert647 else if x = 106 then cert657 else if x = 134 then cert659 else if x = 172 then cert665 else if x = 173 then cert669 else .leaf)
def cert671 : Cert := .pick 135 cert670
def cert672 : Cert := .pick 98 cert72
def cert673 : Cert := .pick 98 cert103
def cert674 : Cert := .pick 98 cert105
def cert675 : Cert := .all (fun x => if x = 98 then cert363 else if x = 113 then cert672 else if x = 172 then cert673 else if x = 173 then cert674 else .leaf)
def cert676 : Cert := .pick 97 cert550
def cert677 : Cert := .pick 98 cert500
def cert678 : Cert := .all (fun x => if x = 97 then cert672 else if x = 98 then cert271 else if x = 172 then cert676 else if x = 173 then cert677 else .leaf)
def cert679 : Cert := .pick 97 cert556
def cert680 : Cert := .pick 98 cert545
def cert681 : Cert := .all (fun x => if x = 97 then cert675 else if x = 98 then cert374 else if x = 113 then cert678 else if x = 172 then cert679 else if x = 173 then cert680 else .leaf)
def cert682 : Cert := .pick 135 cert681
def cert683 : Cert := .pick 106 cert682
def cert684 : Cert := .pick 173 cert187
def cert685 : Cert := .leaf
def cert686 : Cert := .pick 172 cert685
def cert687 : Cert := .all (fun x => if x = 172 then cert684 else if x = 173 then cert686 else .leaf)
def cert688 : Cert := .pick 106 cert687
def cert689 : Cert := .pick 98 cert414
def cert690 : Cert := .pick 98 cert585
def cert691 : Cert := .pick 98 cert587
def cert692 : Cert := .all (fun x => if x = 98 then cert688 else if x = 106 then cert689 else if x = 172 then cert690 else if x = 173 then cert691 else .leaf)
def cert693 : Cert := .pick 97 cert442
def cert694 : Cert := .pick 97 cert620
def cert695 : Cert := .pick 97 cert622
def cert696 : Cert := .all (fun x => if x = 97 then cert688 else if x = 106 then cert693 else if x = 172 then cert694 else if x = 173 then cert695 else .leaf)
def cert697 : Cert := .pick 97 cert477
def cert698 : Cert := .pick 97 cert479
def cert699 : Cert := .all (fun x => if x = 97 then cert689 else if x = 98 then cert693 else if x = 172 then cert697 else if x = 173 then cert698 else .leaf)
def cert700 : Cert := .leaf
def cert701 : Cert := .pick 106 cert700
def cert702 : Cert := .pick 98 cert701
def cert703 : Cert := .all (fun x => if x = 98 then cert620 else if x = 106 then cert477 else if x = 173 then cert702 else .leaf)
def cert704 : Cert := .pick 97 cert703
def cert705 : Cert := .all (fun x => if x = 98 then cert622 else if x = 106 then cert479 else if x = 172 then cert702 else .leaf)
def cert706 : Cert := .pick 97 cert705
def cert707 : Cert := .all (fun x => if x = 97 then cert692 else if x = 98 then cert696 else if x = 106 then cert699 else if x = 172 then cert704 else if x = 173 then cert706 else .leaf)
def cert708 : Cert := .pick 134 cert707
def cert709 : Cert := .pick 113 cert708
def cert710 : Cert := .pick 106 cert83
def cert711 : Cert := .pick 98 cert710
def cert712 : Cert := .all (fun x => if x = 98 then cert585 else if x = 106 then cert472 else if x = 173 then cert711 else .leaf)
def cert713 : Cert := .pick 135 cert712
def cert714 : Cert := .pick 134 cert703
def cert715 : Cert := .pick 135 cert83
def cert716 : Cert := .pick 134 cert700
def cert717 : Cert := .all (fun x => if x = 134 then cert715 else if x = 135 then cert716 else .leaf)
def cert718 : Cert := .pick 106 cert717
def cert719 : Cert := .pick 98 cert718
def cert720 : Cert := .all (fun x => if x = 98 then cert626 else if x = 106 then cert486 else if x = 134 then cert713 else if x = 135 then cert714 else if x = 173 then cert719 else .leaf)
def cert721 : Cert := .pick 113 cert720
def cert722 : Cert := .pick 97 cert721
def cert723 : Cert := .all (fun x => if x = 98 then cert587 else if x = 106 then cert474 else if x = 172 then cert711 else .leaf)
def cert724 : Cert := .pick 135 cert723
def cert725 : Cert := .pick 134 cert705
def cert726 : Cert := .all (fun x => if x = 98 then cert631 else if x = 106 then cert488 else if x = 134 then cert724 else if x = 135 then cert725 else if x = 172 then cert719 else .leaf)
def cert727 : Cert := .pick 113 cert726
def cert728 : Cert := .pick 97 cert727
def cert729 : Cert := .all (fun x => if x = 97 then cert601 else if x = 98 then cert634 else if x = 106 then cert491 else if x = 113 then cert671 else if x = 134 then cert683 else if x = 135 then cert709 else if x = 172 then cert722 else if x = 173 then cert728 else .leaf)
def cert730 : Cert := .pick 114 cert729
def cert731 : Cert := .pick 98 cert80
def cert732 : Cert := .pick 98 cert128
def cert733 : Cert := .pick 98 cert133
def cert734 : Cert := .pick 98 cert140
def cert735 : Cert := .pick 98 cert144
def cert736 : Cert := .all (fun x => if x = 98 then cert310 else if x = 106 then cert731 else if x = 134 then cert732 else if x = 135 then cert733 else if x = 172 then cert734 else if x = 173 then cert735 else .leaf)
def cert737 : Cert := .pick 135 cert523
def cert738 : Cert := .pick 97 cert737
def cert739 : Cert := .pick 98 cert502
def cert740 : Cert := .pick 97 cert553
def cert741 : Cert := .pick 134 cert503
def cert742 : Cert := .pick 98 cert741
def cert743 : Cert := .all (fun x => if x = 98 then cert91 else if x = 134 then cert522 else if x = 172 then cert742 else .leaf)
def cert744 : Cert := .pick 135 cert743
def cert745 : Cert := .pick 97 cert744
def cert746 : Cert := .all (fun x => if x = 97 then cert731 else if x = 98 then cert311 else if x = 134 then cert738 else if x = 135 then cert739 else if x = 172 then cert740 else if x = 173 then cert745 else .leaf)
def cert747 : Cert := .pick 106 cert4
def cert748 : Cert := .pick 98 cert67
def cert749 : Cert := .pick 98 cert124
def cert750 : Cert := .pick 98 cert126
def cert751 : Cert := .all (fun x => if x = 98 then cert747 else if x = 106 then cert748 else if x = 172 then cert749 else if x = 173 then cert750 else .leaf)
def cert752 : Cert := .pick 97 cert72
def cert753 : Cert := .pick 97 cert129
def cert754 : Cert := .pick 97 cert131
def cert755 : Cert := .all (fun x => if x = 97 then cert747 else if x = 106 then cert752 else if x = 172 then cert753 else if x = 173 then cert754 else .leaf)
def cert756 : Cert := .pick 97 cert520
def cert757 : Cert := .pick 97 cert522
def cert758 : Cert := .all (fun x => if x = 97 then cert748 else if x = 98 then cert752 else if x = 172 then cert756 else if x = 173 then cert757 else .leaf)
def cert759 : Cert := .leaf
def cert760 : Cert := .pick 106 cert759
def cert761 : Cert := .pick 98 cert760
def cert762 : Cert := .all (fun x => if x = 98 then cert129 else if x = 106 then cert520 else if x = 173 then cert761 else .leaf)
def cert763 : Cert := .pick 97 cert762
def cert764 : Cert := .all (fun x => if x = 98 then cert131 else if x = 106 then cert522 else if x = 172 then cert761 else .leaf)
def cert765 : Cert := .pick 97 cert764
def cert766 : Cert := .all (fun x => if x = 97 then cert751 else if x = 98 then cert755 else if x = 106 then cert758 else if x = 172 then cert763 else if x = 173 then cert765 else .leaf)
def cert767 : Cert := .pick 135 cert766
def cert768 : Cert := .pick 98 cert129
def cert769 : Cert := .pick 98 cert131
def cert770 : Cert := .all (fun x => if x = 98 then cert346 else if x = 106 then cert672 else if x = 172 then cert768 else if x = 173 then cert769 else .leaf)
def cert771 : Cert := .leaf
def cert772 : Cert := .pick 106 cert771
def cert773 : Cert := .pick 98 cert772
def cert774 : Cert := .all (fun x => if x = 98 then cert206 else if x = 106 then cert550 else if x = 173 then cert773 else .leaf)
def cert775 : Cert := .pick 97 cert774
def cert776 : Cert := .pick 97 cert772
def cert777 : Cert := .all (fun x => if x = 97 then cert131 else if x = 106 then cert500 else if x = 172 then cert776 else .leaf)
def cert778 : Cert := .pick 98 cert777
def cert779 : Cert := .all (fun x => if x = 97 then cert770 else if x = 98 then cert355 else if x = 106 then cert678 else if x = 172 then cert775 else if x = 173 then cert778 else .leaf)
def cert780 : Cert := .pick 134 cert779
def cert781 : Cert := .pick 135 cert762
def cert782 : Cert := .pick 134 cert774
def cert783 : Cert := .pick 135 cert759
def cert784 : Cert := .pick 134 cert771
def cert785 : Cert := .all (fun x => if x = 134 then cert783 else if x = 135 then cert784 else .leaf)
def cert786 : Cert := .pick 106 cert785
def cert787 : Cert := .pick 98 cert786
def cert788 : Cert := .all (fun x => if x = 98 then cert159 else if x = 106 then cert553 else if x = 134 then cert781 else if x = 135 then cert782 else if x = 173 then cert787 else .leaf)
def cert789 : Cert := .pick 97 cert788
def cert790 : Cert := .pick 97 cert760
def cert791 : Cert := .all (fun x => if x = 97 then cert126 else if x = 106 then cert495 else if x = 172 then cert790 else .leaf)
def cert792 : Cert := .pick 135 cert791
def cert793 : Cert := .pick 134 cert777
def cert794 : Cert := .pick 97 cert786
def cert795 : Cert := .all (fun x => if x = 97 then cert144 else if x = 106 then cert509 else if x = 134 then cert792 else if x = 135 then cert793 else if x = 172 then cert794 else .leaf)
def cert796 : Cert := .pick 98 cert795
def cert797 : Cert := .all (fun x => if x = 97 then cert736 else if x = 98 then cert326 else if x = 106 then cert746 else if x = 134 then cert767 else if x = 135 then cert780 else if x = 172 then cert789 else if x = 173 then cert796 else .leaf)
def cert798 : Cert := .pick 114 cert797
def cert799 : Cert := .pick 107 cert798
def cert800 : Cert := .leaf
def cert801 : Cert := .pick 173 cert800
def cert802 : Cert := .leaf
def cert803 : Cert := .pick 172 cert802
def cert804 : Cert := .all (fun x => if x = 172 then cert801 else if x = 173 then cert803 else .leaf)
def cert805 : Cert := .pick 134 cert804
def cert806 : Cert := .pick 113 cert642
def cert807 : Cert := .pick 113 cert91
def cert808 : Cert := .all (fun x => if x = 113 then cert805 else if x = 134 then cert169 else if x = 172 then cert806 else if x = 173 then cert807 else .leaf)
def cert809 : Cert := .pick 107 cert808
def cert810 : Cert := .pick 173 cert802
def cert811 : Cert := .leaf
def cert812 : Cert := .pick 172 cert811
def cert813 : Cert := .all (fun x => if x = 172 then cert810 else if x = 173 then cert812 else .leaf)
def cert814 : Cert := .pick 134 cert813
def cert815 : Cert := .pick 172 cert660
def cert816 : Cert := .pick 113 cert70
def cert817 : Cert := .all (fun x => if x = 113 then cert815 else if x = 172 then cert816 else .leaf)
def cert818 : Cert := .pick 173 cert817
def cert819 : Cert := .pick 113 cert272
def cert820 : Cert := .leaf
def cert821 : Cert := .pick 172 cert820
def cert822 : Cert := .pick 134 cert821
def cert823 : Cert := .all (fun x => if x = 113 then cert814 else if x = 134 then cert818 else if x = 172 then cert819 else if x = 173 then cert822 else .leaf)
def cert824 : Cert := .pick 106 cert823
def cert825 : Cert := .pick 107 cert804
def cert826 : Cert := .pick 106 cert813
def cert827 : Cert := .leaf
def cert828 : Cert := .pick 173 cert827
def cert829 : Cert := .pick 106 cert828
def cert830 : Cert := .leaf
def cert831 : Cert := .pick 172 cert830
def cert832 : Cert := .pick 106 cert831
def cert833 : Cert := .all (fun x => if x = 106 then cert825 else if x = 107 then cert826 else if x = 172 then cert829 else if x = 173 then cert832 else .leaf)
def cert834 : Cert := .pick 134 cert833
def cert835 : Cert := .pick 107 cert174
def cert836 : Cert := .pick 134 cert602
def cert837 : Cert := .pick 107 cert65
def cert838 : Cert := .all (fun x => if x = 107 then cert836 else if x = 134 then cert837 else .leaf)
def cert839 : Cert := .all (fun x => if x = 106 then cert836 else if x = 134 then cert609 else .leaf)
def cert840 : Cert := .all (fun x => if x = 106 then cert837 else if x = 107 then cert609 else .leaf)
def cert841 : Cert := .all (fun x => if x = 106 then cert838 else if x = 107 then cert839 else if x = 134 then cert840 else .leaf)
def cert842 : Cert := .pick 173 cert841
def cert843 : Cert := .pick 113 cert842
def cert844 : Cert := .pick 113 cert604
def cert845 : Cert := .pick 107 cert802
def cert846 : Cert := .all (fun x => if x = 107 then cert844 else if x = 113 then cert845 else .leaf)
def cert847 : Cert := .pick 106 cert811
def cert848 : Cert := .all (fun x => if x = 106 then cert844 else if x = 113 then cert847 else .leaf)
def cert849 : Cert := .all (fun x => if x = 106 then cert845 else if x = 107 then cert847 else .leaf)
def cert850 : Cert := .all (fun x => if x = 106 then cert846 else if x = 107 then cert848 else if x = 113 then cert849 else .leaf)
def cert851 : Cert := .pick 172 cert850
def cert852 : Cert := .pick 134 cert851
def cert853 : Cert := .all (fun x => if x = 106 then cert809 else if x = 107 then cert824 else if x = 113 then cert834 else if x = 134 then cert835 else if x = 172 then cert843 else if x = 173 then cert852 else .leaf)
def cert854 : Cert := .pick 98 cert853
def cert855 : Cert := .leaf
def cert856 : Cert := .pick 173 cert855
def cert857 : Cert := .pick 172 cert635
def cert858 : Cert := .all (fun x => if x = 172 then cert856 else if x = 173 then cert857 else .leaf)
def cert859 : Cert := .pick 134 cert858
def cert860 : Cert := .pick 113 cert9
def cert861 : Cert := .leaf
def cert862 : Cert := .pick 173 cert861
def cert863 : Cert := .pick 113 cert862
def cert864 : Cert := .leaf
def cert865 : Cert := .pick 172 cert864
def cert866 : Cert := .pick 113 cert865
def cert867 : Cert := .all (fun x => if x = 113 then cert859 else if x = 134 then cert860 else if x = 172 then cert863 else if x = 173 then cert866 else .leaf)
def cert868 : Cert := .pick 106 cert867
def cert869 : Cert := .pick 97 cert823
def cert870 : Cert := .pick 106 cert858
def cert871 : Cert := .pick 97 cert813
def cert872 : Cert := .leaf
def cert873 : Cert := .pick 173 cert872
def cert874 : Cert := .pick 97 cert873
def cert875 : Cert := .leaf
def cert876 : Cert := .pick 172 cert875
def cert877 : Cert := .pick 97 cert876
def cert878 : Cert := .all (fun x => if x = 97 then cert870 else if x = 106 then cert871 else if x = 172 then cert874 else if x = 173 then cert877 else .leaf)
def cert879 : Cert := .pick 134 cert878
def cert880 : Cert := .pick 113 cert355
def cert881 : Cert := .pick 134 cert261
def cert882 : Cert := .pick 106 cert2
def cert883 : Cert := .all (fun x => if x = 106 then cert881 else if x = 134 then cert882 else .leaf)
def cert884 : Cert := .all (fun x => if x = 97 then cert881 else if x = 134 then cert269 else .leaf)
def cert885 : Cert := .all (fun x => if x = 97 then cert882 else if x = 106 then cert269 else .leaf)
def cert886 : Cert := .all (fun x => if x = 97 then cert883 else if x = 106 then cert884 else if x = 134 then cert885 else .leaf)
def cert887 : Cert := .pick 173 cert886
def cert888 : Cert := .pick 113 cert887
def cert889 : Cert := .pick 113 cert263
def cert890 : Cert := .pick 106 cert635
def cert891 : Cert := .all (fun x => if x = 106 then cert889 else if x = 113 then cert890 else .leaf)
def cert892 : Cert := .pick 97 cert811
def cert893 : Cert := .all (fun x => if x = 97 then cert889 else if x = 113 then cert892 else .leaf)
def cert894 : Cert := .all (fun x => if x = 97 then cert890 else if x = 106 then cert892 else .leaf)
def cert895 : Cert := .all (fun x => if x = 97 then cert891 else if x = 106 then cert893 else if x = 113 then cert894 else .leaf)
def cert896 : Cert := .pick 172 cert895
def cert897 : Cert := .pick 134 cert896
def cert898 : Cert := .all (fun x => if x = 97 then cert868 else if x = 106 then cert869 else if x = 113 then cert879 else if x = 134 then cert880 else if x = 172 then cert888 else if x = 173 then cert897 else .leaf)
def cert899 : Cert := .pick 107 cert898
def cert900 : Cert := .pick 113 cert606
def cert901 : Cert := .leaf
def cert902 : Cert := .pick 173 cert901
def cert903 : Cert := .leaf
def cert904 : Cert := .pick 172 cert903
def cert905 : Cert := .all (fun x => if x = 172 then cert902 else if x = 173 then cert904 else .leaf)
def cert906 : Cert := .pick 97 cert905
def cert907 : Cert := .leaf
def cert908 : Cert := .pick 173 cert907
def cert909 : Cert := .pick 97 cert908
def cert910 : Cert := .leaf
def cert911 : Cert := .pick 172 cert910
def cert912 : Cert := .pick 97 cert911
def cert913 : Cert := .all (fun x => if x = 97 then cert900 else if x = 113 then cert906 else if x = 172 then cert909 else if x = 173 then cert912 else .leaf)
def cert914 : Cert := .pick 134 cert913
def cert915 : Cert := .leaf
def cert916 : Cert := .pick 173 cert915
def cert917 : Cert := .leaf
def cert918 : Cert := .pick 172 cert917
def cert919 : Cert := .all (fun x => if x = 107 then cert905 else if x = 172 then cert916 else if x = 173 then cert918 else .leaf)
def cert920 : Cert := .pick 134 cert919
def cert921 : Cert := .pick 97 cert920
def cert922 : Cert := .pick 113 cert501
def cert923 : Cert := .pick 107 cert922
def cert924 : Cert := .all (fun x => if x = 97 then cert642 else if x = 134 then cert498 else if x = 173 then cert666 else .leaf)
def cert925 : Cert := .pick 113 cert924
def cert926 : Cert := .pick 107 cert925
def cert927 : Cert := .pick 113 cert667
def cert928 : Cert := .pick 107 cert927
def cert929 : Cert := .all (fun x => if x = 97 then cert809 else if x = 107 then cert914 else if x = 113 then cert921 else if x = 134 then cert923 else if x = 172 then cert926 else if x = 173 then cert928 else .leaf)
def cert930 : Cert := .pick 98 cert929
def cert931 : Cert := .leaf
def cert932 : Cert := .pick 173 cert931
def cert933 : Cert := .pick 106 cert932
def cert934 : Cert := .pick 106 cert821
def cert935 : Cert := .all (fun x => if x = 106 then cert900 else if x = 113 then cert826 else if x = 172 then cert933 else if x = 173 then cert934 else .leaf)
def cert936 : Cert := .pick 98 cert935
def cert937 : Cert := .pick 173 cert604
def cert938 : Cert := .leaf
def cert939 : Cert := .pick 172 cert938
def cert940 : Cert := .all (fun x => if x = 172 then cert937 else if x = 173 then cert939 else .leaf)
def cert941 : Cert := .pick 113 cert940
def cert942 : Cert := .pick 173 cert811
def cert943 : Cert := .leaf
def cert944 : Cert := .pick 172 cert943
def cert945 : Cert := .all (fun x => if x = 172 then cert942 else if x = 173 then cert944 else .leaf)
def cert946 : Cert := .pick 106 cert945
def cert947 : Cert := .pick 173 cert820
def cert948 : Cert := .pick 106 cert947
def cert949 : Cert := .leaf
def cert950 : Cert := .pick 172 cert949
def cert951 : Cert := .pick 106 cert950
def cert952 : Cert := .all (fun x => if x = 106 then cert941 else if x = 113 then cert946 else if x = 172 then cert948 else if x = 173 then cert951 else .leaf)
def cert953 : Cert := .pick 97 cert952
def cert954 : Cert := .pick 98 cert905
def cert955 : Cert := .pick 98 cert908
def cert956 : Cert := .pick 98 cert911
def cert957 : Cert := .all (fun x => if x = 98 then cert941 else if x = 113 then cert954 else if x = 172 then cert955 else if x = 173 then cert956 else .leaf)
def cert958 : Cert := .pick 97 cert957
def cert959 : Cert := .leaf
def cert960 : Cert := .pick 173 cert959
def cert961 : Cert := .pick 98 cert960
def cert962 : Cert := .leaf
def cert963 : Cert := .pick 172 cert962
def cert964 : Cert := .pick 98 cert963
def cert965 : Cert := .all (fun x => if x = 98 then cert946 else if x = 106 then cert954 else if x = 172 then cert961 else if x = 173 then cert964 else .leaf)
def cert966 : Cert := .pick 97 cert965
def cert967 : Cert := .pick 98 cert901
def cert968 : Cert := .all (fun x => if x = 98 then cert844 else if x = 113 then cert967 else .leaf)
def cert969 : Cert := .all (fun x => if x = 98 then cert847 else if x = 106 then cert967 else .leaf)
def cert970 : Cert := .all (fun x => if x = 98 then cert848 else if x = 106 then cert968 else if x = 113 then cert969 else .leaf)
def cert971 : Cert := .pick 173 cert970
def cert972 : Cert := .pick 97 cert971
def cert973 : Cert := .pick 113 cert938
def cert974 : Cert := .pick 106 cert943
def cert975 : Cert := .all (fun x => if x = 106 then cert973 else if x = 113 then cert974 else .leaf)
def cert976 : Cert := .pick 98 cert903
def cert977 : Cert := .all (fun x => if x = 98 then cert973 else if x = 113 then cert976 else .leaf)
def cert978 : Cert := .all (fun x => if x = 98 then cert974 else if x = 106 then cert976 else .leaf)
def cert979 : Cert := .all (fun x => if x = 98 then cert975 else if x = 106 then cert977 else if x = 113 then cert978 else .leaf)
def cert980 : Cert := .pick 172 cert979
def cert981 : Cert := .pick 97 cert980
def cert982 : Cert := .all (fun x => if x = 97 then cert936 else if x = 98 then cert953 else if x = 106 then cert958 else if x = 113 then cert966 else if x = 172 then cert972 else if x = 173 then cert981 else .leaf)
def cert983 : Cert := .pick 134 cert982
def cert984 : Cert := .pick 98 cert833
def cert985 : Cert := .pick 107 cert813
def cert986 : Cert := .pick 173 cert830
def cert987 : Cert := .pick 106 cert986
def cert988 : Cert := .leaf
def cert989 : Cert := .pick 172 cert988
def cert990 : Cert := .pick 106 cert989
def cert991 : Cert := .all (fun x => if x = 106 then cert985 else if x = 107 then cert946 else if x = 172 then cert987 else if x = 173 then cert990 else .leaf)
def cert992 : Cert := .pick 97 cert991
def cert993 : Cert := .pick 98 cert916
def cert994 : Cert := .pick 98 cert918
def cert995 : Cert := .all (fun x => if x = 98 then cert985 else if x = 107 then cert954 else if x = 172 then cert993 else if x = 173 then cert994 else .leaf)
def cert996 : Cert := .pick 97 cert995
def cert997 : Cert := .leaf
def cert998 : Cert := .pick 107 cert997
def cert999 : Cert := .pick 106 cert998
def cert1000 : Cert := .all (fun x => if x = 106 then cert916 else if x = 107 then cert960 else if x = 173 then cert999 else .leaf)
def cert1001 : Cert := .pick 98 cert1000
def cert1002 : Cert := .pick 97 cert1001
def cert1003 : Cert := .all (fun x => if x = 106 then cert918 else if x = 107 then cert963 else if x = 172 then cert999 else .leaf)
def cert1004 : Cert := .pick 98 cert1003
def cert1005 : Cert := .pick 97 cert1004
def cert1006 : Cert := .all (fun x => if x = 97 then cert984 else if x = 98 then cert992 else if x = 106 then cert996 else if x = 107 then cert966 else if x = 172 then cert1002 else if x = 173 then cert1005 else .leaf)
def cert1007 : Cert := .pick 134 cert1006
def cert1008 : Cert := .pick 113 cert779
def cert1009 : Cert := .pick 107 cert1008
def cert1010 : Cert := .pick 107 cert924
def cert1011 : Cert := .pick 173 cert499
def cert1012 : Cert := .leaf
def cert1013 : Cert := .pick 134 cert1012
def cert1014 : Cert := .pick 97 cert1013
def cert1015 : Cert := .all (fun x => if x = 97 then cert272 else if x = 134 then cert1011 else if x = 173 then cert1014 else .leaf)
def cert1016 : Cert := .pick 106 cert1015
def cert1017 : Cert := .leaf
def cert1018 : Cert := .pick 173 cert1017
def cert1019 : Cert := .pick 107 cert771
def cert1020 : Cert := .pick 97 cert1019
def cert1021 : Cert := .all (fun x => if x = 97 then cert1018 else if x = 107 then cert1011 else if x = 173 then cert1020 else .leaf)
def cert1022 : Cert := .pick 106 cert1021
def cert1023 : Cert := .all (fun x => if x = 107 then cert1013 else if x = 134 then cert1019 else .leaf)
def cert1024 : Cert := .pick 106 cert1023
def cert1025 : Cert := .pick 97 cert1024
def cert1026 : Cert := .all (fun x => if x = 97 then cert842 else if x = 106 then cert1010 else if x = 107 then cert1016 else if x = 134 then cert1022 else if x = 173 then cert1025 else .leaf)
def cert1027 : Cert := .pick 113 cert1026
def cert1028 : Cert := .pick 98 cert1027
def cert1029 : Cert := .leaf
def cert1030 : Cert := .pick 113 cert1029
def cert1031 : Cert := .pick 107 cert635
def cert1032 : Cert := .all (fun x => if x = 107 then cert1030 else if x = 113 then cert1031 else .leaf)
def cert1033 : Cert := .pick 106 cert1032
def cert1034 : Cert := .pick 98 cert846
def cert1035 : Cert := .pick 98 cert848
def cert1036 : Cert := .pick 98 cert849
def cert1037 : Cert := .all (fun x => if x = 98 then cert1033 else if x = 106 then cert1034 else if x = 107 then cert1035 else if x = 113 then cert1036 else .leaf)
def cert1038 : Cert := .pick 107 cert811
def cert1039 : Cert := .all (fun x => if x = 107 then cert973 else if x = 113 then cert1038 else .leaf)
def cert1040 : Cert := .pick 97 cert1039
def cert1041 : Cert := .pick 97 cert975
def cert1042 : Cert := .all (fun x => if x = 106 then cert1038 else if x = 107 then cert974 else .leaf)
def cert1043 : Cert := .pick 97 cert1042
def cert1044 : Cert := .all (fun x => if x = 97 then cert1033 else if x = 106 then cert1040 else if x = 107 then cert1041 else if x = 113 then cert1043 else .leaf)
def cert1045 : Cert := .pick 97 cert977
def cert1046 : Cert := .all (fun x => if x = 98 then cert1038 else if x = 107 then cert976 else .leaf)
def cert1047 : Cert := .pick 97 cert1046
def cert1048 : Cert := .all (fun x => if x = 97 then cert1034 else if x = 98 then cert1040 else if x = 107 then cert1045 else if x = 113 then cert1047 else .leaf)
def cert1049 : Cert := .pick 97 cert978
def cert1050 : Cert := .all (fun x => if x = 97 then cert1035 else if x = 98 then cert1041 else if x = 106 then cert1045 else if x = 113 then cert1049 else .leaf)
def cert1051 : Cert := .all (fun x => if x = 97 then cert1036 else if x = 98 then cert1043 else if x = 106 then cert1047 else if x = 107 then cert1049 else .leaf)
def cert1052 : Cert := .all (fun x => if x = 97 then cert1037 else if x = 98 then cert1044 else if x = 106 then cert1048 else if x = 107 then cert1050 else if x = 113 then cert1051 else .leaf)
def cert1053 : Cert := .pick 172 cert1052
def cert1054 : Cert := .pick 134 cert1053
def cert1055 : Cert := .all (fun x => if x = 97 then cert854 else if x = 98 then cert899 else if x = 106 then cert930 else if x = 107 then cert983 else if x = 113 then cert1007 else if x = 134 then cert1009 else if x = 172 then cert1028 else if x = 173 then cert1054 else .leaf)
def cert1056 : Cert := .pick 135 cert1055
def cert1057 : Cert := .pick 114 cert4
def cert1058 : Cert := .pick 113 cert33
def cert1059 : Cert := .pick 113 cert35
def cert1060 : Cert := .all (fun x => if x = 113 then cert1057 else if x = 114 then cert860 else if x = 172 then cert1058 else if x = 173 then cert1059 else .leaf)
def cert1061 : Cert := .pick 106 cert1060
def cert1062 : Cert := .pick 98 cert172
def cert1063 : Cert := .pick 98 cert173
def cert1064 : Cert := .pick 98 cert174
def cert1065 : Cert := .pick 98 cert179
def cert1066 : Cert := .pick 98 cert181
def cert1067 : Cert := .all (fun x => if x = 98 then cert1061 else if x = 106 then cert1062 else if x = 113 then cert1063 else if x = 114 then cert1064 else if x = 172 then cert1065 else if x = 173 then cert1066 else .leaf)
def cert1068 : Cert := .pick 114 cert72
def cert1069 : Cert := .pick 113 cert200
def cert1070 : Cert := .pick 114 cert105
def cert1071 : Cert := .all (fun x => if x = 113 then cert1068 else if x = 114 then cert818 else if x = 172 then cert1069 else if x = 173 then cert1070 else .leaf)
def cert1072 : Cert := .pick 97 cert1071
def cert1073 : Cert := .pick 114 cert132
def cert1074 : Cert := .pick 97 cert1073
def cert1075 : Cert := .pick 113 cert213
def cert1076 : Cert := .pick 97 cert1075
def cert1077 : Cert := .pick 114 cert238
def cert1078 : Cert := .pick 97 cert1077
def cert1079 : Cert := .all (fun x => if x = 97 then cert1061 else if x = 106 then cert1072 else if x = 113 then cert1074 else if x = 114 then cert880 else if x = 172 then cert1076 else if x = 173 then cert1078 else .leaf)
def cert1080 : Cert := .pick 114 cert523
def cert1081 : Cert := .pick 97 cert1080
def cert1082 : Cert := .pick 98 cert922
def cert1083 : Cert := .pick 114 cert525
def cert1084 : Cert := .pick 98 cert1083
def cert1085 : Cert := .all (fun x => if x = 98 then cert200 else if x = 114 then cert550 else if x = 173 then cert1084 else .leaf)
def cert1086 : Cert := .pick 113 cert1085
def cert1087 : Cert := .pick 97 cert1086
def cert1088 : Cert := .pick 114 cert530
def cert1089 : Cert := .pick 97 cert1088
def cert1090 : Cert := .all (fun x => if x = 97 then cert1062 else if x = 98 then cert1072 else if x = 113 then cert1081 else if x = 114 then cert1082 else if x = 172 then cert1087 else if x = 173 then cert1089 else .leaf)
def cert1091 : Cert := .pick 114 cert766
def cert1092 : Cert := .pick 114 cert762
def cert1093 : Cert := .pick 113 cert774
def cert1094 : Cert := .pick 114 cert759
def cert1095 : Cert := .pick 113 cert771
def cert1096 : Cert := .all (fun x => if x = 113 then cert1094 else if x = 114 then cert1095 else .leaf)
def cert1097 : Cert := .pick 106 cert1096
def cert1098 : Cert := .pick 98 cert1097
def cert1099 : Cert := .all (fun x => if x = 98 then cert1075 else if x = 106 then cert1086 else if x = 113 then cert1092 else if x = 114 then cert1093 else if x = 173 then cert1098 else .leaf)
def cert1100 : Cert := .pick 97 cert1099
def cert1101 : Cert := .pick 97 cert1083
def cert1102 : Cert := .all (fun x => if x = 97 then cert98 else if x = 114 then cert500 else if x = 172 then cert1101 else .leaf)
def cert1103 : Cert := .pick 113 cert1102
def cert1104 : Cert := .pick 114 cert791
def cert1105 : Cert := .pick 113 cert777
def cert1106 : Cert := .pick 97 cert1097
def cert1107 : Cert := .all (fun x => if x = 97 then cert181 else if x = 106 then cert1103 else if x = 113 then cert1104 else if x = 114 then cert1105 else if x = 172 then cert1106 else .leaf)
def cert1108 : Cert := .pick 98 cert1107
def cert1109 : Cert := .all (fun x => if x = 97 then cert1067 else if x = 98 then cert1079 else if x = 106 then cert1090 else if x = 113 then cert1091 else if x = 114 then cert1008 else if x = 172 then cert1100 else if x = 173 then cert1108 else .leaf)
def cert1110 : Cert := .pick 135 cert1109
def cert1111 : Cert := .pick 107 cert1110
def cert1112 : Cert := .pick 172 cert525
def cert1113 : Cert := .all (fun x => if x = 134 then cert1112 else if x = 172 then cert135 else .leaf)
def cert1114 : Cert := .pick 114 cert1113
def cert1115 : Cert := .pick 113 cert86
def cert1116 : Cert := .all (fun x => if x = 113 then cert1083 else if x = 114 then cert541 else .leaf)
def cert1117 : Cert := .pick 172 cert1116
def cert1118 : Cert := .pick 113 cert112
def cert1119 : Cert := .all (fun x => if x = 113 then cert1114 else if x = 114 then cert1115 else if x = 134 then cert1117 else if x = 172 then cert1118 else .leaf)
def cert1120 : Cert := .pick 107 cert1119
def cert1121 : Cert := .pick 114 cert86
def cert1122 : Cert := .pick 113 cert700
def cert1123 : Cert := .all (fun x => if x = 113 then cert1013 else if x = 134 then cert1122 else .leaf)
def cert1124 : Cert := .pick 172 cert1123
def cert1125 : Cert := .pick 114 cert83
def cert1126 : Cert := .all (fun x => if x = 113 then cert1125 else if x = 114 then cert1122 else .leaf)
def cert1127 : Cert := .pick 172 cert1126
def cert1128 : Cert := .pick 114 cert117
def cert1129 : Cert := .all (fun x => if x = 113 then cert1121 else if x = 114 then cert1124 else if x = 134 then cert1127 else if x = 172 then cert1128 else .leaf)
def cert1130 : Cert := .pick 106 cert1129
def cert1131 : Cert := .pick 172 cert1023
def cert1132 : Cert := .all (fun x => if x = 107 then cert1125 else if x = 114 then cert1019 else .leaf)
def cert1133 : Cert := .pick 172 cert1132
def cert1134 : Cert := .pick 134 cert1017
def cert1135 : Cert := .pick 114 cert1134
def cert1136 : Cert := .all (fun x => if x = 107 then cert1121 else if x = 114 then cert1131 else if x = 134 then cert1133 else if x = 172 then cert1135 else .leaf)
def cert1137 : Cert := .pick 106 cert1136
def cert1138 : Cert := .all (fun x => if x = 106 then cert661 else if x = 134 then cert772 else .leaf)
def cert1139 : Cert := .pick 172 cert1138
def cert1140 : Cert := .all (fun x => if x = 106 then cert541 else if x = 113 then cert772 else .leaf)
def cert1141 : Cert := .pick 172 cert1140
def cert1142 : Cert := .pick 113 cert142
def cert1143 : Cert := .all (fun x => if x = 106 then cert1115 else if x = 113 then cert1139 else if x = 134 then cert1141 else if x = 172 then cert1142 else .leaf)
def cert1144 : Cert := .pick 107 cert1143
def cert1145 : Cert := .pick 107 cert1116
def cert1146 : Cert := .pick 106 cert1126
def cert1147 : Cert := .pick 106 cert1132
def cert1148 : Cert := .all (fun x => if x = 107 then cert1122 else if x = 113 then cert1019 else .leaf)
def cert1149 : Cert := .pick 106 cert1148
def cert1150 : Cert := .all (fun x => if x = 106 then cert1145 else if x = 107 then cert1146 else if x = 113 then cert1147 else if x = 114 then cert1149 else .leaf)
def cert1151 : Cert := .pick 172 cert1150
def cert1152 : Cert := .pick 114 cert65
def cert1153 : Cert := .all (fun x => if x = 113 then cert1152 else if x = 114 then cert816 else .leaf)
def cert1154 : Cert := .pick 114 cert125
def cert1155 : Cert := .pick 113 cert130
def cert1156 : Cert := .all (fun x => if x = 106 then cert1153 else if x = 113 then cert1154 else if x = 114 then cert1155 else .leaf)
def cert1157 : Cert := .pick 134 cert1156
def cert1158 : Cert := .pick 107 cert1157
def cert1159 : Cert := .all (fun x => if x = 106 then cert1120 else if x = 107 then cert1130 else if x = 113 then cert1137 else if x = 114 then cert1144 else if x = 134 then cert1151 else if x = 172 then cert1158 else .leaf)
def cert1160 : Cert := .pick 98 cert1159
def cert1161 : Cert := .leaf
def cert1162 : Cert := .pick 172 cert1161
def cert1163 : Cert := .all (fun x => if x = 134 then cert1162 else if x = 172 then cert301 else .leaf)
def cert1164 : Cert := .pick 113 cert1163
def cert1165 : Cert := .pick 172 cert210
def cert1166 : Cert := .pick 134 cert2
def cert1167 : Cert := .all (fun x => if x = 134 then cert1165 else if x = 172 then cert1166 else .leaf)
def cert1168 : Cert := .pick 107 cert1167
def cert1169 : Cert := .pick 113 cert1161
def cert1170 : Cert := .pick 107 cert210
def cert1171 : Cert := .all (fun x => if x = 107 then cert1169 else if x = 113 then cert1170 else .leaf)
def cert1172 : Cert := .pick 172 cert1171
def cert1173 : Cert := .pick 134 cert364
def cert1174 : Cert := .pick 107 cert1173
def cert1175 : Cert := .all (fun x => if x = 107 then cert1164 else if x = 113 then cert1168 else if x = 134 then cert1172 else if x = 172 then cert1174 else .leaf)
def cert1176 : Cert := .pick 106 cert1175
def cert1177 : Cert := .leaf
def cert1178 : Cert := .pick 172 cert1177
def cert1179 : Cert := .all (fun x => if x = 134 then cert1178 else if x = 172 then cert593 else .leaf)
def cert1180 : Cert := .pick 113 cert1179
def cert1181 : Cert := .pick 107 cert86
def cert1182 : Cert := .pick 113 cert1177
def cert1183 : Cert := .all (fun x => if x = 107 then cert1182 else if x = 113 then cert571 else .leaf)
def cert1184 : Cert := .pick 172 cert1183
def cert1185 : Cert := .pick 107 cert117
def cert1186 : Cert := .all (fun x => if x = 107 then cert1180 else if x = 113 then cert1181 else if x = 134 then cert1184 else if x = 172 then cert1185 else .leaf)
def cert1187 : Cert := .pick 97 cert1186
def cert1188 : Cert := .leaf
def cert1189 : Cert := .pick 134 cert1188
def cert1190 : Cert := .all (fun x => if x = 106 then cert1189 else if x = 134 then cert701 else .leaf)
def cert1191 : Cert := .pick 172 cert1190
def cert1192 : Cert := .all (fun x => if x = 106 then cert1182 else if x = 113 then cert701 else .leaf)
def cert1193 : Cert := .pick 172 cert1192
def cert1194 : Cert := .pick 113 cert596
def cert1195 : Cert := .all (fun x => if x = 106 then cert1180 else if x = 113 then cert1191 else if x = 134 then cert1193 else if x = 172 then cert1194 else .leaf)
def cert1196 : Cert := .pick 97 cert1195
def cert1197 : Cert := .all (fun x => if x = 106 then cert571 else if x = 107 then cert701 else .leaf)
def cert1198 : Cert := .pick 172 cert1197
def cert1199 : Cert := .pick 107 cert142
def cert1200 : Cert := .all (fun x => if x = 106 then cert1181 else if x = 107 then cert1191 else if x = 134 then cert1198 else if x = 172 then cert1199 else .leaf)
def cert1201 : Cert := .pick 97 cert1200
def cert1202 : Cert := .pick 106 cert1171
def cert1203 : Cert := .pick 97 cert1183
def cert1204 : Cert := .pick 97 cert1192
def cert1205 : Cert := .pick 97 cert1197
def cert1206 : Cert := .all (fun x => if x = 97 then cert1202 else if x = 106 then cert1203 else if x = 107 then cert1204 else if x = 113 then cert1205 else .leaf)
def cert1207 : Cert := .pick 172 cert1206
def cert1208 : Cert := .pick 113 cert185
def cert1209 : Cert := .all (fun x => if x = 106 then cert1208 else if x = 113 then cert882 else .leaf)
def cert1210 : Cert := .all (fun x => if x = 97 then cert1208 else if x = 113 then cert269 else .leaf)
def cert1211 : Cert := .all (fun x => if x = 97 then cert1209 else if x = 106 then cert1210 else if x = 113 then cert885 else .leaf)
def cert1212 : Cert := .pick 134 cert1211
def cert1213 : Cert := .pick 107 cert1212
def cert1214 : Cert := .all (fun x => if x = 97 then cert1176 else if x = 106 then cert1187 else if x = 107 then cert1196 else if x = 113 then cert1201 else if x = 134 then cert1207 else if x = 172 then cert1213 else .leaf)
def cert1215 : Cert := .pick 114 cert1214
def cert1216 : Cert := .leaf
def cert1217 : Cert := .pick 172 cert1216
def cert1218 : Cert := .all (fun x => if x = 134 then cert1217 else if x = 172 then cert54 else .leaf)
def cert1219 : Cert := .pick 114 cert1218
def cert1220 : Cert := .leaf
def cert1221 : Cert := .pick 97 cert1220
def cert1222 : Cert := .all (fun x => if x = 97 then cert1189 else if x = 134 then cert1221 else .leaf)
def cert1223 : Cert := .pick 172 cert1222
def cert1224 : Cert := .pick 114 cert1216
def cert1225 : Cert := .all (fun x => if x = 97 then cert1224 else if x = 114 then cert1221 else .leaf)
def cert1226 : Cert := .pick 172 cert1225
def cert1227 : Cert := .pick 114 cert339
def cert1228 : Cert := .all (fun x => if x = 97 then cert1219 else if x = 114 then cert1223 else if x = 134 then cert1226 else if x = 172 then cert1227 else .leaf)
def cert1229 : Cert := .pick 113 cert1228
def cert1230 : Cert := .leaf
def cert1231 : Cert := .pick 97 cert1230
def cert1232 : Cert := .all (fun x => if x = 97 then cert661 else if x = 134 then cert1231 else .leaf)
def cert1233 : Cert := .pick 172 cert1232
def cert1234 : Cert := .all (fun x => if x = 97 then cert1083 else if x = 114 then cert1231 else .leaf)
def cert1235 : Cert := .pick 172 cert1234
def cert1236 : Cert := .pick 134 cert494
def cert1237 : Cert := .pick 114 cert1236
def cert1238 : Cert := .all (fun x => if x = 97 then cert1114 else if x = 114 then cert1233 else if x = 134 then cert1235 else if x = 172 then cert1237 else .leaf)
def cert1239 : Cert := .pick 107 cert1238
def cert1240 : Cert := .all (fun x => if x = 97 then cert541 else if x = 113 then cert1231 else .leaf)
def cert1241 : Cert := .pick 172 cert1240
def cert1242 : Cert := .pick 134 cert499
def cert1243 : Cert := .pick 113 cert1242
def cert1244 : Cert := .all (fun x => if x = 97 then cert1115 else if x = 113 then cert1233 else if x = 134 then cert1241 else if x = 172 then cert1243 else .leaf)
def cert1245 : Cert := .pick 107 cert1244
def cert1246 : Cert := .leaf
def cert1247 : Cert := .pick 114 cert1246
def cert1248 : Cert := .pick 113 cert1220
def cert1249 : Cert := .all (fun x => if x = 113 then cert1247 else if x = 114 then cert1248 else .leaf)
def cert1250 : Cert := .pick 97 cert1249
def cert1251 : Cert := .pick 107 cert1230
def cert1252 : Cert := .all (fun x => if x = 107 then cert1247 else if x = 114 then cert1251 else .leaf)
def cert1253 : Cert := .pick 97 cert1252
def cert1254 : Cert := .all (fun x => if x = 107 then cert1248 else if x = 113 then cert1251 else .leaf)
def cert1255 : Cert := .pick 97 cert1254
def cert1256 : Cert := .all (fun x => if x = 97 then cert1145 else if x = 107 then cert1250 else if x = 113 then cert1253 else if x = 114 then cert1255 else .leaf)
def cert1257 : Cert := .pick 172 cert1256
def cert1258 : Cert := .pick 114 cert494
def cert1259 : Cert := .pick 113 cert499
def cert1260 : Cert := .all (fun x => if x = 97 then cert1153 else if x = 113 then cert1258 else if x = 114 then cert1259 else .leaf)
def cert1261 : Cert := .pick 134 cert1260
def cert1262 : Cert := .pick 107 cert1261
def cert1263 : Cert := .all (fun x => if x = 97 then cert1120 else if x = 107 then cert1229 else if x = 113 then cert1239 else if x = 114 then cert1245 else if x = 134 then cert1257 else if x = 172 then cert1262 else .leaf)
def cert1264 : Cert := .pick 98 cert1263
def cert1265 : Cert := .pick 113 cert1218
def cert1266 : Cert := .pick 106 cert86
def cert1267 : Cert := .pick 113 cert1216
def cert1268 : Cert := .all (fun x => if x = 106 then cert1267 else if x = 113 then cert710 else .leaf)
def cert1269 : Cert := .pick 172 cert1268
def cert1270 : Cert := .pick 106 cert117
def cert1271 : Cert := .all (fun x => if x = 106 then cert1265 else if x = 113 then cert1266 else if x = 134 then cert1269 else if x = 172 then cert1270 else .leaf)
def cert1272 : Cert := .pick 98 cert1271
def cert1273 : Cert := .pick 98 cert1246
def cert1274 : Cert := .all (fun x => if x = 98 then cert1189 else if x = 134 then cert1273 else .leaf)
def cert1275 : Cert := .pick 172 cert1274
def cert1276 : Cert := .all (fun x => if x = 98 then cert1182 else if x = 113 then cert1273 else .leaf)
def cert1277 : Cert := .pick 172 cert1276
def cert1278 : Cert := .pick 134 cert473
def cert1279 : Cert := .pick 113 cert1278
def cert1280 : Cert := .all (fun x => if x = 98 then cert1180 else if x = 113 then cert1275 else if x = 134 then cert1277 else if x = 172 then cert1279 else .leaf)
def cert1281 : Cert := .pick 97 cert1280
def cert1282 : Cert := .pick 134 cert482
def cert1283 : Cert := .pick 97 cert1246
def cert1284 : Cert := .all (fun x => if x = 97 then cert1282 else if x = 134 then cert1283 else .leaf)
def cert1285 : Cert := .pick 172 cert1284
def cert1286 : Cert := .all (fun x => if x = 97 then cert710 else if x = 106 then cert1283 else .leaf)
def cert1287 : Cert := .pick 172 cert1286
def cert1288 : Cert := .pick 106 cert1242
def cert1289 : Cert := .all (fun x => if x = 97 then cert1266 else if x = 106 then cert1285 else if x = 134 then cert1287 else if x = 172 then cert1288 else .leaf)
def cert1290 : Cert := .pick 98 cert1289
def cert1291 : Cert := .pick 98 cert1268
def cert1292 : Cert := .pick 97 cert1276
def cert1293 : Cert := .all (fun x => if x = 98 then cert701 else if x = 106 then cert1273 else .leaf)
def cert1294 : Cert := .pick 97 cert1293
def cert1295 : Cert := .all (fun x => if x = 97 then cert1291 else if x = 98 then cert1204 else if x = 106 then cert1292 else if x = 113 then cert1294 else .leaf)
def cert1296 : Cert := .pick 172 cert1295
def cert1297 : Cert := .pick 113 cert21
def cert1298 : Cert := .all (fun x => if x = 106 then cert1297 else if x = 113 then cert609 else .leaf)
def cert1299 : Cert := .pick 113 cert331
def cert1300 : Cert := .pick 106 cert499
def cert1301 : Cert := .all (fun x => if x = 97 then cert1298 else if x = 106 then cert1299 else if x = 113 then cert1300 else .leaf)
def cert1302 : Cert := .pick 134 cert1301
def cert1303 : Cert := .pick 98 cert1302
def cert1304 : Cert := .all (fun x => if x = 97 then cert1272 else if x = 98 then cert1196 else if x = 106 then cert1281 else if x = 113 then cert1290 else if x = 134 then cert1296 else if x = 172 then cert1303 else .leaf)
def cert1305 : Cert := .pick 114 cert1304
def cert1306 : Cert := .pick 107 cert1113
def cert1307 : Cert := .all (fun x => if x = 106 then cert567 else if x = 107 then cert710 else .leaf)
def cert1308 : Cert := .pick 172 cert1307
def cert1309 : Cert := .pick 106 cert1134
def cert1310 : Cert := .all (fun x => if x = 106 then cert1306 else if x = 107 then cert1266 else if x = 134 then cert1308 else if x = 172 then cert1309 else .leaf)
def cert1311 : Cert := .pick 98 cert1310
def cert1312 : Cert := .all (fun x => if x = 98 then cert571 else if x = 107 then cert1273 else .leaf)
def cert1313 : Cert := .pick 172 cert1312
def cert1314 : Cert := .pick 134 cert521
def cert1315 : Cert := .pick 107 cert1314
def cert1316 : Cert := .all (fun x => if x = 98 then cert1181 else if x = 107 then cert1275 else if x = 134 then cert1313 else if x = 172 then cert1315 else .leaf)
def cert1317 : Cert := .pick 97 cert1316
def cert1318 : Cert := .pick 98 cert1307
def cert1319 : Cert := .pick 97 cert1312
def cert1320 : Cert := .all (fun x => if x = 97 then cert1318 else if x = 98 then cert1205 else if x = 106 then cert1319 else if x = 107 then cert1294 else .leaf)
def cert1321 : Cert := .pick 172 cert1320
def cert1322 : Cert := .pick 107 cert494
def cert1323 : Cert := .all (fun x => if x = 97 then cert840 else if x = 106 then cert1322 else if x = 107 then cert1300 else .leaf)
def cert1324 : Cert := .pick 134 cert1323
def cert1325 : Cert := .pick 98 cert1324
def cert1326 : Cert := .all (fun x => if x = 97 then cert1311 else if x = 98 then cert1201 else if x = 106 then cert1317 else if x = 107 then cert1290 else if x = 134 then cert1321 else if x = 172 then cert1325 else .leaf)
def cert1327 : Cert := .pick 114 cert1326
def cert1328 : Cert := .all (fun x => if x = 113 then cert661 else if x = 134 then cert541 else .leaf)
def cert1329 : Cert := .pick 107 cert1328
def cert1330 : Cert := .pick 106 cert1123
def cert1331 : Cert := .all (fun x => if x = 106 then cert1329 else if x = 107 then cert1330 else if x = 113 then cert1024 else if x = 134 then cert1149 else .leaf)
def cert1332 : Cert := .pick 98 cert1331
def cert1333 : Cert := .pick 107 cert1123
def cert1334 : Cert := .leaf
def cert1335 : Cert := .pick 134 cert1334
def cert1336 : Cert := .leaf
def cert1337 : Cert := .pick 113 cert1336
def cert1338 : Cert := .all (fun x => if x = 113 then cert1335 else if x = 134 then cert1337 else .leaf)
def cert1339 : Cert := .pick 106 cert1338
def cert1340 : Cert := .leaf
def cert1341 : Cert := .pick 107 cert1340
def cert1342 : Cert := .all (fun x => if x = 107 then cert1335 else if x = 134 then cert1341 else .leaf)
def cert1343 : Cert := .pick 106 cert1342
def cert1344 : Cert := .all (fun x => if x = 107 then cert1337 else if x = 113 then cert1341 else .leaf)
def cert1345 : Cert := .pick 106 cert1344
def cert1346 : Cert := .all (fun x => if x = 106 then cert1333 else if x = 107 then cert1339 else if x = 113 then cert1343 else if x = 134 then cert1345 else .leaf)
def cert1347 : Cert := .pick 97 cert1346
def cert1348 : Cert := .leaf
def cert1349 : Cert := .pick 134 cert1348
def cert1350 : Cert := .all (fun x => if x = 113 then cert1349 else if x = 134 then cert1248 else .leaf)
def cert1351 : Cert := .pick 98 cert1350
def cert1352 : Cert := .all (fun x => if x = 107 then cert1349 else if x = 134 then cert1251 else .leaf)
def cert1353 : Cert := .pick 98 cert1352
def cert1354 : Cert := .pick 98 cert1254
def cert1355 : Cert := .all (fun x => if x = 98 then cert1333 else if x = 107 then cert1351 else if x = 113 then cert1353 else if x = 134 then cert1354 else .leaf)
def cert1356 : Cert := .pick 97 cert1355
def cert1357 : Cert := .leaf
def cert1358 : Cert := .pick 106 cert1357
def cert1359 : Cert := .all (fun x => if x = 106 then cert1349 else if x = 134 then cert1358 else .leaf)
def cert1360 : Cert := .pick 98 cert1359
def cert1361 : Cert := .all (fun x => if x = 106 then cert1248 else if x = 113 then cert1358 else .leaf)
def cert1362 : Cert := .pick 98 cert1361
def cert1363 : Cert := .all (fun x => if x = 98 then cert1339 else if x = 106 then cert1351 else if x = 113 then cert1360 else if x = 134 then cert1362 else .leaf)
def cert1364 : Cert := .pick 97 cert1363
def cert1365 : Cert := .all (fun x => if x = 106 then cert1251 else if x = 107 then cert1358 else .leaf)
def cert1366 : Cert := .pick 98 cert1365
def cert1367 : Cert := .all (fun x => if x = 98 then cert1343 else if x = 106 then cert1353 else if x = 107 then cert1360 else if x = 134 then cert1366 else .leaf)
def cert1368 : Cert := .pick 97 cert1367
def cert1369 : Cert := .all (fun x => if x = 98 then cert1345 else if x = 106 then cert1354 else if x = 107 then cert1362 else if x = 113 then cert1366 else .leaf)
def cert1370 : Cert := .pick 97 cert1369
def cert1371 : Cert := .all (fun x => if x = 97 then cert1332 else if x = 98 then cert1347 else if x = 106 then cert1356 else if x = 107 then cert1364 else if x = 113 then cert1368 else if x = 134 then cert1370 else .leaf)
def cert1372 : Cert := .pick 172 cert1371
def cert1373 : Cert := .pick 98 cert1150
def cert1374 : Cert := .pick 107 cert1126
def cert1375 : Cert := .pick 114 cert700
def cert1376 : Cert := .all (fun x => if x = 113 then cert1375 else if x = 114 then cert1337 else .leaf)
def cert1377 : Cert := .pick 106 cert1376
def cert1378 : Cert := .all (fun x => if x = 107 then cert1375 else if x = 114 then cert1341 else .leaf)
def cert1379 : Cert := .pick 106 cert1378
def cert1380 : Cert := .all (fun x => if x = 106 then cert1374 else if x = 107 then cert1377 else if x = 113 then cert1379 else if x = 114 then cert1345 else .leaf)
def cert1381 : Cert := .pick 97 cert1380
def cert1382 : Cert := .pick 98 cert1249
def cert1383 : Cert := .pick 98 cert1252
def cert1384 : Cert := .all (fun x => if x = 98 then cert1374 else if x = 107 then cert1382 else if x = 113 then cert1383 else if x = 114 then cert1354 else .leaf)
def cert1385 : Cert := .pick 97 cert1384
def cert1386 : Cert := .all (fun x => if x = 106 then cert1247 else if x = 114 then cert1358 else .leaf)
def cert1387 : Cert := .pick 98 cert1386
def cert1388 : Cert := .all (fun x => if x = 98 then cert1377 else if x = 106 then cert1382 else if x = 113 then cert1387 else if x = 114 then cert1362 else .leaf)
def cert1389 : Cert := .pick 97 cert1388
def cert1390 : Cert := .all (fun x => if x = 98 then cert1379 else if x = 106 then cert1383 else if x = 107 then cert1387 else if x = 114 then cert1366 else .leaf)
def cert1391 : Cert := .pick 97 cert1390
def cert1392 : Cert := .all (fun x => if x = 97 then cert1373 else if x = 98 then cert1381 else if x = 106 then cert1385 else if x = 107 then cert1389 else if x = 113 then cert1391 else if x = 114 then cert1370 else .leaf)
def cert1393 : Cert := .pick 172 cert1392
def cert1394 : Cert := .pick 113 cert187
def cert1395 : Cert := .pick 107 cert2
def cert1396 : Cert := .all (fun x => if x = 107 then cert1394 else if x = 113 then cert1395 else .leaf)
def cert1397 : Cert := .pick 106 cert1396
def cert1398 : Cert := .all (fun x => if x = 107 then cert1297 else if x = 113 then cert837 else .leaf)
def cert1399 : Cert := .pick 98 cert1398
def cert1400 : Cert := .pick 98 cert1298
def cert1401 : Cert := .pick 98 cert840
def cert1402 : Cert := .all (fun x => if x = 98 then cert1397 else if x = 106 then cert1399 else if x = 107 then cert1400 else if x = 113 then cert1401 else .leaf)
def cert1403 : Cert := .pick 113 cert412
def cert1404 : Cert := .pick 107 cert70
def cert1405 : Cert := .all (fun x => if x = 107 then cert1403 else if x = 113 then cert1404 else .leaf)
def cert1406 : Cert := .pick 97 cert1405
def cert1407 : Cert := .pick 106 cert187
def cert1408 : Cert := .pick 97 cert412
def cert1409 : Cert := .all (fun x => if x = 97 then cert1407 else if x = 106 then cert1408 else .leaf)
def cert1410 : Cert := .pick 113 cert1409
def cert1411 : Cert := .pick 107 cert885
def cert1412 : Cert := .all (fun x => if x = 97 then cert1397 else if x = 106 then cert1406 else if x = 107 then cert1410 else if x = 113 then cert1411 else .leaf)
def cert1413 : Cert := .pick 113 cert473
def cert1414 : Cert := .pick 97 cert1413
def cert1415 : Cert := .pick 107 cert521
def cert1416 : Cert := .pick 97 cert1415
def cert1417 : Cert := .all (fun x => if x = 97 then cert1399 else if x = 98 then cert1406 else if x = 107 then cert1414 else if x = 113 then cert1416 else .leaf)
def cert1418 : Cert := .pick 98 cert1300
def cert1419 : Cert := .all (fun x => if x = 97 then cert1400 else if x = 98 then cert1410 else if x = 106 then cert1414 else if x = 113 then cert1418 else .leaf)
def cert1420 : Cert := .all (fun x => if x = 97 then cert1401 else if x = 98 then cert1411 else if x = 106 then cert1416 else if x = 107 then cert1418 else .leaf)
def cert1421 : Cert := .all (fun x => if x = 97 then cert1402 else if x = 98 then cert1412 else if x = 106 then cert1417 else if x = 107 then cert1419 else if x = 113 then cert1420 else .leaf)
def cert1422 : Cert := .pick 134 cert1421
def cert1423 : Cert := .pick 114 cert1422
def cert1424 : Cert := .all (fun x => if x = 97 then cert1160 else if x = 98 then cert1215 else if x = 106 then cert1264 else if x = 107 then cert1305 else if x = 113 then cert1327 else if x = 114 then cert1372 else if x = 134 then cert1393 else if x = 172 then cert1423 else .leaf)
def cert1425 : Cert := .pick 173 cert1424
def cert1426 : Cert := .pick 107 cert395
def cert1427 : Cert := .pick 107 cert788
def cert1428 : Cert := .pick 107 cert236
def cert1429 : Cert := .all (fun x => if x = 107 then cert371 else if x = 113 then cert1018 else if x = 173 then cert1428 else .leaf)
def cert1430 : Cert := .pick 106 cert1429
def cert1431 : Cert := .pick 106 cert556
def cert1432 : Cert := .pick 107 cert759
def cert1433 : Cert := .pick 98 cert1432
def cert1434 : Cert := .all (fun x => if x = 98 then cert1018 else if x = 107 then cert550 else if x = 173 then cert1433 else .leaf)
def cert1435 : Cert := .pick 106 cert1434
def cert1436 : Cert := .all (fun x => if x = 107 then cert541 else if x = 113 then cert1432 else .leaf)
def cert1437 : Cert := .pick 106 cert1436
def cert1438 : Cert := .pick 98 cert1437
def cert1439 : Cert := .all (fun x => if x = 98 then cert1430 else if x = 106 then cert529 else if x = 107 then cert1431 else if x = 113 then cert1435 else if x = 173 then cert1438 else .leaf)
def cert1440 : Cert := .pick 135 cert1439
def cert1441 : Cert := .pick 107 cert378
def cert1442 : Cert := .pick 107 cert556
def cert1443 : Cert := .pick 113 cert703
def cert1444 : Cert := .pick 107 cert774
def cert1445 : Cert := .pick 98 cert1149
def cert1446 : Cert := .all (fun x => if x = 98 then cert1441 else if x = 106 then cert1442 else if x = 107 then cert1443 else if x = 113 then cert1444 else if x = 173 then cert1445 else .leaf)
def cert1447 : Cert := .pick 134 cert1446
def cert1448 : Cert := .pick 113 cert717
def cert1449 : Cert := .pick 107 cert785
def cert1450 : Cert := .leaf
def cert1451 : Cert := .pick 113 cert1450
def cert1452 : Cert := .all (fun x => if x = 113 then cert783 else if x = 135 then cert1451 else .leaf)
def cert1453 : Cert := .pick 107 cert1452
def cert1454 : Cert := .all (fun x => if x = 113 then cert784 else if x = 134 then cert1451 else .leaf)
def cert1455 : Cert := .pick 107 cert1454
def cert1456 : Cert := .all (fun x => if x = 107 then cert1448 else if x = 113 then cert1449 else if x = 134 then cert1453 else if x = 135 then cert1455 else .leaf)
def cert1457 : Cert := .pick 106 cert1456
def cert1458 : Cert := .pick 98 cert1457
def cert1459 : Cert := .all (fun x => if x = 98 then cert1426 else if x = 106 then cert564 else if x = 107 then cert721 else if x = 113 then cert1427 else if x = 134 then cert1440 else if x = 135 then cert1447 else if x = 173 then cert1458 else .leaf)
def cert1460 : Cert := .pick 114 cert1459
def cert1461 : Cert := .pick 97 cert1460
def cert1462 : Cert := .pick 107 cert242
def cert1463 : Cert := .pick 97 cert526
def cert1464 : Cert := .all (fun x => if x = 97 then cert231 else if x = 113 then cert495 else if x = 172 then cert1463 else .leaf)
def cert1465 : Cert := .pick 135 cert1464
def cert1466 : Cert := .pick 134 cert545
def cert1467 : Cert := .pick 97 cert561
def cert1468 : Cert := .all (fun x => if x = 97 then cert119 else if x = 113 then cert509 else if x = 134 then cert1465 else if x = 135 then cert1466 else if x = 172 then cert1467 else .leaf)
def cert1469 : Cert := .pick 107 cert1468
def cert1470 : Cert := .pick 97 cert483
def cert1471 : Cert := .all (fun x => if x = 97 then cert419 else if x = 135 then cert537 else if x = 172 then cert1470 else .leaf)
def cert1472 : Cert := .pick 134 cert1471
def cert1473 : Cert := .pick 172 cert584
def cert1474 : Cert := .pick 97 cert710
def cert1475 : Cert := .all (fun x => if x = 97 then cert1473 else if x = 106 then cert332 else if x = 172 then cert1474 else .leaf)
def cert1476 : Cert := .pick 135 cert1475
def cert1477 : Cert := .pick 97 cert701
def cert1478 : Cert := .all (fun x => if x = 97 then cert587 else if x = 106 then cert537 else if x = 172 then cert1477 else .leaf)
def cert1479 : Cert := .pick 134 cert1478
def cert1480 : Cert := .pick 97 cert718
def cert1481 : Cert := .all (fun x => if x = 97 then cert598 else if x = 106 then cert1472 else if x = 134 then cert1476 else if x = 135 then cert1479 else if x = 172 then cert1480 else .leaf)
def cert1482 : Cert := .pick 113 cert1481
def cert1483 : Cert := .pick 107 cert795
def cert1484 : Cert := .pick 172 cert1017
def cert1485 : Cert := .pick 107 cert232
def cert1486 : Cert := .all (fun x => if x = 107 then cert105 else if x = 113 then cert1484 else if x = 172 then cert1485 else .leaf)
def cert1487 : Cert := .pick 106 cert1486
def cert1488 : Cert := .pick 107 cert1464
def cert1489 : Cert := .pick 106 cert545
def cert1490 : Cert := .pick 97 cert1432
def cert1491 : Cert := .all (fun x => if x = 97 then cert1484 else if x = 107 then cert500 else if x = 172 then cert1490 else .leaf)
def cert1492 : Cert := .pick 106 cert1491
def cert1493 : Cert := .pick 97 cert1437
def cert1494 : Cert := .all (fun x => if x = 97 then cert1487 else if x = 106 then cert1488 else if x = 107 then cert1489 else if x = 113 then cert1492 else if x = 172 then cert1493 else .leaf)
def cert1495 : Cert := .pick 135 cert1494
def cert1496 : Cert := .pick 107 cert238
def cert1497 : Cert := .pick 113 cert1478
def cert1498 : Cert := .pick 107 cert777
def cert1499 : Cert := .pick 97 cert1149
def cert1500 : Cert := .all (fun x => if x = 97 then cert1496 else if x = 106 then cert546 else if x = 107 then cert1497 else if x = 113 then cert1498 else if x = 172 then cert1499 else .leaf)
def cert1501 : Cert := .pick 134 cert1500
def cert1502 : Cert := .pick 97 cert1457
def cert1503 : Cert := .all (fun x => if x = 97 then cert1462 else if x = 106 then cert1469 else if x = 107 then cert1482 else if x = 113 then cert1483 else if x = 134 then cert1495 else if x = 135 then cert1501 else if x = 172 then cert1502 else .leaf)
def cert1504 : Cert := .pick 114 cert1503
def cert1505 : Cert := .pick 98 cert1504
def cert1506 : Cert := .all (fun x => if x = 97 then cert246 else if x = 98 then cert409 else if x = 106 then cert581 else if x = 107 then cert730 else if x = 113 then cert799 else if x = 114 then cert1056 else if x = 134 then cert1111 else if x = 135 then cert1425 else if x = 172 then cert1461 else if x = 173 then cert1505 else .leaf)
def cert1507 : Cert := .pick 2 cert1506
def cert1508 : Cert := .pick 1 cert1507
def certRoot : Cert := cert1508


set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
 theorem counterexample_checked :
    check 12 [1, 2, 97, 98, 106, 107, 113, 114, 134, 135, 172, 173]
      0 2 true certRoot = true := by
  decide +kernel

theorem six_pair_counterexample :
    valueAux ({1, 2, 97, 98, 106, 107, 113, 114, 134, 135, 172, 173} : Finset ℕ)
      0 2 false = .win := by
  have h := check_sound 12 [1, 2, 97, 98, 106, 107, 113, 114, 134, 135, 172, 173]
    0 2 true certRoot (by decide) counterexample_checked
  simpa using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
 theorem five_pair_checked :
    check 10 [97, 98, 106, 107, 113, 114, 134, 135, 172, 173]
      0 1 false cert1506 = true := by
  decide +kernel

theorem five_pair_counterexample :
    valueAux ({97, 98, 106, 107, 113, 114, 134, 135, 172, 173} : Finset ℕ)
      0 1 false = .loss := by
  have h := check_sound 10 [97, 98, 106, 107, 113, 114, 134, 135, 172, 173]
    0 1 false cert1506 (by decide) five_pair_checked
  simpa using h

/-- Exact pinned-recurrence formulation of external structural statement T2.
This is NOT the original interval conjecture or either accepted site step. -/
def ExternalT2 : Prop :=
  ∀ A : Finset ℕ, PairStarts A → Even A.card → 2 ∉ A →
    valueAux (pairUnion A) 0 2 false ≠ .win

/-- The odd-pair part of external GE, in the exact pinned recurrence. -/
def ExternalGEOdd : Prop :=
  ∀ A : Finset ℕ, PairStarts A → Odd A.card →
    valueAux (pairUnion A) 0 1 false ≠ .loss

theorem external_T2_false : ¬ ExternalT2 := by
  intro h
  have hw := h {1,97,106,113,134,172} (by simp [PairStarts]) (by exact ⟨3, by decide⟩) (by decide)
  have hu : pairUnion {1,97,106,113,134,172} =
      ({1,2,97,98,106,107,113,114,134,135,172,173} : Finset ℕ) := by decide
  rw [hu, six_pair_counterexample] at hw
  exact hw rfl

theorem external_GE_odd_false : ¬ ExternalGEOdd := by
  intro h
  have hw := h {97,106,113,134,172} (by simp [PairStarts]) (by exact ⟨2, by decide⟩)
  have hu : pairUnion {97,106,113,134,172} =
      ({97,98,106,107,113,114,134,135,172,173} : Finset ℕ) := by decide
  rw [hu, five_pair_counterexample] at hw
  exact hw rfl



end CatchUpCertificate
