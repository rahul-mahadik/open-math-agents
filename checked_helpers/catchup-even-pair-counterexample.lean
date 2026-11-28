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
def cert18 : Cert := .pick 115 cert17
def cert19 : Cert := .pick 135 cert9
def cert20 : Cert := .leaf
def cert21 : Cert := .pick 172 cert20
def cert22 : Cert := .pick 134 cert7
def cert23 : Cert := .all (fun x => if x = 134 then cert21 else if x = 172 then cert22 else .leaf)
def cert24 : Cert := .pick 173 cert23
def cert25 : Cert := .pick 173 cert14
def cert26 : Cert := .pick 134 cert25
def cert27 : Cert := .leaf
def cert28 : Cert := .pick 172 cert27
def cert29 : Cert := .pick 135 cert28
def cert30 : Cert := .all (fun x => if x = 134 then cert19 else if x = 135 then cert24 else if x = 172 then cert26 else if x = 173 then cert29 else .leaf)
def cert31 : Cert := .pick 114 cert30
def cert32 : Cert := .leaf
def cert33 : Cert := .pick 173 cert32
def cert34 : Cert := .leaf
def cert35 : Cert := .pick 172 cert34
def cert36 : Cert := .all (fun x => if x = 115 then cert9 else if x = 172 then cert33 else if x = 173 then cert35 else .leaf)
def cert37 : Cert := .pick 135 cert36
def cert38 : Cert := .pick 114 cert37
def cert39 : Cert := .leaf
def cert40 : Cert := .pick 173 cert39
def cert41 : Cert := .leaf
def cert42 : Cert := .pick 172 cert41
def cert43 : Cert := .all (fun x => if x = 114 then cert9 else if x = 172 then cert40 else if x = 173 then cert42 else .leaf)
def cert44 : Cert := .pick 134 cert43
def cert45 : Cert := .pick 115 cert44
def cert46 : Cert := .pick 135 cert2
def cert47 : Cert := .all (fun x => if x = 134 then cert46 else if x = 135 then cert22 else .leaf)
def cert48 : Cert := .pick 135 cert32
def cert49 : Cert := .pick 134 cert34
def cert50 : Cert := .all (fun x => if x = 115 then cert47 else if x = 134 then cert48 else if x = 135 then cert49 else .leaf)
def cert51 : Cert := .pick 173 cert50
def cert52 : Cert := .pick 114 cert51
def cert53 : Cert := .pick 135 cert39
def cert54 : Cert := .pick 134 cert41
def cert55 : Cert := .all (fun x => if x = 114 then cert47 else if x = 134 then cert53 else if x = 135 then cert54 else .leaf)
def cert56 : Cert := .pick 172 cert55
def cert57 : Cert := .pick 115 cert56
def cert58 : Cert := .all (fun x => if x = 114 then cert18 else if x = 115 then cert31 else if x = 134 then cert38 else if x = 135 then cert45 else if x = 172 then cert52 else if x = 173 then cert57 else .leaf)
def cert59 : Cert := .pick 107 cert58
def cert60 : Cert := .leaf
def cert61 : Cert := .pick 173 cert60
def cert62 : Cert := .leaf
def cert63 : Cert := .pick 172 cert62
def cert64 : Cert := .all (fun x => if x = 172 then cert61 else if x = 173 then cert63 else .leaf)
def cert65 : Cert := .pick 135 cert64
def cert66 : Cert := .pick 173 cert62
def cert67 : Cert := .leaf
def cert68 : Cert := .pick 172 cert67
def cert69 : Cert := .all (fun x => if x = 172 then cert66 else if x = 173 then cert68 else .leaf)
def cert70 : Cert := .pick 134 cert69
def cert71 : Cert := .leaf
def cert72 : Cert := .pick 173 cert71
def cert73 : Cert := .pick 134 cert72
def cert74 : Cert := .leaf
def cert75 : Cert := .pick 172 cert74
def cert76 : Cert := .pick 134 cert75
def cert77 : Cert := .all (fun x => if x = 134 then cert65 else if x = 135 then cert70 else if x = 172 then cert73 else if x = 173 then cert76 else .leaf)
def cert78 : Cert := .pick 115 cert77
def cert79 : Cert := .leaf
def cert80 : Cert := .pick 173 cert79
def cert81 : Cert := .leaf
def cert82 : Cert := .pick 172 cert81
def cert83 : Cert := .all (fun x => if x = 172 then cert80 else if x = 173 then cert82 else .leaf)
def cert84 : Cert := .pick 134 cert83
def cert85 : Cert := .leaf
def cert86 : Cert := .pick 172 cert85
def cert87 : Cert := .pick 106 cert7
def cert88 : Cert := .all (fun x => if x = 106 then cert86 else if x = 172 then cert87 else .leaf)
def cert89 : Cert := .pick 173 cert88
def cert90 : Cert := .pick 173 cert27
def cert91 : Cert := .pick 106 cert90
def cert92 : Cert := .leaf
def cert93 : Cert := .pick 172 cert92
def cert94 : Cert := .pick 134 cert93
def cert95 : Cert := .all (fun x => if x = 106 then cert84 else if x = 134 then cert89 else if x = 172 then cert91 else if x = 173 then cert94 else .leaf)
def cert96 : Cert := .pick 135 cert95
def cert97 : Cert := .leaf
def cert98 : Cert := .pick 173 cert97
def cert99 : Cert := .leaf
def cert100 : Cert := .pick 172 cert99
def cert101 : Cert := .all (fun x => if x = 106 then cert64 else if x = 172 then cert98 else if x = 173 then cert100 else .leaf)
def cert102 : Cert := .pick 135 cert101
def cert103 : Cert := .pick 115 cert102
def cert104 : Cert := .pick 173 cert99
def cert105 : Cert := .leaf
def cert106 : Cert := .pick 172 cert105
def cert107 : Cert := .all (fun x => if x = 106 then cert69 else if x = 172 then cert104 else if x = 173 then cert106 else .leaf)
def cert108 : Cert := .pick 134 cert107
def cert109 : Cert := .pick 115 cert108
def cert110 : Cert := .pick 135 cert60
def cert111 : Cert := .pick 134 cert62
def cert112 : Cert := .all (fun x => if x = 134 then cert110 else if x = 135 then cert111 else .leaf)
def cert113 : Cert := .pick 135 cert97
def cert114 : Cert := .pick 134 cert99
def cert115 : Cert := .all (fun x => if x = 106 then cert112 else if x = 134 then cert113 else if x = 135 then cert114 else .leaf)
def cert116 : Cert := .pick 173 cert115
def cert117 : Cert := .pick 115 cert116
def cert118 : Cert := .pick 135 cert62
def cert119 : Cert := .pick 134 cert67
def cert120 : Cert := .all (fun x => if x = 134 then cert118 else if x = 135 then cert119 else .leaf)
def cert121 : Cert := .pick 135 cert99
def cert122 : Cert := .pick 134 cert105
def cert123 : Cert := .all (fun x => if x = 106 then cert120 else if x = 134 then cert121 else if x = 135 then cert122 else .leaf)
def cert124 : Cert := .pick 172 cert123
def cert125 : Cert := .pick 115 cert124
def cert126 : Cert := .all (fun x => if x = 106 then cert78 else if x = 115 then cert96 else if x = 134 then cert103 else if x = 135 then cert109 else if x = 172 then cert117 else if x = 173 then cert125 else .leaf)
def cert127 : Cert := .pick 114 cert126
def cert128 : Cert := .leaf
def cert129 : Cert := .pick 173 cert128
def cert130 : Cert := .leaf
def cert131 : Cert := .pick 172 cert130
def cert132 : Cert := .all (fun x => if x = 106 then cert4 else if x = 172 then cert129 else if x = 173 then cert131 else .leaf)
def cert133 : Cert := .pick 135 cert132
def cert134 : Cert := .pick 173 cert130
def cert135 : Cert := .leaf
def cert136 : Cert := .pick 172 cert135
def cert137 : Cert := .all (fun x => if x = 106 then cert9 else if x = 172 then cert134 else if x = 173 then cert136 else .leaf)
def cert138 : Cert := .pick 134 cert137
def cert139 : Cert := .pick 135 cert0
def cert140 : Cert := .pick 134 cert2
def cert141 : Cert := .all (fun x => if x = 134 then cert139 else if x = 135 then cert140 else .leaf)
def cert142 : Cert := .pick 135 cert128
def cert143 : Cert := .pick 134 cert130
def cert144 : Cert := .all (fun x => if x = 106 then cert141 else if x = 134 then cert142 else if x = 135 then cert143 else .leaf)
def cert145 : Cert := .pick 173 cert144
def cert146 : Cert := .pick 135 cert130
def cert147 : Cert := .pick 134 cert135
def cert148 : Cert := .all (fun x => if x = 106 then cert47 else if x = 134 then cert146 else if x = 135 then cert147 else .leaf)
def cert149 : Cert := .pick 172 cert148
def cert150 : Cert := .all (fun x => if x = 106 then cert17 else if x = 134 then cert133 else if x = 135 then cert138 else if x = 172 then cert145 else if x = 173 then cert149 else .leaf)
def cert151 : Cert := .pick 115 cert150
def cert152 : Cert := .pick 107 cert151
def cert153 : Cert := .leaf
def cert154 : Cert := .pick 173 cert153
def cert155 : Cert := .leaf
def cert156 : Cert := .pick 172 cert155
def cert157 : Cert := .all (fun x => if x = 172 then cert154 else if x = 173 then cert156 else .leaf)
def cert158 : Cert := .pick 134 cert157
def cert159 : Cert := .pick 114 cert9
def cert160 : Cert := .leaf
def cert161 : Cert := .pick 173 cert160
def cert162 : Cert := .pick 114 cert161
def cert163 : Cert := .pick 114 cert28
def cert164 : Cert := .all (fun x => if x = 114 then cert158 else if x = 134 then cert159 else if x = 172 then cert162 else if x = 173 then cert163 else .leaf)
def cert165 : Cert := .pick 107 cert164
def cert166 : Cert := .pick 173 cert155
def cert167 : Cert := .leaf
def cert168 : Cert := .pick 172 cert167
def cert169 : Cert := .all (fun x => if x = 172 then cert166 else if x = 173 then cert168 else .leaf)
def cert170 : Cert := .pick 134 cert169
def cert171 : Cert := .leaf
def cert172 : Cert := .pick 172 cert171
def cert173 : Cert := .pick 114 cert7
def cert174 : Cert := .all (fun x => if x = 114 then cert172 else if x = 172 then cert173 else .leaf)
def cert175 : Cert := .pick 173 cert174
def cert176 : Cert := .pick 114 cert90
def cert177 : Cert := .leaf
def cert178 : Cert := .pick 172 cert177
def cert179 : Cert := .pick 134 cert178
def cert180 : Cert := .all (fun x => if x = 114 then cert170 else if x = 134 then cert175 else if x = 172 then cert176 else if x = 173 then cert179 else .leaf)
def cert181 : Cert := .pick 106 cert180
def cert182 : Cert := .pick 107 cert157
def cert183 : Cert := .pick 106 cert169
def cert184 : Cert := .leaf
def cert185 : Cert := .pick 173 cert184
def cert186 : Cert := .pick 106 cert185
def cert187 : Cert := .leaf
def cert188 : Cert := .pick 172 cert187
def cert189 : Cert := .pick 106 cert188
def cert190 : Cert := .all (fun x => if x = 106 then cert182 else if x = 107 then cert183 else if x = 172 then cert186 else if x = 173 then cert189 else .leaf)
def cert191 : Cert := .pick 134 cert190
def cert192 : Cert := .pick 114 cert137
def cert193 : Cert := .pick 107 cert192
def cert194 : Cert := .pick 134 cert79
def cert195 : Cert := .pick 107 cert2
def cert196 : Cert := .all (fun x => if x = 107 then cert194 else if x = 134 then cert195 else .leaf)
def cert197 : Cert := .all (fun x => if x = 106 then cert194 else if x = 134 then cert87 else .leaf)
def cert198 : Cert := .all (fun x => if x = 106 then cert195 else if x = 107 then cert87 else .leaf)
def cert199 : Cert := .all (fun x => if x = 106 then cert196 else if x = 107 then cert197 else if x = 134 then cert198 else .leaf)
def cert200 : Cert := .pick 173 cert199
def cert201 : Cert := .pick 114 cert200
def cert202 : Cert := .pick 114 cert81
def cert203 : Cert := .pick 107 cert155
def cert204 : Cert := .all (fun x => if x = 107 then cert202 else if x = 114 then cert203 else .leaf)
def cert205 : Cert := .pick 106 cert167
def cert206 : Cert := .all (fun x => if x = 106 then cert202 else if x = 114 then cert205 else .leaf)
def cert207 : Cert := .all (fun x => if x = 106 then cert203 else if x = 107 then cert205 else .leaf)
def cert208 : Cert := .all (fun x => if x = 106 then cert204 else if x = 107 then cert206 else if x = 114 then cert207 else .leaf)
def cert209 : Cert := .pick 172 cert208
def cert210 : Cert := .pick 134 cert209
def cert211 : Cert := .all (fun x => if x = 106 then cert165 else if x = 107 then cert181 else if x = 114 then cert191 else if x = 134 then cert193 else if x = 172 then cert201 else if x = 173 then cert210 else .leaf)
def cert212 : Cert := .pick 135 cert211
def cert213 : Cert := .pick 115 cert4
def cert214 : Cert := .pick 114 cert33
def cert215 : Cert := .pick 114 cert35
def cert216 : Cert := .all (fun x => if x = 114 then cert213 else if x = 115 then cert159 else if x = 172 then cert214 else if x = 173 then cert215 else .leaf)
def cert217 : Cert := .pick 115 cert132
def cert218 : Cert := .leaf
def cert219 : Cert := .pick 115 cert218
def cert220 : Cert := .pick 106 cert219
def cert221 : Cert := .all (fun x => if x = 106 then cert33 else if x = 115 then cert134 else if x = 173 then cert220 else .leaf)
def cert222 : Cert := .pick 114 cert221
def cert223 : Cert := .all (fun x => if x = 106 then cert35 else if x = 115 then cert136 else if x = 172 then cert220 else .leaf)
def cert224 : Cert := .pick 114 cert223
def cert225 : Cert := .all (fun x => if x = 106 then cert216 else if x = 114 then cert217 else if x = 115 then cert192 else if x = 172 then cert222 else if x = 173 then cert224 else .leaf)
def cert226 : Cert := .pick 135 cert225
def cert227 : Cert := .pick 107 cert226
def cert228 : Cert := .pick 114 cert69
def cert229 : Cert := .pick 107 cert9
def cert230 : Cert := .pick 107 cert40
def cert231 : Cert := .pick 107 cert42
def cert232 : Cert := .all (fun x => if x = 107 then cert228 else if x = 114 then cert229 else if x = 172 then cert230 else if x = 173 then cert231 else .leaf)
def cert233 : Cert := .pick 173 cert41
def cert234 : Cert := .pick 106 cert233
def cert235 : Cert := .pick 114 cert106
def cert236 : Cert := .all (fun x => if x = 106 then cert228 else if x = 114 then cert89 else if x = 172 then cert234 else if x = 173 then cert235 else .leaf)
def cert237 : Cert := .leaf
def cert238 : Cert := .pick 173 cert237
def cert239 : Cert := .pick 106 cert238
def cert240 : Cert := .pick 107 cert136
def cert241 : Cert := .all (fun x => if x = 106 then cert229 else if x = 107 then cert89 else if x = 172 then cert239 else if x = 173 then cert240 else .leaf)
def cert242 : Cert := .leaf
def cert243 : Cert := .pick 114 cert242
def cert244 : Cert := .pick 107 cert243
def cert245 : Cert := .all (fun x => if x = 107 then cert233 else if x = 114 then cert238 else if x = 173 then cert244 else .leaf)
def cert246 : Cert := .pick 106 cert245
def cert247 : Cert := .pick 106 cert243
def cert248 : Cert := .all (fun x => if x = 106 then cert42 else if x = 114 then cert136 else if x = 172 then cert247 else .leaf)
def cert249 : Cert := .pick 107 cert248
def cert250 : Cert := .all (fun x => if x = 106 then cert232 else if x = 107 then cert236 else if x = 114 then cert241 else if x = 172 then cert246 else if x = 173 then cert249 else .leaf)
def cert251 : Cert := .pick 134 cert250
def cert252 : Cert := .pick 115 cert251
def cert253 : Cert := .pick 173 cert55
def cert254 : Cert := .leaf
def cert255 : Cert := .pick 135 cert254
def cert256 : Cert := .pick 134 cert237
def cert257 : Cert := .all (fun x => if x = 107 then cert47 else if x = 134 then cert255 else if x = 135 then cert256 else .leaf)
def cert258 : Cert := .pick 173 cert257
def cert259 : Cert := .pick 173 cert254
def cert260 : Cert := .pick 114 cert218
def cert261 : Cert := .pick 107 cert260
def cert262 : Cert := .all (fun x => if x = 107 then cert40 else if x = 114 then cert259 else if x = 173 then cert261 else .leaf)
def cert263 : Cert := .pick 135 cert262
def cert264 : Cert := .pick 134 cert245
def cert265 : Cert := .pick 135 cert218
def cert266 : Cert := .pick 134 cert242
def cert267 : Cert := .all (fun x => if x = 134 then cert265 else if x = 135 then cert266 else .leaf)
def cert268 : Cert := .pick 114 cert267
def cert269 : Cert := .pick 107 cert268
def cert270 : Cert := .all (fun x => if x = 107 then cert253 else if x = 114 then cert258 else if x = 134 then cert263 else if x = 135 then cert264 else if x = 173 then cert269 else .leaf)
def cert271 : Cert := .pick 115 cert270
def cert272 : Cert := .pick 106 cert271
def cert273 : Cert := .pick 172 cert39
def cert274 : Cert := .pick 106 cert260
def cert275 : Cert := .all (fun x => if x = 106 then cert273 else if x = 114 then cert131 else if x = 172 then cert274 else .leaf)
def cert276 : Cert := .pick 135 cert275
def cert277 : Cert := .pick 134 cert248
def cert278 : Cert := .pick 106 cert268
def cert279 : Cert := .all (fun x => if x = 106 then cert56 else if x = 114 then cert149 else if x = 134 then cert276 else if x = 135 then cert277 else if x = 172 then cert278 else .leaf)
def cert280 : Cert := .pick 115 cert279
def cert281 : Cert := .pick 107 cert280
def cert282 : Cert := .all (fun x => if x = 106 then cert59 else if x = 107 then cert127 else if x = 114 then cert152 else if x = 115 then cert212 else if x = 134 then cert227 else if x = 135 then cert252 else if x = 172 then cert272 else if x = 173 then cert281 else .leaf)
def cert283 : Cert := .pick 97 cert282
def cert284 : Cert := .leaf
def cert285 : Cert := .pick 173 cert284
def cert286 : Cert := .leaf
def cert287 : Cert := .pick 172 cert286
def cert288 : Cert := .all (fun x => if x = 172 then cert285 else if x = 173 then cert287 else .leaf)
def cert289 : Cert := .pick 135 cert288
def cert290 : Cert := .pick 173 cert286
def cert291 : Cert := .leaf
def cert292 : Cert := .pick 172 cert291
def cert293 : Cert := .all (fun x => if x = 172 then cert290 else if x = 173 then cert292 else .leaf)
def cert294 : Cert := .pick 134 cert293
def cert295 : Cert := .leaf
def cert296 : Cert := .pick 173 cert295
def cert297 : Cert := .pick 134 cert296
def cert298 : Cert := .leaf
def cert299 : Cert := .pick 172 cert298
def cert300 : Cert := .pick 134 cert299
def cert301 : Cert := .all (fun x => if x = 134 then cert289 else if x = 135 then cert294 else if x = 172 then cert297 else if x = 173 then cert300 else .leaf)
def cert302 : Cert := .pick 114 cert301
def cert303 : Cert := .leaf
def cert304 : Cert := .pick 173 cert303
def cert305 : Cert := .leaf
def cert306 : Cert := .pick 172 cert305
def cert307 : Cert := .all (fun x => if x = 172 then cert304 else if x = 173 then cert306 else .leaf)
def cert308 : Cert := .pick 135 cert307
def cert309 : Cert := .pick 173 cert305
def cert310 : Cert := .pick 172 cert60
def cert311 : Cert := .all (fun x => if x = 172 then cert309 else if x = 173 then cert310 else .leaf)
def cert312 : Cert := .pick 134 cert311
def cert313 : Cert := .leaf
def cert314 : Cert := .pick 173 cert313
def cert315 : Cert := .pick 134 cert314
def cert316 : Cert := .leaf
def cert317 : Cert := .pick 172 cert316
def cert318 : Cert := .pick 134 cert317
def cert319 : Cert := .all (fun x => if x = 134 then cert308 else if x = 135 then cert312 else if x = 172 then cert315 else if x = 173 then cert318 else .leaf)
def cert320 : Cert := .pick 107 cert319
def cert321 : Cert := .pick 114 cert288
def cert322 : Cert := .pick 107 cert307
def cert323 : Cert := .leaf
def cert324 : Cert := .pick 173 cert323
def cert325 : Cert := .pick 107 cert324
def cert326 : Cert := .leaf
def cert327 : Cert := .pick 172 cert326
def cert328 : Cert := .pick 107 cert327
def cert329 : Cert := .all (fun x => if x = 107 then cert321 else if x = 114 then cert322 else if x = 172 then cert325 else if x = 173 then cert328 else .leaf)
def cert330 : Cert := .pick 135 cert329
def cert331 : Cert := .pick 114 cert293
def cert332 : Cert := .pick 107 cert311
def cert333 : Cert := .pick 173 cert326
def cert334 : Cert := .pick 107 cert333
def cert335 : Cert := .leaf
def cert336 : Cert := .pick 172 cert335
def cert337 : Cert := .pick 107 cert336
def cert338 : Cert := .all (fun x => if x = 107 then cert331 else if x = 114 then cert332 else if x = 172 then cert334 else if x = 173 then cert337 else .leaf)
def cert339 : Cert := .pick 134 cert338
def cert340 : Cert := .pick 135 cert20
def cert341 : Cert := .pick 114 cert286
def cert342 : Cert := .all (fun x => if x = 114 then cert340 else if x = 135 then cert341 else .leaf)
def cert343 : Cert := .pick 107 cert305
def cert344 : Cert := .all (fun x => if x = 107 then cert340 else if x = 135 then cert343 else .leaf)
def cert345 : Cert := .all (fun x => if x = 107 then cert341 else if x = 114 then cert343 else .leaf)
def cert346 : Cert := .all (fun x => if x = 107 then cert342 else if x = 114 then cert344 else if x = 135 then cert345 else .leaf)
def cert347 : Cert := .pick 173 cert346
def cert348 : Cert := .pick 134 cert347
def cert349 : Cert := .leaf
def cert350 : Cert := .pick 135 cert349
def cert351 : Cert := .pick 114 cert291
def cert352 : Cert := .all (fun x => if x = 114 then cert350 else if x = 135 then cert351 else .leaf)
def cert353 : Cert := .pick 107 cert60
def cert354 : Cert := .all (fun x => if x = 107 then cert350 else if x = 135 then cert353 else .leaf)
def cert355 : Cert := .all (fun x => if x = 107 then cert351 else if x = 114 then cert353 else .leaf)
def cert356 : Cert := .all (fun x => if x = 107 then cert352 else if x = 114 then cert354 else if x = 135 then cert355 else .leaf)
def cert357 : Cert := .pick 172 cert356
def cert358 : Cert := .pick 134 cert357
def cert359 : Cert := .all (fun x => if x = 107 then cert302 else if x = 114 then cert320 else if x = 134 then cert330 else if x = 135 then cert339 else if x = 172 then cert348 else if x = 173 then cert358 else .leaf)
def cert360 : Cert := .pick 106 cert359
def cert361 : Cert := .pick 135 cert69
def cert362 : Cert := .pick 173 cert67
def cert363 : Cert := .leaf
def cert364 : Cert := .pick 172 cert363
def cert365 : Cert := .all (fun x => if x = 172 then cert362 else if x = 173 then cert364 else .leaf)
def cert366 : Cert := .pick 134 cert365
def cert367 : Cert := .pick 173 cert74
def cert368 : Cert := .pick 134 cert367
def cert369 : Cert := .leaf
def cert370 : Cert := .pick 172 cert369
def cert371 : Cert := .pick 134 cert370
def cert372 : Cert := .all (fun x => if x = 134 then cert361 else if x = 135 then cert366 else if x = 172 then cert368 else if x = 173 then cert371 else .leaf)
def cert373 : Cert := .pick 114 cert372
def cert374 : Cert := .pick 107 cert30
def cert375 : Cert := .pick 135 cert43
def cert376 : Cert := .pick 107 cert375
def cert377 : Cert := .leaf
def cert378 : Cert := .pick 173 cert377
def cert379 : Cert := .leaf
def cert380 : Cert := .pick 172 cert379
def cert381 : Cert := .all (fun x => if x = 107 then cert365 else if x = 172 then cert378 else if x = 173 then cert380 else .leaf)
def cert382 : Cert := .pick 134 cert381
def cert383 : Cert := .pick 114 cert382
def cert384 : Cert := .pick 107 cert253
def cert385 : Cert := .pick 135 cert67
def cert386 : Cert := .pick 134 cert363
def cert387 : Cert := .all (fun x => if x = 134 then cert385 else if x = 135 then cert386 else .leaf)
def cert388 : Cert := .pick 135 cert377
def cert389 : Cert := .pick 134 cert379
def cert390 : Cert := .all (fun x => if x = 107 then cert387 else if x = 134 then cert388 else if x = 135 then cert389 else .leaf)
def cert391 : Cert := .pick 172 cert390
def cert392 : Cert := .pick 114 cert391
def cert393 : Cert := .all (fun x => if x = 107 then cert373 else if x = 114 then cert374 else if x = 134 then cert376 else if x = 135 then cert383 else if x = 172 then cert384 else if x = 173 then cert392 else .leaf)
def cert394 : Cert := .pick 96 cert393
def cert395 : Cert := .pick 135 cert107
def cert396 : Cert := .pick 114 cert395
def cert397 : Cert := .pick 173 cert105
def cert398 : Cert := .leaf
def cert399 : Cert := .pick 172 cert398
def cert400 : Cert := .all (fun x => if x = 106 then cert365 else if x = 172 then cert397 else if x = 173 then cert399 else .leaf)
def cert401 : Cert := .pick 134 cert400
def cert402 : Cert := .pick 114 cert401
def cert403 : Cert := .pick 173 cert123
def cert404 : Cert := .pick 114 cert403
def cert405 : Cert := .pick 135 cert105
def cert406 : Cert := .pick 134 cert398
def cert407 : Cert := .all (fun x => if x = 106 then cert387 else if x = 134 then cert405 else if x = 135 then cert406 else .leaf)
def cert408 : Cert := .pick 172 cert407
def cert409 : Cert := .pick 114 cert408
def cert410 : Cert := .all (fun x => if x = 106 then cert373 else if x = 114 then cert96 else if x = 134 then cert396 else if x = 135 then cert402 else if x = 172 then cert404 else if x = 173 then cert409 else .leaf)
def cert411 : Cert := .pick 96 cert410
def cert412 : Cert := .pick 106 cert319
def cert413 : Cert := .pick 96 cert30
def cert414 : Cert := .pick 135 cert137
def cert415 : Cert := .pick 96 cert414
def cert416 : Cert := .leaf
def cert417 : Cert := .pick 173 cert416
def cert418 : Cert := .leaf
def cert419 : Cert := .pick 172 cert418
def cert420 : Cert := .all (fun x => if x = 96 then cert311 else if x = 172 then cert417 else if x = 173 then cert419 else .leaf)
def cert421 : Cert := .pick 134 cert420
def cert422 : Cert := .pick 106 cert421
def cert423 : Cert := .pick 173 cert148
def cert424 : Cert := .pick 96 cert423
def cert425 : Cert := .pick 135 cert305
def cert426 : Cert := .pick 134 cert60
def cert427 : Cert := .all (fun x => if x = 134 then cert425 else if x = 135 then cert426 else .leaf)
def cert428 : Cert := .pick 135 cert416
def cert429 : Cert := .pick 134 cert418
def cert430 : Cert := .all (fun x => if x = 96 then cert427 else if x = 134 then cert428 else if x = 135 then cert429 else .leaf)
def cert431 : Cert := .pick 172 cert430
def cert432 : Cert := .pick 106 cert431
def cert433 : Cert := .all (fun x => if x = 96 then cert412 else if x = 106 then cert413 else if x = 134 then cert415 else if x = 135 then cert422 else if x = 172 then cert424 else if x = 173 then cert432 else .leaf)
def cert434 : Cert := .pick 107 cert433
def cert435 : Cert := .pick 135 cert250
def cert436 : Cert := .pick 96 cert435
def cert437 : Cert := .pick 106 cert311
def cert438 : Cert := .pick 106 cert333
def cert439 : Cert := .pick 106 cert336
def cert440 : Cert := .all (fun x => if x = 106 then cert321 else if x = 114 then cert437 else if x = 172 then cert438 else if x = 173 then cert439 else .leaf)
def cert441 : Cert := .leaf
def cert442 : Cert := .pick 172 cert441
def cert443 : Cert := .pick 96 cert7
def cert444 : Cert := .all (fun x => if x = 96 then cert442 else if x = 172 then cert443 else .leaf)
def cert445 : Cert := .pick 173 cert444
def cert446 : Cert := .pick 96 cert233
def cert447 : Cert := .leaf
def cert448 : Cert := .pick 172 cert447
def cert449 : Cert := .pick 114 cert448
def cert450 : Cert := .all (fun x => if x = 96 then cert321 else if x = 114 then cert445 else if x = 172 then cert446 else if x = 173 then cert449 else .leaf)
def cert451 : Cert := .pick 173 cert135
def cert452 : Cert := .pick 96 cert451
def cert453 : Cert := .pick 106 cert419
def cert454 : Cert := .all (fun x => if x = 96 then cert437 else if x = 106 then cert445 else if x = 172 then cert452 else if x = 173 then cert453 else .leaf)
def cert455 : Cert := .leaf
def cert456 : Cert := .pick 114 cert455
def cert457 : Cert := .pick 106 cert456
def cert458 : Cert := .all (fun x => if x = 106 then cert233 else if x = 114 then cert451 else if x = 173 then cert457 else .leaf)
def cert459 : Cert := .pick 96 cert458
def cert460 : Cert := .pick 96 cert456
def cert461 : Cert := .all (fun x => if x = 96 then cert336 else if x = 114 then cert419 else if x = 172 then cert460 else .leaf)
def cert462 : Cert := .pick 106 cert461
def cert463 : Cert := .all (fun x => if x = 96 then cert440 else if x = 106 then cert450 else if x = 114 then cert454 else if x = 172 then cert459 else if x = 173 then cert462 else .leaf)
def cert464 : Cert := .pick 134 cert463
def cert465 : Cert := .pick 107 cert464
def cert466 : Cert := .all (fun x => if x = 106 then cert40 else if x = 114 then cert134 else if x = 173 then cert247 else .leaf)
def cert467 : Cert := .pick 135 cert466
def cert468 : Cert := .pick 134 cert458
def cert469 : Cert := .pick 135 cert242
def cert470 : Cert := .pick 134 cert455
def cert471 : Cert := .all (fun x => if x = 134 then cert469 else if x = 135 then cert470 else .leaf)
def cert472 : Cert := .pick 114 cert471
def cert473 : Cert := .pick 106 cert472
def cert474 : Cert := .all (fun x => if x = 106 then cert253 else if x = 114 then cert423 else if x = 134 then cert467 else if x = 135 then cert468 else if x = 173 then cert473 else .leaf)
def cert475 : Cert := .pick 107 cert474
def cert476 : Cert := .pick 96 cert475
def cert477 : Cert := .pick 172 cert377
def cert478 : Cert := .pick 107 cert242
def cert479 : Cert := .pick 106 cert478
def cert480 : Cert := .all (fun x => if x = 106 then cert477 else if x = 107 then cert106 else if x = 172 then cert479 else .leaf)
def cert481 : Cert := .pick 135 cert480
def cert482 : Cert := .pick 107 cert455
def cert483 : Cert := .pick 106 cert482
def cert484 : Cert := .all (fun x => if x = 106 then cert380 else if x = 107 then cert399 else if x = 172 then cert483 else .leaf)
def cert485 : Cert := .pick 134 cert484
def cert486 : Cert := .pick 107 cert471
def cert487 : Cert := .pick 106 cert486
def cert488 : Cert := .all (fun x => if x = 106 then cert391 else if x = 107 then cert408 else if x = 134 then cert481 else if x = 135 then cert485 else if x = 172 then cert487 else .leaf)
def cert489 : Cert := .pick 114 cert488
def cert490 : Cert := .pick 96 cert489
def cert491 : Cert := .all (fun x => if x = 96 then cert360 else if x = 106 then cert394 else if x = 107 then cert411 else if x = 114 then cert434 else if x = 134 then cert436 else if x = 135 then cert465 else if x = 172 then cert476 else if x = 173 then cert490 else .leaf)
def cert492 : Cert := .pick 115 cert491
def cert493 : Cert := .pick 114 cert77
def cert494 : Cert := .pick 107 cert17
def cert495 : Cert := .leaf
def cert496 : Cert := .pick 173 cert495
def cert497 : Cert := .all (fun x => if x = 114 then cert4 else if x = 172 then cert496 else if x = 173 then cert273 else .leaf)
def cert498 : Cert := .pick 135 cert497
def cert499 : Cert := .pick 107 cert498
def cert500 : Cert := .pick 107 cert44
def cert501 : Cert := .pick 135 cert495
def cert502 : Cert := .pick 134 cert39
def cert503 : Cert := .all (fun x => if x = 114 then cert141 else if x = 134 then cert501 else if x = 135 then cert502 else .leaf)
def cert504 : Cert := .pick 173 cert503
def cert505 : Cert := .pick 107 cert504
def cert506 : Cert := .pick 107 cert56
def cert507 : Cert := .all (fun x => if x = 107 then cert493 else if x = 114 then cert494 else if x = 134 then cert499 else if x = 135 then cert500 else if x = 172 then cert505 else if x = 173 then cert506 else .leaf)
def cert508 : Cert := .pick 97 cert507
def cert509 : Cert := .leaf
def cert510 : Cert := .pick 173 cert509
def cert511 : Cert := .leaf
def cert512 : Cert := .pick 172 cert511
def cert513 : Cert := .all (fun x => if x = 97 then cert69 else if x = 172 then cert510 else if x = 173 then cert512 else .leaf)
def cert514 : Cert := .pick 135 cert513
def cert515 : Cert := .pick 173 cert511
def cert516 : Cert := .leaf
def cert517 : Cert := .pick 172 cert516
def cert518 : Cert := .all (fun x => if x = 97 then cert365 else if x = 172 then cert515 else if x = 173 then cert517 else .leaf)
def cert519 : Cert := .pick 134 cert518
def cert520 : Cert := .pick 135 cert85
def cert521 : Cert := .pick 97 cert520
def cert522 : Cert := .all (fun x => if x = 97 then cert367 else if x = 135 then cert515 else if x = 173 then cert521 else .leaf)
def cert523 : Cert := .pick 134 cert522
def cert524 : Cert := .all (fun x => if x = 97 then cert370 else if x = 135 then cert517 else if x = 172 then cert521 else .leaf)
def cert525 : Cert := .pick 134 cert524
def cert526 : Cert := .all (fun x => if x = 97 then cert372 else if x = 134 then cert514 else if x = 135 then cert519 else if x = 172 then cert523 else if x = 173 then cert525 else .leaf)
def cert527 : Cert := .pick 114 cert526
def cert528 : Cert := .pick 96 cert527
def cert529 : Cert := .leaf
def cert530 : Cert := .pick 173 cert529
def cert531 : Cert := .leaf
def cert532 : Cert := .pick 172 cert531
def cert533 : Cert := .all (fun x => if x = 96 then cert4 else if x = 172 then cert530 else if x = 173 then cert532 else .leaf)
def cert534 : Cert := .pick 135 cert533
def cert535 : Cert := .pick 173 cert531
def cert536 : Cert := .leaf
def cert537 : Cert := .pick 172 cert536
def cert538 : Cert := .all (fun x => if x = 96 then cert9 else if x = 172 then cert535 else if x = 173 then cert537 else .leaf)
def cert539 : Cert := .pick 134 cert538
def cert540 : Cert := .leaf
def cert541 : Cert := .pick 135 cert540
def cert542 : Cert := .pick 96 cert541
def cert543 : Cert := .all (fun x => if x = 96 then cert12 else if x = 135 then cert535 else if x = 173 then cert542 else .leaf)
def cert544 : Cert := .pick 134 cert543
def cert545 : Cert := .all (fun x => if x = 96 then cert15 else if x = 135 then cert537 else if x = 172 then cert542 else .leaf)
def cert546 : Cert := .pick 134 cert545
def cert547 : Cert := .all (fun x => if x = 96 then cert17 else if x = 134 then cert534 else if x = 135 then cert539 else if x = 172 then cert544 else if x = 173 then cert546 else .leaf)
def cert548 : Cert := .pick 107 cert547
def cert549 : Cert := .pick 97 cert548
def cert550 : Cert := .pick 114 cert513
def cert551 : Cert := .leaf
def cert552 : Cert := .pick 173 cert551
def cert553 : Cert := .leaf
def cert554 : Cert := .pick 172 cert553
def cert555 : Cert := .all (fun x => if x = 97 then cert9 else if x = 172 then cert552 else if x = 173 then cert554 else .leaf)
def cert556 : Cert := .pick 107 cert555
def cert557 : Cert := .leaf
def cert558 : Cert := .pick 114 cert557
def cert559 : Cert := .pick 97 cert558
def cert560 : Cert := .all (fun x => if x = 97 then cert40 else if x = 114 then cert552 else if x = 173 then cert559 else .leaf)
def cert561 : Cert := .pick 107 cert560
def cert562 : Cert := .all (fun x => if x = 97 then cert42 else if x = 114 then cert554 else if x = 172 then cert559 else .leaf)
def cert563 : Cert := .pick 107 cert562
def cert564 : Cert := .all (fun x => if x = 97 then cert232 else if x = 107 then cert550 else if x = 114 then cert556 else if x = 172 then cert561 else if x = 173 then cert563 else .leaf)
def cert565 : Cert := .pick 135 cert564
def cert566 : Cert := .pick 96 cert565
def cert567 : Cert := .leaf
def cert568 : Cert := .pick 173 cert567
def cert569 : Cert := .leaf
def cert570 : Cert := .pick 172 cert569
def cert571 : Cert := .all (fun x => if x = 96 then cert69 else if x = 172 then cert568 else if x = 173 then cert570 else .leaf)
def cert572 : Cert := .pick 114 cert571
def cert573 : Cert := .pick 107 cert538
def cert574 : Cert := .pick 114 cert20
def cert575 : Cert := .pick 96 cert574
def cert576 : Cert := .all (fun x => if x = 96 then cert40 else if x = 114 then cert535 else if x = 173 then cert575 else .leaf)
def cert577 : Cert := .pick 107 cert576
def cert578 : Cert := .all (fun x => if x = 96 then cert42 else if x = 114 then cert537 else if x = 172 then cert575 else .leaf)
def cert579 : Cert := .pick 107 cert578
def cert580 : Cert := .all (fun x => if x = 96 then cert232 else if x = 107 then cert572 else if x = 114 then cert573 else if x = 172 then cert577 else if x = 173 then cert579 else .leaf)
def cert581 : Cert := .pick 134 cert580
def cert582 : Cert := .pick 97 cert581
def cert583 : Cert := .pick 173 cert553
def cert584 : Cert := .pick 97 cert541
def cert585 : Cert := .all (fun x => if x = 97 then cert25 else if x = 135 then cert583 else if x = 173 then cert584 else .leaf)
def cert586 : Cert := .pick 134 cert585
def cert587 : Cert := .pick 135 cert560
def cert588 : Cert := .pick 97 cert574
def cert589 : Cert := .all (fun x => if x = 97 then cert233 else if x = 114 then cert583 else if x = 173 then cert588 else .leaf)
def cert590 : Cert := .pick 134 cert589
def cert591 : Cert := .pick 135 cert557
def cert592 : Cert := .pick 134 cert20
def cert593 : Cert := .all (fun x => if x = 134 then cert591 else if x = 135 then cert592 else .leaf)
def cert594 : Cert := .pick 114 cert593
def cert595 : Cert := .pick 97 cert594
def cert596 : Cert := .all (fun x => if x = 97 then cert253 else if x = 114 then cert586 else if x = 134 then cert587 else if x = 135 then cert590 else if x = 173 then cert595 else .leaf)
def cert597 : Cert := .pick 107 cert596
def cert598 : Cert := .pick 96 cert597
def cert599 : Cert := .pick 107 cert557
def cert600 : Cert := .pick 97 cert599
def cert601 : Cert := .all (fun x => if x = 97 then cert477 else if x = 107 then cert512 else if x = 172 then cert600 else .leaf)
def cert602 : Cert := .pick 135 cert601
def cert603 : Cert := .pick 107 cert20
def cert604 : Cert := .pick 97 cert603
def cert605 : Cert := .all (fun x => if x = 97 then cert380 else if x = 107 then cert517 else if x = 172 then cert604 else .leaf)
def cert606 : Cert := .pick 134 cert605
def cert607 : Cert := .pick 107 cert593
def cert608 : Cert := .pick 97 cert607
def cert609 : Cert := .all (fun x => if x = 97 then cert391 else if x = 107 then cert525 else if x = 134 then cert602 else if x = 135 then cert606 else if x = 172 then cert608 else .leaf)
def cert610 : Cert := .pick 114 cert609
def cert611 : Cert := .pick 96 cert610
def cert612 : Cert := .all (fun x => if x = 96 then cert508 else if x = 97 then cert394 else if x = 107 then cert528 else if x = 114 then cert549 else if x = 134 then cert566 else if x = 135 then cert582 else if x = 172 then cert598 else if x = 173 then cert611 else .leaf)
def cert613 : Cert := .pick 115 cert612
def cert614 : Cert := .pick 106 cert30
def cert615 : Cert := .pick 106 cert375
def cert616 : Cert := .pick 114 cert108
def cert617 : Cert := .pick 106 cert253
def cert618 : Cert := .pick 114 cert124
def cert619 : Cert := .all (fun x => if x = 106 then cert493 else if x = 114 then cert614 else if x = 134 then cert615 else if x = 135 then cert616 else if x = 172 then cert617 else if x = 173 then cert618 else .leaf)
def cert620 : Cert := .pick 97 cert619
def cert621 : Cert := .leaf
def cert622 : Cert := .pick 173 cert621
def cert623 : Cert := .pick 172 cert79
def cert624 : Cert := .all (fun x => if x = 172 then cert622 else if x = 173 then cert623 else .leaf)
def cert625 : Cert := .pick 134 cert624
def cert626 : Cert := .pick 106 cert9
def cert627 : Cert := .pick 106 cert161
def cert628 : Cert := .pick 106 cert28
def cert629 : Cert := .all (fun x => if x = 106 then cert625 else if x = 134 then cert626 else if x = 172 then cert627 else if x = 173 then cert628 else .leaf)
def cert630 : Cert := .pick 97 cert629
def cert631 : Cert := .pick 96 cert95
def cert632 : Cert := .pick 97 cert624
def cert633 : Cert := .pick 96 cert83
def cert634 : Cert := .leaf
def cert635 : Cert := .pick 173 cert634
def cert636 : Cert := .pick 96 cert635
def cert637 : Cert := .leaf
def cert638 : Cert := .pick 172 cert637
def cert639 : Cert := .pick 96 cert638
def cert640 : Cert := .all (fun x => if x = 96 then cert632 else if x = 97 then cert633 else if x = 172 then cert636 else if x = 173 then cert639 else .leaf)
def cert641 : Cert := .pick 134 cert640
def cert642 : Cert := .pick 106 cert538
def cert643 : Cert := .pick 97 cert642
def cert644 : Cert := .pick 134 cert171
def cert645 : Cert := .pick 97 cert644
def cert646 : Cert := .all (fun x => if x = 97 then cert90 else if x = 134 then cert583 else if x = 173 then cert645 else .leaf)
def cert647 : Cert := .pick 106 cert646
def cert648 : Cert := .pick 96 cert647
def cert649 : Cert := .pick 96 cert644
def cert650 : Cert := .all (fun x => if x = 96 then cert28 else if x = 134 then cert537 else if x = 172 then cert649 else .leaf)
def cert651 : Cert := .pick 106 cert650
def cert652 : Cert := .pick 97 cert651
def cert653 : Cert := .all (fun x => if x = 96 then cert630 else if x = 97 then cert631 else if x = 106 then cert641 else if x = 134 then cert643 else if x = 172 then cert648 else if x = 173 then cert652 else .leaf)
def cert654 : Cert := .pick 135 cert653
def cert655 : Cert := .pick 97 cert9
def cert656 : Cert := .pick 97 cert40
def cert657 : Cert := .pick 97 cert42
def cert658 : Cert := .all (fun x => if x = 97 then cert321 else if x = 114 then cert655 else if x = 172 then cert656 else if x = 173 then cert657 else .leaf)
def cert659 : Cert := .pick 96 cert583
def cert660 : Cert := .pick 97 cert537
def cert661 : Cert := .all (fun x => if x = 96 then cert655 else if x = 97 then cert445 else if x = 172 then cert659 else if x = 173 then cert660 else .leaf)
def cert662 : Cert := .pick 96 cert589
def cert663 : Cert := .pick 97 cert578
def cert664 : Cert := .all (fun x => if x = 96 then cert658 else if x = 97 then cert450 else if x = 114 then cert661 else if x = 172 then cert662 else if x = 173 then cert663 else .leaf)
def cert665 : Cert := .pick 135 cert664
def cert666 : Cert := .pick 106 cert665
def cert667 : Cert := .pick 106 cert293
def cert668 : Cert := .pick 97 cert69
def cert669 : Cert := .pick 97 cert104
def cert670 : Cert := .pick 97 cert106
def cert671 : Cert := .all (fun x => if x = 97 then cert667 else if x = 106 then cert668 else if x = 172 then cert669 else if x = 173 then cert670 else .leaf)
def cert672 : Cert := .pick 96 cert365
def cert673 : Cert := .pick 96 cert397
def cert674 : Cert := .pick 96 cert399
def cert675 : Cert := .all (fun x => if x = 96 then cert667 else if x = 106 then cert672 else if x = 172 then cert673 else if x = 173 then cert674 else .leaf)
def cert676 : Cert := .pick 96 cert515
def cert677 : Cert := .pick 96 cert517
def cert678 : Cert := .all (fun x => if x = 96 then cert668 else if x = 97 then cert672 else if x = 172 then cert676 else if x = 173 then cert677 else .leaf)
def cert679 : Cert := .pick 106 cert349
def cert680 : Cert := .pick 97 cert679
def cert681 : Cert := .all (fun x => if x = 97 then cert397 else if x = 106 then cert515 else if x = 173 then cert680 else .leaf)
def cert682 : Cert := .pick 96 cert681
def cert683 : Cert := .all (fun x => if x = 97 then cert399 else if x = 106 then cert517 else if x = 172 then cert680 else .leaf)
def cert684 : Cert := .pick 96 cert683
def cert685 : Cert := .all (fun x => if x = 96 then cert671 else if x = 97 then cert675 else if x = 106 then cert678 else if x = 172 then cert682 else if x = 173 then cert684 else .leaf)
def cert686 : Cert := .pick 134 cert685
def cert687 : Cert := .pick 114 cert686
def cert688 : Cert := .pick 106 cert20
def cert689 : Cert := .pick 97 cert688
def cert690 : Cert := .all (fun x => if x = 97 then cert104 else if x = 106 then cert510 else if x = 173 then cert689 else .leaf)
def cert691 : Cert := .pick 135 cert690
def cert692 : Cert := .pick 134 cert681
def cert693 : Cert := .pick 134 cert349
def cert694 : Cert := .all (fun x => if x = 134 then cert340 else if x = 135 then cert693 else .leaf)
def cert695 : Cert := .pick 106 cert694
def cert696 : Cert := .pick 97 cert695
def cert697 : Cert := .all (fun x => if x = 97 then cert403 else if x = 106 then cert523 else if x = 134 then cert691 else if x = 135 then cert692 else if x = 173 then cert696 else .leaf)
def cert698 : Cert := .pick 114 cert697
def cert699 : Cert := .pick 96 cert698
def cert700 : Cert := .all (fun x => if x = 97 then cert106 else if x = 106 then cert512 else if x = 172 then cert689 else .leaf)
def cert701 : Cert := .pick 135 cert700
def cert702 : Cert := .pick 134 cert683
def cert703 : Cert := .all (fun x => if x = 97 then cert408 else if x = 106 then cert525 else if x = 134 then cert701 else if x = 135 then cert702 else if x = 172 then cert696 else .leaf)
def cert704 : Cert := .pick 114 cert703
def cert705 : Cert := .pick 96 cert704
def cert706 : Cert := .all (fun x => if x = 96 then cert620 else if x = 97 then cert411 else if x = 106 then cert528 else if x = 114 then cert654 else if x = 134 then cert666 else if x = 135 then cert687 else if x = 172 then cert699 else if x = 173 then cert705 else .leaf)
def cert707 : Cert := .pick 115 cert706
def cert708 : Cert := .pick 97 cert17
def cert709 : Cert := .pick 97 cert133
def cert710 : Cert := .pick 97 cert138
def cert711 : Cert := .pick 97 cert145
def cert712 : Cert := .pick 97 cert149
def cert713 : Cert := .all (fun x => if x = 97 then cert412 else if x = 106 then cert708 else if x = 134 then cert709 else if x = 135 then cert710 else if x = 172 then cert711 else if x = 173 then cert712 else .leaf)
def cert714 : Cert := .pick 135 cert555
def cert715 : Cert := .pick 96 cert714
def cert716 : Cert := .pick 97 cert539
def cert717 : Cert := .pick 96 cert586
def cert718 : Cert := .pick 134 cert540
def cert719 : Cert := .pick 97 cert718
def cert720 : Cert := .all (fun x => if x = 97 then cert28 else if x = 134 then cert554 else if x = 172 then cert719 else .leaf)
def cert721 : Cert := .pick 135 cert720
def cert722 : Cert := .pick 96 cert721
def cert723 : Cert := .all (fun x => if x = 96 then cert708 else if x = 97 then cert413 else if x = 134 then cert715 else if x = 135 then cert716 else if x = 172 then cert717 else if x = 173 then cert722 else .leaf)
def cert724 : Cert := .pick 106 cert307
def cert725 : Cert := .pick 97 cert4
def cert726 : Cert := .pick 97 cert129
def cert727 : Cert := .pick 97 cert131
def cert728 : Cert := .all (fun x => if x = 97 then cert724 else if x = 106 then cert725 else if x = 172 then cert726 else if x = 173 then cert727 else .leaf)
def cert729 : Cert := .pick 96 cert9
def cert730 : Cert := .pick 96 cert134
def cert731 : Cert := .pick 96 cert136
def cert732 : Cert := .all (fun x => if x = 96 then cert724 else if x = 106 then cert729 else if x = 172 then cert730 else if x = 173 then cert731 else .leaf)
def cert733 : Cert := .pick 96 cert552
def cert734 : Cert := .pick 96 cert554
def cert735 : Cert := .all (fun x => if x = 96 then cert725 else if x = 97 then cert729 else if x = 172 then cert733 else if x = 173 then cert734 else .leaf)
def cert736 : Cert := .leaf
def cert737 : Cert := .pick 106 cert736
def cert738 : Cert := .pick 97 cert737
def cert739 : Cert := .all (fun x => if x = 97 then cert134 else if x = 106 then cert552 else if x = 173 then cert738 else .leaf)
def cert740 : Cert := .pick 96 cert739
def cert741 : Cert := .all (fun x => if x = 97 then cert136 else if x = 106 then cert554 else if x = 172 then cert738 else .leaf)
def cert742 : Cert := .pick 96 cert741
def cert743 : Cert := .all (fun x => if x = 96 then cert728 else if x = 97 then cert732 else if x = 106 then cert735 else if x = 172 then cert740 else if x = 173 then cert742 else .leaf)
def cert744 : Cert := .pick 135 cert743
def cert745 : Cert := .pick 97 cert134
def cert746 : Cert := .pick 97 cert136
def cert747 : Cert := .all (fun x => if x = 97 then cert437 else if x = 106 then cert655 else if x = 172 then cert745 else if x = 173 then cert746 else .leaf)
def cert748 : Cert := .leaf
def cert749 : Cert := .pick 106 cert748
def cert750 : Cert := .pick 97 cert749
def cert751 : Cert := .all (fun x => if x = 97 then cert451 else if x = 106 then cert583 else if x = 173 then cert750 else .leaf)
def cert752 : Cert := .pick 96 cert751
def cert753 : Cert := .pick 96 cert749
def cert754 : Cert := .all (fun x => if x = 96 then cert136 else if x = 106 then cert537 else if x = 172 then cert753 else .leaf)
def cert755 : Cert := .pick 97 cert754
def cert756 : Cert := .all (fun x => if x = 96 then cert747 else if x = 97 then cert454 else if x = 106 then cert661 else if x = 172 then cert752 else if x = 173 then cert755 else .leaf)
def cert757 : Cert := .pick 134 cert756
def cert758 : Cert := .leaf
def cert759 : Cert := .pick 173 cert758
def cert760 : Cert := .pick 135 cert736
def cert761 : Cert := .all (fun x => if x = 135 then cert759 else if x = 173 then cert760 else .leaf)
def cert762 : Cert := .pick 106 cert761
def cert763 : Cert := .pick 97 cert762
def cert764 : Cert := .pick 134 cert748
def cert765 : Cert := .all (fun x => if x = 134 then cert759 else if x = 173 then cert764 else .leaf)
def cert766 : Cert := .pick 106 cert765
def cert767 : Cert := .pick 97 cert766
def cert768 : Cert := .all (fun x => if x = 134 then cert760 else if x = 135 then cert764 else .leaf)
def cert769 : Cert := .pick 106 cert768
def cert770 : Cert := .pick 97 cert769
def cert771 : Cert := .all (fun x => if x = 97 then cert423 else if x = 106 then cert586 else if x = 134 then cert763 else if x = 135 then cert767 else if x = 173 then cert770 else .leaf)
def cert772 : Cert := .pick 96 cert771
def cert773 : Cert := .leaf
def cert774 : Cert := .pick 172 cert773
def cert775 : Cert := .all (fun x => if x = 135 then cert774 else if x = 172 then cert760 else .leaf)
def cert776 : Cert := .pick 106 cert775
def cert777 : Cert := .pick 96 cert776
def cert778 : Cert := .all (fun x => if x = 134 then cert774 else if x = 172 then cert764 else .leaf)
def cert779 : Cert := .pick 106 cert778
def cert780 : Cert := .pick 96 cert779
def cert781 : Cert := .pick 96 cert769
def cert782 : Cert := .all (fun x => if x = 96 then cert149 else if x = 106 then cert546 else if x = 134 then cert777 else if x = 135 then cert780 else if x = 172 then cert781 else .leaf)
def cert783 : Cert := .pick 97 cert782
def cert784 : Cert := .all (fun x => if x = 96 then cert713 else if x = 97 then cert433 else if x = 106 then cert723 else if x = 134 then cert744 else if x = 135 then cert757 else if x = 172 then cert772 else if x = 173 then cert783 else .leaf)
def cert785 : Cert := .pick 115 cert784
def cert786 : Cert := .pick 107 cert785
def cert787 : Cert := .pick 97 cert211
def cert788 : Cert := .pick 173 cert748
def cert789 : Cert := .pick 172 cert621
def cert790 : Cert := .all (fun x => if x = 172 then cert788 else if x = 173 then cert789 else .leaf)
def cert791 : Cert := .pick 134 cert790
def cert792 : Cert := .pick 114 cert311
def cert793 : Cert := .leaf
def cert794 : Cert := .pick 173 cert793
def cert795 : Cert := .pick 114 cert794
def cert796 : Cert := .leaf
def cert797 : Cert := .pick 172 cert796
def cert798 : Cert := .pick 114 cert797
def cert799 : Cert := .all (fun x => if x = 114 then cert791 else if x = 134 then cert792 else if x = 172 then cert795 else if x = 173 then cert798 else .leaf)
def cert800 : Cert := .pick 106 cert799
def cert801 : Cert := .pick 96 cert180
def cert802 : Cert := .pick 106 cert790
def cert803 : Cert := .pick 96 cert169
def cert804 : Cert := .leaf
def cert805 : Cert := .pick 173 cert804
def cert806 : Cert := .pick 96 cert805
def cert807 : Cert := .leaf
def cert808 : Cert := .pick 172 cert807
def cert809 : Cert := .pick 96 cert808
def cert810 : Cert := .all (fun x => if x = 96 then cert802 else if x = 106 then cert803 else if x = 172 then cert806 else if x = 173 then cert809 else .leaf)
def cert811 : Cert := .pick 134 cert810
def cert812 : Cert := .pick 114 cert454
def cert813 : Cert := .pick 106 cert305
def cert814 : Cert := .all (fun x => if x = 106 then cert592 else if x = 134 then cert813 else .leaf)
def cert815 : Cert := .all (fun x => if x = 96 then cert592 else if x = 134 then cert443 else .leaf)
def cert816 : Cert := .all (fun x => if x = 96 then cert813 else if x = 106 then cert443 else .leaf)
def cert817 : Cert := .all (fun x => if x = 96 then cert814 else if x = 106 then cert815 else if x = 134 then cert816 else .leaf)
def cert818 : Cert := .pick 173 cert817
def cert819 : Cert := .pick 114 cert818
def cert820 : Cert := .pick 114 cert349
def cert821 : Cert := .pick 106 cert621
def cert822 : Cert := .all (fun x => if x = 106 then cert820 else if x = 114 then cert821 else .leaf)
def cert823 : Cert := .pick 96 cert167
def cert824 : Cert := .all (fun x => if x = 96 then cert820 else if x = 114 then cert823 else .leaf)
def cert825 : Cert := .all (fun x => if x = 96 then cert821 else if x = 106 then cert823 else .leaf)
def cert826 : Cert := .all (fun x => if x = 96 then cert822 else if x = 106 then cert824 else if x = 114 then cert825 else .leaf)
def cert827 : Cert := .pick 172 cert826
def cert828 : Cert := .pick 134 cert827
def cert829 : Cert := .all (fun x => if x = 96 then cert800 else if x = 106 then cert801 else if x = 114 then cert811 else if x = 134 then cert812 else if x = 172 then cert819 else if x = 173 then cert828 else .leaf)
def cert830 : Cert := .pick 107 cert829
def cert831 : Cert := .pick 114 cert83
def cert832 : Cert := .pick 96 cert311
def cert833 : Cert := .pick 96 cert333
def cert834 : Cert := .pick 96 cert336
def cert835 : Cert := .all (fun x => if x = 96 then cert831 else if x = 114 then cert832 else if x = 172 then cert833 else if x = 173 then cert834 else .leaf)
def cert836 : Cert := .pick 134 cert835
def cert837 : Cert := .leaf
def cert838 : Cert := .pick 173 cert837
def cert839 : Cert := .leaf
def cert840 : Cert := .pick 172 cert839
def cert841 : Cert := .all (fun x => if x = 107 then cert311 else if x = 172 then cert838 else if x = 173 then cert840 else .leaf)
def cert842 : Cert := .pick 134 cert841
def cert843 : Cert := .pick 96 cert842
def cert844 : Cert := .pick 114 cert538
def cert845 : Cert := .pick 107 cert844
def cert846 : Cert := .all (fun x => if x = 96 then cert161 else if x = 134 then cert535 else if x = 173 then cert649 else .leaf)
def cert847 : Cert := .pick 114 cert846
def cert848 : Cert := .pick 107 cert847
def cert849 : Cert := .pick 114 cert650
def cert850 : Cert := .pick 107 cert849
def cert851 : Cert := .all (fun x => if x = 96 then cert165 else if x = 107 then cert836 else if x = 114 then cert843 else if x = 134 then cert845 else if x = 172 then cert848 else if x = 173 then cert850 else .leaf)
def cert852 : Cert := .pick 97 cert851
def cert853 : Cert := .leaf
def cert854 : Cert := .pick 173 cert853
def cert855 : Cert := .pick 106 cert854
def cert856 : Cert := .pick 106 cert178
def cert857 : Cert := .all (fun x => if x = 106 then cert831 else if x = 114 then cert183 else if x = 172 then cert855 else if x = 173 then cert856 else .leaf)
def cert858 : Cert := .pick 97 cert857
def cert859 : Cert := .pick 173 cert81
def cert860 : Cert := .leaf
def cert861 : Cert := .pick 172 cert860
def cert862 : Cert := .all (fun x => if x = 172 then cert859 else if x = 173 then cert861 else .leaf)
def cert863 : Cert := .pick 114 cert862
def cert864 : Cert := .pick 173 cert167
def cert865 : Cert := .pick 172 cert284
def cert866 : Cert := .all (fun x => if x = 172 then cert864 else if x = 173 then cert865 else .leaf)
def cert867 : Cert := .pick 106 cert866
def cert868 : Cert := .pick 173 cert177
def cert869 : Cert := .pick 106 cert868
def cert870 : Cert := .leaf
def cert871 : Cert := .pick 172 cert870
def cert872 : Cert := .pick 106 cert871
def cert873 : Cert := .all (fun x => if x = 106 then cert863 else if x = 114 then cert867 else if x = 172 then cert869 else if x = 173 then cert872 else .leaf)
def cert874 : Cert := .pick 96 cert873
def cert875 : Cert := .pick 97 cert311
def cert876 : Cert := .pick 97 cert333
def cert877 : Cert := .pick 97 cert336
def cert878 : Cert := .all (fun x => if x = 97 then cert863 else if x = 114 then cert875 else if x = 172 then cert876 else if x = 173 then cert877 else .leaf)
def cert879 : Cert := .pick 96 cert878
def cert880 : Cert := .leaf
def cert881 : Cert := .pick 173 cert880
def cert882 : Cert := .pick 97 cert881
def cert883 : Cert := .pick 172 cert97
def cert884 : Cert := .pick 97 cert883
def cert885 : Cert := .all (fun x => if x = 97 then cert867 else if x = 106 then cert875 else if x = 172 then cert882 else if x = 173 then cert884 else .leaf)
def cert886 : Cert := .pick 96 cert885
def cert887 : Cert := .pick 97 cert305
def cert888 : Cert := .all (fun x => if x = 97 then cert202 else if x = 114 then cert887 else .leaf)
def cert889 : Cert := .all (fun x => if x = 97 then cert205 else if x = 106 then cert887 else .leaf)
def cert890 : Cert := .all (fun x => if x = 97 then cert206 else if x = 106 then cert888 else if x = 114 then cert889 else .leaf)
def cert891 : Cert := .pick 173 cert890
def cert892 : Cert := .pick 96 cert891
def cert893 : Cert := .pick 114 cert860
def cert894 : Cert := .pick 106 cert284
def cert895 : Cert := .all (fun x => if x = 106 then cert893 else if x = 114 then cert894 else .leaf)
def cert896 : Cert := .pick 97 cert60
def cert897 : Cert := .all (fun x => if x = 97 then cert893 else if x = 114 then cert896 else .leaf)
def cert898 : Cert := .all (fun x => if x = 97 then cert894 else if x = 106 then cert896 else .leaf)
def cert899 : Cert := .all (fun x => if x = 97 then cert895 else if x = 106 then cert897 else if x = 114 then cert898 else .leaf)
def cert900 : Cert := .pick 172 cert899
def cert901 : Cert := .pick 96 cert900
def cert902 : Cert := .all (fun x => if x = 96 then cert858 else if x = 97 then cert874 else if x = 106 then cert879 else if x = 114 then cert886 else if x = 172 then cert892 else if x = 173 then cert901 else .leaf)
def cert903 : Cert := .pick 134 cert902
def cert904 : Cert := .pick 97 cert190
def cert905 : Cert := .pick 107 cert169
def cert906 : Cert := .pick 173 cert187
def cert907 : Cert := .pick 106 cert906
def cert908 : Cert := .leaf
def cert909 : Cert := .pick 172 cert908
def cert910 : Cert := .pick 106 cert909
def cert911 : Cert := .all (fun x => if x = 106 then cert905 else if x = 107 then cert867 else if x = 172 then cert907 else if x = 173 then cert910 else .leaf)
def cert912 : Cert := .pick 96 cert911
def cert913 : Cert := .pick 97 cert838
def cert914 : Cert := .pick 97 cert840
def cert915 : Cert := .all (fun x => if x = 97 then cert905 else if x = 107 then cert875 else if x = 172 then cert913 else if x = 173 then cert914 else .leaf)
def cert916 : Cert := .pick 96 cert915
def cert917 : Cert := .leaf
def cert918 : Cert := .pick 107 cert917
def cert919 : Cert := .pick 106 cert918
def cert920 : Cert := .all (fun x => if x = 106 then cert838 else if x = 107 then cert881 else if x = 173 then cert919 else .leaf)
def cert921 : Cert := .pick 97 cert920
def cert922 : Cert := .pick 96 cert921
def cert923 : Cert := .all (fun x => if x = 106 then cert840 else if x = 107 then cert883 else if x = 172 then cert919 else .leaf)
def cert924 : Cert := .pick 97 cert923
def cert925 : Cert := .pick 96 cert924
def cert926 : Cert := .all (fun x => if x = 96 then cert904 else if x = 97 then cert912 else if x = 106 then cert916 else if x = 107 then cert886 else if x = 172 then cert922 else if x = 173 then cert925 else .leaf)
def cert927 : Cert := .pick 134 cert926
def cert928 : Cert := .pick 114 cert756
def cert929 : Cert := .pick 107 cert928
def cert930 : Cert := .pick 107 cert846
def cert931 : Cert := .pick 173 cert536
def cert932 : Cert := .leaf
def cert933 : Cert := .pick 134 cert932
def cert934 : Cert := .pick 96 cert933
def cert935 : Cert := .all (fun x => if x = 96 then cert90 else if x = 134 then cert931 else if x = 173 then cert934 else .leaf)
def cert936 : Cert := .pick 106 cert935
def cert937 : Cert := .pick 107 cert748
def cert938 : Cert := .pick 96 cert937
def cert939 : Cert := .all (fun x => if x = 96 then cert238 else if x = 107 then cert931 else if x = 173 then cert938 else .leaf)
def cert940 : Cert := .pick 106 cert939
def cert941 : Cert := .all (fun x => if x = 107 then cert933 else if x = 134 then cert937 else .leaf)
def cert942 : Cert := .pick 106 cert941
def cert943 : Cert := .pick 96 cert942
def cert944 : Cert := .all (fun x => if x = 96 then cert200 else if x = 106 then cert930 else if x = 107 then cert936 else if x = 134 then cert940 else if x = 173 then cert943 else .leaf)
def cert945 : Cert := .pick 114 cert944
def cert946 : Cert := .pick 97 cert945
def cert947 : Cert := .leaf
def cert948 : Cert := .pick 114 cert947
def cert949 : Cert := .pick 107 cert621
def cert950 : Cert := .all (fun x => if x = 107 then cert948 else if x = 114 then cert949 else .leaf)
def cert951 : Cert := .pick 106 cert950
def cert952 : Cert := .pick 97 cert204
def cert953 : Cert := .pick 97 cert206
def cert954 : Cert := .pick 97 cert207
def cert955 : Cert := .all (fun x => if x = 97 then cert951 else if x = 106 then cert952 else if x = 107 then cert953 else if x = 114 then cert954 else .leaf)
def cert956 : Cert := .pick 107 cert167
def cert957 : Cert := .all (fun x => if x = 107 then cert893 else if x = 114 then cert956 else .leaf)
def cert958 : Cert := .pick 96 cert957
def cert959 : Cert := .pick 96 cert895
def cert960 : Cert := .all (fun x => if x = 106 then cert956 else if x = 107 then cert894 else .leaf)
def cert961 : Cert := .pick 96 cert960
def cert962 : Cert := .all (fun x => if x = 96 then cert951 else if x = 106 then cert958 else if x = 107 then cert959 else if x = 114 then cert961 else .leaf)
def cert963 : Cert := .pick 96 cert897
def cert964 : Cert := .all (fun x => if x = 97 then cert956 else if x = 107 then cert896 else .leaf)
def cert965 : Cert := .pick 96 cert964
def cert966 : Cert := .all (fun x => if x = 96 then cert952 else if x = 97 then cert958 else if x = 107 then cert963 else if x = 114 then cert965 else .leaf)
def cert967 : Cert := .pick 96 cert898
def cert968 : Cert := .all (fun x => if x = 96 then cert953 else if x = 97 then cert959 else if x = 106 then cert963 else if x = 114 then cert967 else .leaf)
def cert969 : Cert := .all (fun x => if x = 96 then cert954 else if x = 97 then cert961 else if x = 106 then cert965 else if x = 107 then cert967 else .leaf)
def cert970 : Cert := .all (fun x => if x = 96 then cert955 else if x = 97 then cert962 else if x = 106 then cert966 else if x = 107 then cert968 else if x = 114 then cert969 else .leaf)
def cert971 : Cert := .pick 172 cert970
def cert972 : Cert := .pick 134 cert971
def cert973 : Cert := .all (fun x => if x = 96 then cert787 else if x = 97 then cert830 else if x = 106 then cert852 else if x = 107 then cert903 else if x = 114 then cert927 else if x = 134 then cert929 else if x = 172 then cert946 else if x = 173 then cert972 else .leaf)
def cert974 : Cert := .pick 135 cert973
def cert975 : Cert := .pick 115 cert307
def cert976 : Cert := .leaf
def cert977 : Cert := .pick 173 cert976
def cert978 : Cert := .pick 114 cert977
def cert979 : Cert := .leaf
def cert980 : Cert := .pick 172 cert979
def cert981 : Cert := .pick 114 cert980
def cert982 : Cert := .all (fun x => if x = 114 then cert975 else if x = 115 then cert792 else if x = 172 then cert978 else if x = 173 then cert981 else .leaf)
def cert983 : Cert := .pick 106 cert982
def cert984 : Cert := .pick 97 cert216
def cert985 : Cert := .pick 97 cert217
def cert986 : Cert := .pick 97 cert192
def cert987 : Cert := .pick 97 cert222
def cert988 : Cert := .pick 97 cert224
def cert989 : Cert := .all (fun x => if x = 97 then cert983 else if x = 106 then cert984 else if x = 114 then cert985 else if x = 115 then cert986 else if x = 172 then cert987 else if x = 173 then cert988 else .leaf)
def cert990 : Cert := .pick 115 cert9
def cert991 : Cert := .pick 173 cert34
def cert992 : Cert := .pick 114 cert991
def cert993 : Cert := .pick 115 cert42
def cert994 : Cert := .all (fun x => if x = 114 then cert990 else if x = 115 then cert175 else if x = 172 then cert992 else if x = 173 then cert993 else .leaf)
def cert995 : Cert := .pick 96 cert994
def cert996 : Cert := .pick 115 cert137
def cert997 : Cert := .pick 96 cert996
def cert998 : Cert := .pick 115 cert242
def cert999 : Cert := .pick 106 cert998
def cert1000 : Cert := .all (fun x => if x = 106 then cert991 else if x = 115 then cert451 else if x = 173 then cert999 else .leaf)
def cert1001 : Cert := .pick 114 cert1000
def cert1002 : Cert := .pick 96 cert1001
def cert1003 : Cert := .pick 115 cert248
def cert1004 : Cert := .pick 96 cert1003
def cert1005 : Cert := .all (fun x => if x = 96 then cert983 else if x = 106 then cert995 else if x = 114 then cert997 else if x = 115 then cert812 else if x = 172 then cert1002 else if x = 173 then cert1004 else .leaf)
def cert1006 : Cert := .pick 115 cert555
def cert1007 : Cert := .pick 96 cert1006
def cert1008 : Cert := .pick 97 cert844
def cert1009 : Cert := .pick 115 cert557
def cert1010 : Cert := .pick 97 cert1009
def cert1011 : Cert := .all (fun x => if x = 97 then cert991 else if x = 115 then cert583 else if x = 173 then cert1010 else .leaf)
def cert1012 : Cert := .pick 114 cert1011
def cert1013 : Cert := .pick 96 cert1012
def cert1014 : Cert := .pick 115 cert562
def cert1015 : Cert := .pick 96 cert1014
def cert1016 : Cert := .all (fun x => if x = 96 then cert984 else if x = 97 then cert995 else if x = 114 then cert1007 else if x = 115 then cert1008 else if x = 172 then cert1013 else if x = 173 then cert1015 else .leaf)
def cert1017 : Cert := .pick 115 cert743
def cert1018 : Cert := .pick 115 cert739
def cert1019 : Cert := .pick 114 cert751
def cert1020 : Cert := .pick 115 cert736
def cert1021 : Cert := .pick 114 cert748
def cert1022 : Cert := .all (fun x => if x = 114 then cert1020 else if x = 115 then cert1021 else .leaf)
def cert1023 : Cert := .pick 106 cert1022
def cert1024 : Cert := .pick 97 cert1023
def cert1025 : Cert := .all (fun x => if x = 97 then cert1001 else if x = 106 then cert1012 else if x = 114 then cert1018 else if x = 115 then cert1019 else if x = 173 then cert1024 else .leaf)
def cert1026 : Cert := .pick 96 cert1025
def cert1027 : Cert := .pick 96 cert1009
def cert1028 : Cert := .all (fun x => if x = 96 then cert35 else if x = 115 then cert537 else if x = 172 then cert1027 else .leaf)
def cert1029 : Cert := .pick 114 cert1028
def cert1030 : Cert := .pick 96 cert737
def cert1031 : Cert := .all (fun x => if x = 96 then cert131 else if x = 106 then cert532 else if x = 172 then cert1030 else .leaf)
def cert1032 : Cert := .pick 115 cert1031
def cert1033 : Cert := .pick 114 cert754
def cert1034 : Cert := .pick 96 cert1023
def cert1035 : Cert := .all (fun x => if x = 96 then cert224 else if x = 106 then cert1029 else if x = 114 then cert1032 else if x = 115 then cert1033 else if x = 172 then cert1034 else .leaf)
def cert1036 : Cert := .pick 97 cert1035
def cert1037 : Cert := .all (fun x => if x = 96 then cert989 else if x = 97 then cert1005 else if x = 106 then cert1016 else if x = 114 then cert1017 else if x = 115 then cert928 else if x = 172 then cert1026 else if x = 173 then cert1036 else .leaf)
def cert1038 : Cert := .pick 135 cert1037
def cert1039 : Cert := .pick 107 cert1038
def cert1040 : Cert := .pick 172 cert557
def cert1041 : Cert := .all (fun x => if x = 134 then cert1040 else if x = 172 then cert140 else .leaf)
def cert1042 : Cert := .pick 115 cert1041
def cert1043 : Cert := .pick 114 cert23
def cert1044 : Cert := .all (fun x => if x = 114 then cert1009 else if x = 115 then cert574 else .leaf)
def cert1045 : Cert := .pick 172 cert1044
def cert1046 : Cert := .pick 114 cert49
def cert1047 : Cert := .all (fun x => if x = 114 then cert1042 else if x = 115 then cert1043 else if x = 134 then cert1045 else if x = 172 then cert1046 else .leaf)
def cert1048 : Cert := .pick 107 cert1047
def cert1049 : Cert := .pick 115 cert23
def cert1050 : Cert := .all (fun x => if x = 114 then cert933 else if x = 134 then cert820 else .leaf)
def cert1051 : Cert := .pick 172 cert1050
def cert1052 : Cert := .pick 115 cert20
def cert1053 : Cert := .all (fun x => if x = 114 then cert1052 else if x = 115 then cert820 else .leaf)
def cert1054 : Cert := .pick 172 cert1053
def cert1055 : Cert := .pick 115 cert54
def cert1056 : Cert := .all (fun x => if x = 114 then cert1049 else if x = 115 then cert1051 else if x = 134 then cert1054 else if x = 172 then cert1055 else .leaf)
def cert1057 : Cert := .pick 106 cert1056
def cert1058 : Cert := .pick 172 cert941
def cert1059 : Cert := .all (fun x => if x = 107 then cert1052 else if x = 115 then cert937 else .leaf)
def cert1060 : Cert := .pick 172 cert1059
def cert1061 : Cert := .pick 115 cert256
def cert1062 : Cert := .all (fun x => if x = 107 then cert1049 else if x = 115 then cert1058 else if x = 134 then cert1060 else if x = 172 then cert1061 else .leaf)
def cert1063 : Cert := .pick 106 cert1062
def cert1064 : Cert := .all (fun x => if x = 106 then cert644 else if x = 134 then cert749 else .leaf)
def cert1065 : Cert := .pick 172 cert1064
def cert1066 : Cert := .all (fun x => if x = 106 then cert574 else if x = 114 then cert749 else .leaf)
def cert1067 : Cert := .pick 172 cert1066
def cert1068 : Cert := .pick 114 cert147
def cert1069 : Cert := .all (fun x => if x = 106 then cert1043 else if x = 114 then cert1065 else if x = 134 then cert1067 else if x = 172 then cert1068 else .leaf)
def cert1070 : Cert := .pick 107 cert1069
def cert1071 : Cert := .pick 107 cert1044
def cert1072 : Cert := .pick 106 cert1053
def cert1073 : Cert := .pick 106 cert1059
def cert1074 : Cert := .all (fun x => if x = 107 then cert820 else if x = 114 then cert937 else .leaf)
def cert1075 : Cert := .pick 106 cert1074
def cert1076 : Cert := .all (fun x => if x = 106 then cert1071 else if x = 107 then cert1072 else if x = 114 then cert1073 else if x = 115 then cert1075 else .leaf)
def cert1077 : Cert := .pick 172 cert1076
def cert1078 : Cert := .pick 115 cert2
def cert1079 : Cert := .all (fun x => if x = 114 then cert1078 else if x = 115 then cert173 else .leaf)
def cert1080 : Cert := .pick 115 cert130
def cert1081 : Cert := .pick 114 cert135
def cert1082 : Cert := .all (fun x => if x = 106 then cert1079 else if x = 114 then cert1080 else if x = 115 then cert1081 else .leaf)
def cert1083 : Cert := .pick 134 cert1082
def cert1084 : Cert := .pick 107 cert1083
def cert1085 : Cert := .all (fun x => if x = 106 then cert1048 else if x = 107 then cert1057 else if x = 114 then cert1063 else if x = 115 then cert1070 else if x = 134 then cert1077 else if x = 172 then cert1084 else .leaf)
def cert1086 : Cert := .pick 97 cert1085
def cert1087 : Cert := .leaf
def cert1088 : Cert := .pick 172 cert1087
def cert1089 : Cert := .pick 134 cert286
def cert1090 : Cert := .all (fun x => if x = 134 then cert1088 else if x = 172 then cert1089 else .leaf)
def cert1091 : Cert := .pick 114 cert1090
def cert1092 : Cert := .pick 172 cert242
def cert1093 : Cert := .pick 134 cert305
def cert1094 : Cert := .all (fun x => if x = 134 then cert1092 else if x = 172 then cert1093 else .leaf)
def cert1095 : Cert := .pick 107 cert1094
def cert1096 : Cert := .pick 114 cert1087
def cert1097 : Cert := .all (fun x => if x = 107 then cert1096 else if x = 114 then cert478 else .leaf)
def cert1098 : Cert := .pick 172 cert1097
def cert1099 : Cert := .pick 134 cert345
def cert1100 : Cert := .all (fun x => if x = 107 then cert1091 else if x = 114 then cert1095 else if x = 134 then cert1098 else if x = 172 then cert1099 else .leaf)
def cert1101 : Cert := .pick 106 cert1100
def cert1102 : Cert := .leaf
def cert1103 : Cert := .pick 172 cert1102
def cert1104 : Cert := .all (fun x => if x = 134 then cert1103 else if x = 172 then cert119 else .leaf)
def cert1105 : Cert := .pick 114 cert1104
def cert1106 : Cert := .pick 107 cert23
def cert1107 : Cert := .pick 114 cert1102
def cert1108 : Cert := .all (fun x => if x = 107 then cert1107 else if x = 114 then cert603 else .leaf)
def cert1109 : Cert := .pick 172 cert1108
def cert1110 : Cert := .pick 107 cert54
def cert1111 : Cert := .all (fun x => if x = 107 then cert1105 else if x = 114 then cert1106 else if x = 134 then cert1109 else if x = 172 then cert1110 else .leaf)
def cert1112 : Cert := .pick 96 cert1111
def cert1113 : Cert := .leaf
def cert1114 : Cert := .pick 134 cert1113
def cert1115 : Cert := .all (fun x => if x = 106 then cert1114 else if x = 134 then cert679 else .leaf)
def cert1116 : Cert := .pick 172 cert1115
def cert1117 : Cert := .all (fun x => if x = 106 then cert1107 else if x = 114 then cert679 else .leaf)
def cert1118 : Cert := .pick 172 cert1117
def cert1119 : Cert := .pick 114 cert122
def cert1120 : Cert := .all (fun x => if x = 106 then cert1105 else if x = 114 then cert1116 else if x = 134 then cert1118 else if x = 172 then cert1119 else .leaf)
def cert1121 : Cert := .pick 96 cert1120
def cert1122 : Cert := .all (fun x => if x = 106 then cert603 else if x = 107 then cert679 else .leaf)
def cert1123 : Cert := .pick 172 cert1122
def cert1124 : Cert := .pick 107 cert147
def cert1125 : Cert := .all (fun x => if x = 106 then cert1106 else if x = 107 then cert1116 else if x = 134 then cert1123 else if x = 172 then cert1124 else .leaf)
def cert1126 : Cert := .pick 96 cert1125
def cert1127 : Cert := .pick 106 cert1097
def cert1128 : Cert := .pick 96 cert1108
def cert1129 : Cert := .pick 96 cert1117
def cert1130 : Cert := .pick 96 cert1122
def cert1131 : Cert := .all (fun x => if x = 96 then cert1127 else if x = 106 then cert1128 else if x = 107 then cert1129 else if x = 114 then cert1130 else .leaf)
def cert1132 : Cert := .pick 172 cert1131
def cert1133 : Cert := .pick 114 cert284
def cert1134 : Cert := .all (fun x => if x = 106 then cert1133 else if x = 114 then cert813 else .leaf)
def cert1135 : Cert := .all (fun x => if x = 96 then cert1133 else if x = 114 then cert443 else .leaf)
def cert1136 : Cert := .all (fun x => if x = 96 then cert1134 else if x = 106 then cert1135 else if x = 114 then cert816 else .leaf)
def cert1137 : Cert := .pick 134 cert1136
def cert1138 : Cert := .pick 107 cert1137
def cert1139 : Cert := .all (fun x => if x = 96 then cert1101 else if x = 106 then cert1112 else if x = 107 then cert1121 else if x = 114 then cert1126 else if x = 134 then cert1132 else if x = 172 then cert1138 else .leaf)
def cert1140 : Cert := .pick 115 cert1139
def cert1141 : Cert := .leaf
def cert1142 : Cert := .pick 172 cert1141
def cert1143 : Cert := .all (fun x => if x = 134 then cert1142 else if x = 172 then cert111 else .leaf)
def cert1144 : Cert := .pick 115 cert1143
def cert1145 : Cert := .pick 96 cert81
def cert1146 : Cert := .all (fun x => if x = 96 then cert1114 else if x = 134 then cert1145 else .leaf)
def cert1147 : Cert := .pick 172 cert1146
def cert1148 : Cert := .leaf
def cert1149 : Cert := .pick 172 cert1148
def cert1150 : Cert := .pick 96 cert1149
def cert1151 : Cert := .pick 134 cert567
def cert1152 : Cert := .pick 115 cert1151
def cert1153 : Cert := .all (fun x => if x = 96 then cert1144 else if x = 115 then cert1147 else if x = 134 then cert1150 else if x = 172 then cert1152 else .leaf)
def cert1154 : Cert := .pick 114 cert1153
def cert1155 : Cert := .pick 96 cert155
def cert1156 : Cert := .all (fun x => if x = 96 then cert644 else if x = 134 then cert1155 else .leaf)
def cert1157 : Cert := .pick 172 cert1156
def cert1158 : Cert := .leaf
def cert1159 : Cert := .pick 172 cert1158
def cert1160 : Cert := .pick 96 cert1159
def cert1161 : Cert := .pick 134 cert531
def cert1162 : Cert := .pick 115 cert1161
def cert1163 : Cert := .all (fun x => if x = 96 then cert1042 else if x = 115 then cert1157 else if x = 134 then cert1160 else if x = 172 then cert1162 else .leaf)
def cert1164 : Cert := .pick 107 cert1163
def cert1165 : Cert := .pick 172 cert853
def cert1166 : Cert := .pick 96 cert1165
def cert1167 : Cert := .pick 134 cert536
def cert1168 : Cert := .pick 114 cert1167
def cert1169 : Cert := .all (fun x => if x = 96 then cert1043 else if x = 114 then cert1157 else if x = 134 then cert1166 else if x = 172 then cert1168 else .leaf)
def cert1170 : Cert := .pick 107 cert1169
def cert1171 : Cert := .pick 115 cert79
def cert1172 : Cert := .all (fun x => if x = 114 then cert1171 else if x = 115 then cert202 else .leaf)
def cert1173 : Cert := .all (fun x => if x = 107 then cert1171 else if x = 115 then cert203 else .leaf)
def cert1174 : Cert := .all (fun x => if x = 107 then cert1172 else if x = 114 then cert1173 else if x = 115 then cert204 else .leaf)
def cert1175 : Cert := .pick 172 cert1174
def cert1176 : Cert := .pick 96 cert1175
def cert1177 : Cert := .pick 115 cert531
def cert1178 : Cert := .pick 114 cert536
def cert1179 : Cert := .all (fun x => if x = 96 then cert1079 else if x = 114 then cert1177 else if x = 115 then cert1178 else .leaf)
def cert1180 : Cert := .pick 134 cert1179
def cert1181 : Cert := .pick 107 cert1180
def cert1182 : Cert := .all (fun x => if x = 96 then cert1048 else if x = 107 then cert1154 else if x = 114 then cert1164 else if x = 115 then cert1170 else if x = 134 then cert1176 else if x = 172 then cert1181 else .leaf)
def cert1183 : Cert := .pick 97 cert1182
def cert1184 : Cert := .all (fun x => if x = 96 then cert933 else if x = 134 then cert823 else .leaf)
def cert1185 : Cert := .pick 172 cert1184
def cert1186 : Cert := .leaf
def cert1187 : Cert := .pick 172 cert1186
def cert1188 : Cert := .pick 96 cert1187
def cert1189 : Cert := .pick 115 cert1167
def cert1190 : Cert := .all (fun x => if x = 96 then cert1049 else if x = 115 then cert1185 else if x = 134 then cert1188 else if x = 172 then cert1189 else .leaf)
def cert1191 : Cert := .pick 106 cert1190
def cert1192 : Cert := .pick 106 cert1050
def cert1193 : Cert := .all (fun x => if x = 114 then cert470 else if x = 134 then cert202 else .leaf)
def cert1194 : Cert := .pick 96 cert1193
def cert1195 : Cert := .all (fun x => if x = 106 then cert470 else if x = 134 then cert205 else .leaf)
def cert1196 : Cert := .pick 96 cert1195
def cert1197 : Cert := .pick 96 cert206
def cert1198 : Cert := .all (fun x => if x = 96 then cert1192 else if x = 106 then cert1194 else if x = 114 then cert1196 else if x = 134 then cert1197 else .leaf)
def cert1199 : Cert := .pick 172 cert1198
def cert1200 : Cert := .all (fun x => if x = 106 then cert1171 else if x = 115 then cert205 else .leaf)
def cert1201 : Cert := .all (fun x => if x = 106 then cert1172 else if x = 114 then cert1200 else if x = 115 then cert206 else .leaf)
def cert1202 : Cert := .pick 172 cert1201
def cert1203 : Cert := .pick 96 cert1202
def cert1204 : Cert := .pick 114 cert62
def cert1205 : Cert := .all (fun x => if x = 106 then cert1204 else if x = 114 then cert87 else .leaf)
def cert1206 : Cert := .pick 114 cert567
def cert1207 : Cert := .pick 106 cert536
def cert1208 : Cert := .all (fun x => if x = 96 then cert1205 else if x = 106 then cert1206 else if x = 114 then cert1207 else .leaf)
def cert1209 : Cert := .pick 134 cert1208
def cert1210 : Cert := .pick 115 cert1209
def cert1211 : Cert := .all (fun x => if x = 96 then cert1057 else if x = 106 then cert1154 else if x = 114 then cert1191 else if x = 115 then cert1199 else if x = 134 then cert1203 else if x = 172 then cert1210 else .leaf)
def cert1212 : Cert := .pick 97 cert1211
def cert1213 : Cert := .all (fun x => if x = 107 then cert470 else if x = 134 then cert203 else .leaf)
def cert1214 : Cert := .pick 96 cert1213
def cert1215 : Cert := .pick 96 cert207
def cert1216 : Cert := .all (fun x => if x = 96 then cert942 else if x = 106 then cert1214 else if x = 107 then cert1196 else if x = 134 then cert1215 else .leaf)
def cert1217 : Cert := .pick 172 cert1216
def cert1218 : Cert := .all (fun x => if x = 106 then cert1173 else if x = 107 then cert1200 else if x = 115 then cert207 else .leaf)
def cert1219 : Cert := .pick 172 cert1218
def cert1220 : Cert := .pick 96 cert1219
def cert1221 : Cert := .pick 107 cert531
def cert1222 : Cert := .all (fun x => if x = 96 then cert198 else if x = 106 then cert1221 else if x = 107 then cert1207 else .leaf)
def cert1223 : Cert := .pick 134 cert1222
def cert1224 : Cert := .pick 115 cert1223
def cert1225 : Cert := .all (fun x => if x = 96 then cert1063 else if x = 106 then cert1164 else if x = 107 then cert1191 else if x = 115 then cert1217 else if x = 134 then cert1220 else if x = 172 then cert1224 else .leaf)
def cert1226 : Cert := .pick 97 cert1225
def cert1227 : Cert := .all (fun x => if x = 114 then cert644 else if x = 134 then cert574 else .leaf)
def cert1228 : Cert := .pick 107 cert1227
def cert1229 : Cert := .all (fun x => if x = 106 then cert1228 else if x = 107 then cert1192 else if x = 114 then cert942 else if x = 134 then cert1075 else .leaf)
def cert1230 : Cert := .pick 97 cert1229
def cert1231 : Cert := .pick 107 cert1050
def cert1232 : Cert := .leaf
def cert1233 : Cert := .pick 134 cert1232
def cert1234 : Cert := .all (fun x => if x = 114 then cert1233 else if x = 134 then cert948 else .leaf)
def cert1235 : Cert := .pick 106 cert1234
def cert1236 : Cert := .all (fun x => if x = 107 then cert1233 else if x = 134 then cert949 else .leaf)
def cert1237 : Cert := .pick 106 cert1236
def cert1238 : Cert := .all (fun x => if x = 106 then cert1231 else if x = 107 then cert1235 else if x = 114 then cert1237 else if x = 134 then cert951 else .leaf)
def cert1239 : Cert := .pick 96 cert1238
def cert1240 : Cert := .pick 97 cert1193
def cert1241 : Cert := .pick 97 cert1213
def cert1242 : Cert := .all (fun x => if x = 97 then cert1231 else if x = 107 then cert1240 else if x = 114 then cert1241 else if x = 134 then cert952 else .leaf)
def cert1243 : Cert := .pick 96 cert1242
def cert1244 : Cert := .pick 97 cert1195
def cert1245 : Cert := .all (fun x => if x = 97 then cert1235 else if x = 106 then cert1240 else if x = 114 then cert1244 else if x = 134 then cert953 else .leaf)
def cert1246 : Cert := .pick 96 cert1245
def cert1247 : Cert := .all (fun x => if x = 97 then cert1237 else if x = 106 then cert1241 else if x = 107 then cert1244 else if x = 134 then cert954 else .leaf)
def cert1248 : Cert := .pick 96 cert1247
def cert1249 : Cert := .pick 96 cert955
def cert1250 : Cert := .all (fun x => if x = 96 then cert1230 else if x = 97 then cert1239 else if x = 106 then cert1243 else if x = 107 then cert1246 else if x = 114 then cert1248 else if x = 134 then cert1249 else .leaf)
def cert1251 : Cert := .pick 172 cert1250
def cert1252 : Cert := .pick 97 cert1076
def cert1253 : Cert := .pick 107 cert1053
def cert1254 : Cert := .pick 115 cert349
def cert1255 : Cert := .all (fun x => if x = 114 then cert1254 else if x = 115 then cert948 else .leaf)
def cert1256 : Cert := .pick 106 cert1255
def cert1257 : Cert := .all (fun x => if x = 107 then cert1254 else if x = 115 then cert949 else .leaf)
def cert1258 : Cert := .pick 106 cert1257
def cert1259 : Cert := .all (fun x => if x = 106 then cert1253 else if x = 107 then cert1256 else if x = 114 then cert1258 else if x = 115 then cert951 else .leaf)
def cert1260 : Cert := .pick 96 cert1259
def cert1261 : Cert := .pick 97 cert1172
def cert1262 : Cert := .pick 97 cert1173
def cert1263 : Cert := .all (fun x => if x = 97 then cert1253 else if x = 107 then cert1261 else if x = 114 then cert1262 else if x = 115 then cert952 else .leaf)
def cert1264 : Cert := .pick 96 cert1263
def cert1265 : Cert := .pick 97 cert1200
def cert1266 : Cert := .all (fun x => if x = 97 then cert1256 else if x = 106 then cert1261 else if x = 114 then cert1265 else if x = 115 then cert953 else .leaf)
def cert1267 : Cert := .pick 96 cert1266
def cert1268 : Cert := .all (fun x => if x = 97 then cert1258 else if x = 106 then cert1262 else if x = 107 then cert1265 else if x = 115 then cert954 else .leaf)
def cert1269 : Cert := .pick 96 cert1268
def cert1270 : Cert := .all (fun x => if x = 96 then cert1252 else if x = 97 then cert1260 else if x = 106 then cert1264 else if x = 107 then cert1267 else if x = 114 then cert1269 else if x = 115 then cert1249 else .leaf)
def cert1271 : Cert := .pick 172 cert1270
def cert1272 : Cert := .pick 106 cert345
def cert1273 : Cert := .all (fun x => if x = 107 then cert1204 else if x = 114 then cert195 else .leaf)
def cert1274 : Cert := .pick 97 cert1273
def cert1275 : Cert := .pick 97 cert1205
def cert1276 : Cert := .pick 97 cert198
def cert1277 : Cert := .all (fun x => if x = 97 then cert1272 else if x = 106 then cert1274 else if x = 107 then cert1275 else if x = 114 then cert1276 else .leaf)
def cert1278 : Cert := .pick 114 cert67
def cert1279 : Cert := .pick 107 cert7
def cert1280 : Cert := .all (fun x => if x = 107 then cert1278 else if x = 114 then cert1279 else .leaf)
def cert1281 : Cert := .pick 96 cert1280
def cert1282 : Cert := .pick 106 cert286
def cert1283 : Cert := .pick 96 cert67
def cert1284 : Cert := .all (fun x => if x = 96 then cert1282 else if x = 106 then cert1283 else .leaf)
def cert1285 : Cert := .pick 114 cert1284
def cert1286 : Cert := .pick 107 cert816
def cert1287 : Cert := .all (fun x => if x = 96 then cert1272 else if x = 106 then cert1281 else if x = 107 then cert1285 else if x = 114 then cert1286 else .leaf)
def cert1288 : Cert := .pick 114 cert511
def cert1289 : Cert := .pick 96 cert1288
def cert1290 : Cert := .pick 107 cert553
def cert1291 : Cert := .pick 96 cert1290
def cert1292 : Cert := .all (fun x => if x = 96 then cert1274 else if x = 97 then cert1281 else if x = 107 then cert1289 else if x = 114 then cert1291 else .leaf)
def cert1293 : Cert := .pick 97 cert1207
def cert1294 : Cert := .all (fun x => if x = 96 then cert1275 else if x = 97 then cert1285 else if x = 106 then cert1289 else if x = 114 then cert1293 else .leaf)
def cert1295 : Cert := .all (fun x => if x = 96 then cert1276 else if x = 97 then cert1286 else if x = 106 then cert1291 else if x = 107 then cert1293 else .leaf)
def cert1296 : Cert := .all (fun x => if x = 96 then cert1277 else if x = 97 then cert1287 else if x = 106 then cert1292 else if x = 107 then cert1294 else if x = 114 then cert1295 else .leaf)
def cert1297 : Cert := .pick 134 cert1296
def cert1298 : Cert := .pick 115 cert1297
def cert1299 : Cert := .all (fun x => if x = 96 then cert1086 else if x = 97 then cert1140 else if x = 106 then cert1183 else if x = 107 then cert1212 else if x = 114 then cert1226 else if x = 115 then cert1251 else if x = 134 then cert1271 else if x = 172 then cert1298 else .leaf)
def cert1300 : Cert := .pick 173 cert1299
def cert1301 : Cert := .pick 135 cert221
def cert1302 : Cert := .pick 134 cert1000
def cert1303 : Cert := .pick 115 cert267
def cert1304 : Cert := .pick 106 cert1303
def cert1305 : Cert := .all (fun x => if x = 106 then cert51 else if x = 115 then cert423 else if x = 134 then cert1301 else if x = 135 then cert1302 else if x = 173 then cert1304 else .leaf)
def cert1306 : Cert := .pick 114 cert1305
def cert1307 : Cert := .pick 135 cert171
def cert1308 : Cert := .pick 96 cert1307
def cert1309 : Cert := .all (fun x => if x = 96 then cert25 else if x = 135 then cert931 else if x = 173 then cert1308 else .leaf)
def cert1310 : Cert := .pick 134 cert1309
def cert1311 : Cert := .all (fun x => if x = 96 then cert33 else if x = 115 then cert535 else if x = 173 then cert1027 else .leaf)
def cert1312 : Cert := .pick 135 cert1311
def cert1313 : Cert := .pick 96 cert1052
def cert1314 : Cert := .all (fun x => if x = 96 then cert991 else if x = 115 then cert931 else if x = 173 then cert1313 else .leaf)
def cert1315 : Cert := .pick 134 cert1314
def cert1316 : Cert := .pick 115 cert593
def cert1317 : Cert := .pick 96 cert1316
def cert1318 : Cert := .all (fun x => if x = 96 then cert51 else if x = 115 then cert1310 else if x = 134 then cert1312 else if x = 135 then cert1315 else if x = 173 then cert1317 else .leaf)
def cert1319 : Cert := .pick 114 cert1318
def cert1320 : Cert := .pick 96 cert762
def cert1321 : Cert := .pick 96 cert766
def cert1322 : Cert := .all (fun x => if x = 96 then cert145 else if x = 106 then cert544 else if x = 134 then cert1320 else if x = 135 then cert1321 else if x = 173 then cert781 else .leaf)
def cert1323 : Cert := .pick 115 cert1322
def cert1324 : Cert := .pick 173 cert773
def cert1325 : Cert := .pick 135 cert748
def cert1326 : Cert := .all (fun x => if x = 135 then cert1324 else if x = 173 then cert1325 else .leaf)
def cert1327 : Cert := .pick 106 cert1326
def cert1328 : Cert := .pick 96 cert1327
def cert1329 : Cert := .pick 134 cert621
def cert1330 : Cert := .all (fun x => if x = 134 then cert1324 else if x = 173 then cert1329 else .leaf)
def cert1331 : Cert := .pick 106 cert1330
def cert1332 : Cert := .pick 96 cert1331
def cert1333 : Cert := .all (fun x => if x = 134 then cert1325 else if x = 135 then cert1329 else .leaf)
def cert1334 : Cert := .pick 106 cert1333
def cert1335 : Cert := .pick 96 cert1334
def cert1336 : Cert := .all (fun x => if x = 96 then cert423 else if x = 106 then cert1310 else if x = 134 then cert1328 else if x = 135 then cert1332 else if x = 173 then cert1335 else .leaf)
def cert1337 : Cert := .pick 114 cert1336
def cert1338 : Cert := .pick 115 cert761
def cert1339 : Cert := .pick 114 cert1326
def cert1340 : Cert := .pick 115 cert305
def cert1341 : Cert := .all (fun x => if x = 115 then cert1324 else if x = 173 then cert1340 else .leaf)
def cert1342 : Cert := .pick 114 cert1341
def cert1343 : Cert := .all (fun x => if x = 115 then cert1325 else if x = 135 then cert1340 else .leaf)
def cert1344 : Cert := .pick 114 cert1343
def cert1345 : Cert := .all (fun x => if x = 114 then cert1338 else if x = 115 then cert1339 else if x = 135 then cert1342 else if x = 173 then cert1344 else .leaf)
def cert1346 : Cert := .pick 106 cert1345
def cert1347 : Cert := .pick 96 cert1346
def cert1348 : Cert := .pick 115 cert765
def cert1349 : Cert := .pick 114 cert1330
def cert1350 : Cert := .all (fun x => if x = 115 then cert1329 else if x = 134 then cert1340 else .leaf)
def cert1351 : Cert := .pick 114 cert1350
def cert1352 : Cert := .all (fun x => if x = 114 then cert1348 else if x = 115 then cert1349 else if x = 134 then cert1342 else if x = 173 then cert1351 else .leaf)
def cert1353 : Cert := .pick 106 cert1352
def cert1354 : Cert := .pick 96 cert1353
def cert1355 : Cert := .pick 115 cert768
def cert1356 : Cert := .pick 114 cert1333
def cert1357 : Cert := .all (fun x => if x = 114 then cert1355 else if x = 115 then cert1356 else if x = 134 then cert1344 else if x = 135 then cert1351 else .leaf)
def cert1358 : Cert := .pick 106 cert1357
def cert1359 : Cert := .pick 96 cert1358
def cert1360 : Cert := .all (fun x => if x = 96 then cert1306 else if x = 106 then cert1319 else if x = 114 then cert1323 else if x = 115 then cert1337 else if x = 134 then cert1347 else if x = 135 then cert1354 else if x = 173 then cert1359 else .leaf)
def cert1361 : Cert := .pick 107 cert1360
def cert1362 : Cert := .pick 97 cert1361
def cert1363 : Cert := .pick 107 cert279
def cert1364 : Cert := .pick 96 cert558
def cert1365 : Cert := .all (fun x => if x = 96 then cert273 else if x = 114 then cert532 else if x = 172 then cert1364 else .leaf)
def cert1366 : Cert := .pick 135 cert1365
def cert1367 : Cert := .pick 134 cert578
def cert1368 : Cert := .pick 96 cert594
def cert1369 : Cert := .all (fun x => if x = 96 then cert56 else if x = 114 then cert546 else if x = 134 then cert1366 else if x = 135 then cert1367 else if x = 172 then cert1368 else .leaf)
def cert1370 : Cert := .pick 107 cert1369
def cert1371 : Cert := .pick 96 cert520
def cert1372 : Cert := .all (fun x => if x = 96 then cert75 else if x = 135 then cert570 else if x = 172 then cert1371 else .leaf)
def cert1373 : Cert := .pick 134 cert1372
def cert1374 : Cert := .pick 172 cert567
def cert1375 : Cert := .pick 96 cert688
def cert1376 : Cert := .all (fun x => if x = 96 then cert100 else if x = 106 then cert1374 else if x = 172 then cert1375 else .leaf)
def cert1377 : Cert := .pick 135 cert1376
def cert1378 : Cert := .pick 96 cert679
def cert1379 : Cert := .all (fun x => if x = 96 then cert106 else if x = 106 then cert570 else if x = 172 then cert1378 else .leaf)
def cert1380 : Cert := .pick 134 cert1379
def cert1381 : Cert := .pick 96 cert695
def cert1382 : Cert := .all (fun x => if x = 96 then cert124 else if x = 106 then cert1373 else if x = 134 then cert1377 else if x = 135 then cert1380 else if x = 172 then cert1381 else .leaf)
def cert1383 : Cert := .pick 114 cert1382
def cert1384 : Cert := .pick 107 cert782
def cert1385 : Cert := .pick 172 cert237
def cert1386 : Cert := .all (fun x => if x = 107 then cert42 else if x = 114 then cert1385 else if x = 172 then cert261 else .leaf)
def cert1387 : Cert := .pick 135 cert1386
def cert1388 : Cert := .pick 135 cert578
def cert1389 : Cert := .pick 107 cert775
def cert1390 : Cert := .pick 96 cert1389
def cert1391 : Cert := .pick 114 cert305
def cert1392 : Cert := .all (fun x => if x = 114 then cert774 else if x = 172 then cert1391 else .leaf)
def cert1393 : Cert := .pick 107 cert1392
def cert1394 : Cert := .pick 96 cert1393
def cert1395 : Cert := .all (fun x => if x = 114 then cert760 else if x = 135 then cert1391 else .leaf)
def cert1396 : Cert := .pick 107 cert1395
def cert1397 : Cert := .pick 96 cert1396
def cert1398 : Cert := .all (fun x => if x = 96 then cert1387 else if x = 107 then cert1388 else if x = 114 then cert1390 else if x = 135 then cert1394 else if x = 172 then cert1397 else .leaf)
def cert1399 : Cert := .pick 106 cert1398
def cert1400 : Cert := .pick 106 cert1392
def cert1401 : Cert := .pick 96 cert1400
def cert1402 : Cert := .all (fun x => if x = 114 then cert764 else if x = 134 then cert1391 else .leaf)
def cert1403 : Cert := .pick 106 cert1402
def cert1404 : Cert := .pick 96 cert1403
def cert1405 : Cert := .all (fun x => if x = 96 then cert277 else if x = 106 then cert1367 else if x = 114 then cert780 else if x = 134 then cert1401 else if x = 172 then cert1404 else .leaf)
def cert1406 : Cert := .pick 107 cert1405
def cert1407 : Cert := .pick 114 cert694
def cert1408 : Cert := .pick 107 cert768
def cert1409 : Cert := .pick 107 cert1402
def cert1410 : Cert := .all (fun x => if x = 107 then cert1407 else if x = 114 then cert1408 else if x = 134 then cert1396 else if x = 135 then cert1409 else .leaf)
def cert1411 : Cert := .pick 106 cert1410
def cert1412 : Cert := .pick 96 cert1411
def cert1413 : Cert := .all (fun x => if x = 96 then cert1363 else if x = 106 then cert1370 else if x = 107 then cert1383 else if x = 114 then cert1384 else if x = 134 then cert1399 else if x = 135 then cert1406 else if x = 172 then cert1412 else .leaf)
def cert1414 : Cert := .pick 115 cert1413
def cert1415 : Cert := .pick 97 cert1414
def cert1416 : Cert := .all (fun x => if x = 96 then cert283 else if x = 97 then cert492 else if x = 106 then cert613 else if x = 107 then cert707 else if x = 114 then cert786 else if x = 115 then cert974 else if x = 134 then cert1039 else if x = 135 then cert1300 else if x = 172 then cert1362 else if x = 173 then cert1415 else .leaf)
def cert1417 : Cert := .pick 2 cert1416
def cert1418 : Cert := .pick 1 cert1417

-- A separate additional certificate: all five pair starts are EVEN.
-- This does not alter the first frozen mixed-parity artifact.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem five_even_pair_checked :
    check 10 [96,97,106,107,114,115,134,135,172,173] 0 1 false cert1416 = true := by
  decide +kernel

theorem five_even_pair_counterexample :
    valueAux ({96,97,106,107,114,115,134,135,172,173} : Finset ℕ) 0 1 false = .loss := by
  have h := check_sound 10 [96,97,106,107,114,115,134,135,172,173]
    0 1 false cert1416 (by decide) five_even_pair_checked
  simpa using h

lemma all_starts_even : ∀ a ∈ ({96,106,114,134,172} : Finset ℕ), Even a := by
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact ⟨48, rfl⟩
  · exact ⟨53, rfl⟩
  · exact ⟨57, rfl⟩
  · exact ⟨67, rfl⟩
  · exact ⟨86, rfl⟩

def ExternalGEOddEvenStarts : Prop :=
  ∀ A : Finset ℕ, PairStarts A → Odd A.card → (∀ a ∈ A, Even a) →
    valueAux (pairUnion A) 0 1 false ≠ .loss

theorem external_GE_even_starts_false : ¬ ExternalGEOddEvenStarts := by
  intro h
  have hw := h {96,106,114,134,172} (by simp [PairStarts])
    (by exact ⟨2, by decide⟩) all_starts_even
  have hu : pairUnion {96,106,114,134,172} =
      ({96,97,106,107,114,115,134,135,172,173} : Finset ℕ) := by decide
  rw [hu, five_even_pair_counterexample] at hw
  exact hw rfl

end CatchUpCertificate
