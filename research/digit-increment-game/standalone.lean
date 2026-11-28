import Mathlib.Data.Nat.Digits.Defs
import Lean.Elab.Tactic.Omega

/-!
Private full proof of the conjecture in MathOverflow 315018, originating in
Math.StackExchange 2985890. A move adds one nonzero decimal digit of the current
positive number. Reaching OR exceeding the known target wins immediately.
After Alice writes 1 and Bob writes 2, Alice is next to move at current number 2.

The evaluator returns whether the next mover has a winning strategy. At or beyond
the target that mover has already lost. Positive legal increments make the game
finite, so Boolean backward induction exactly expresses optimal play.
-/

namespace DigitIncrementGame

/-- Exact normal-play winning evaluator for the specified finite-target game. -/
def winning (target current : ℕ) : Bool :=
  if _h : current < target then
    (Nat.digits 10 current).any fun digit =>
      if _hd : 0 < digit then !(winning target (current + digit)) else false
  else false
termination_by target - current
decreasing_by omega

theorem winning_eq_of_lt (target current : ℕ) (h : current < target) :
    winning target current =
      (Nat.digits 10 current).any (fun digit =>
        if _hd : 0 < digit then !(winning target (current + digit)) else false) := by
  rw [winning]
  simp only [h, ↓reduceDIte]

/-- A terminal position has already been won by the previous mover, including overshoot. -/
theorem winning_eq_false_of_ge (target current : ℕ) (h : target ≤ current) :
    winning target current = false := by
  rw [winning]
  simp only [show ¬ current < target by omega, ↓reduceDIte]

/-- A uniform finite-prefix argument; all threshold cases, including overshoot, are included. -/
theorem twenty_four_wins (target : ℕ) (ht : 37 ≤ target) :
    winning target 24 = true := by
  have e24 := winning_eq_of_lt target 24 (by omega)
  have e26 := winning_eq_of_lt target 26 (by omega)
  have e28 := winning_eq_of_lt target 28 (by omega)
  have e30 := winning_eq_of_lt target 30 (by omega)
  have e32 := winning_eq_of_lt target 32 (by omega)
  have e33 := winning_eq_of_lt target 33 (by omega)
  have e34 := winning_eq_of_lt target 34 (by omega)
  have e36 := winning_eq_of_lt target 36 (by omega)
  change winning target 24 = (!winning target 28 || (!winning target 26 || false)) at e24
  change winning target 26 = (!winning target 32 || (!winning target 28 || false)) at e26
  change winning target 28 = (!winning target 36 || (!winning target 30 || false)) at e28
  change winning target 30 = (false || (!winning target 33 || false)) at e30
  change winning target 32 = (!winning target 34 || (!winning target 35 || false)) at e32
  change winning target 33 = (!winning target 36 || (!winning target 36 || false)) at e33
  change winning target 34 = (!winning target 38 || (!winning target 37 || false)) at e34
  change winning target 36 = (!winning target 42 || (!winning target 39 || false)) at e36
  cases h36 : winning target 36 with
  | true =>
      have h33 : winning target 33 = false := by simpa [h36] using e33
      have h30 : winning target 30 = true := by
        cases h : winning target 30 <;> simp_all
      have h28 : winning target 28 = false := by simpa [h36, h30] using e28
      simpa [h28] using e24
  | false =>
      have h42 : winning target 42 = true := by
        cases h : winning target 42 <;> cases h' : winning target 39 <;> simp_all
      have h39 : winning target 39 = true := by
        cases h : winning target 39 <;> simp_all
      have ht42 : 42 < target := by
        by_contra h
        have hf := winning_eq_false_of_ge target 42 (by omega)
        simp [h42] at hf
      have e37 := winning_eq_of_lt target 37 (by omega)
      have e38 := winning_eq_of_lt target 38 (by omega)
      have e39 := winning_eq_of_lt target 39 (by omega)
      have e40 := winning_eq_of_lt target 40 (by omega)
      have e42 := winning_eq_of_lt target 42 (by omega)
      change winning target 37 = (!winning target 44 || (!winning target 40 || false)) at e37
      change winning target 38 = (!winning target 46 || (!winning target 41 || false)) at e38
      change winning target 39 = (!winning target 48 || (!winning target 42 || false)) at e39
      change winning target 40 = (false || (!winning target 44 || false)) at e40
      change winning target 42 = (!winning target 44 || (!winning target 46 || false)) at e42
      have h48 : winning target 48 = false := by
        cases h : winning target 48 <;> simp_all
      have h3738 : winning target 37 = true ∧ winning target 38 = true := by
        by_cases ht44 : 44 < target
        · have e44 := winning_eq_of_lt target 44 ht44
          change winning target 44 = (!winning target 48 || (!winning target 48 || false)) at e44
          have h44 : winning target 44 = true := by simpa [h48] using e44
          have h40 : winning target 40 = false := by simpa [h44] using e40
          have h46 : winning target 46 = false := by
            cases h : winning target 46 <;> simp_all
          exact ⟨by simpa [h40] using e37, by simpa [h46] using e38⟩
        · have h44 := winning_eq_false_of_ge target 44 (by omega)
          have h46 := winning_eq_false_of_ge target 46 (by omega)
          exact ⟨by simpa [h44] using e37, by simpa [h46] using e38⟩
      obtain ⟨h37, h38⟩ := h3738
      have h34 : winning target 34 = false := by simpa [h38, h37] using e34
      have h32 : winning target 32 = true := by simpa [h34] using e32
      have h33 : winning target 33 = true := by simpa [h36] using e33
      have h30 : winning target 30 = false := by
        cases h : winning target 30 <;> simp_all
      have h28 : winning target 28 = true := by simpa [h36] using e28
      have h26 : winning target 26 = false := by simpa [h32, h28] using e26
      simpa [h26] using e24

/-- Bob can move from 16 to 22 against every target above 36. -/
theorem twenty_two_loses (target : ℕ) (ht : 37 ≤ target) :
    winning target 22 = false := by
  have e22 := winning_eq_of_lt target 22 (by omega)
  change winning target 22 = (!winning target 24 || (!winning target 24 || false)) at e22
  simpa [twenty_four_wins target ht] using e22

theorem initial_loses (target : ℕ) (ht : 37 ≤ target) :
    winning target 2 = false := by
  have e2 := winning_eq_of_lt target 2 (by omega)
  have e4 := winning_eq_of_lt target 4 (by omega)
  have e8 := winning_eq_of_lt target 8 (by omega)
  have e16 := winning_eq_of_lt target 16 (by omega)
  change winning target 2 = (!winning target 4 || false) at e2
  change winning target 4 = (!winning target 8 || false) at e4
  change winning target 8 = (!winning target 16 || false) at e8
  change winning target 16 = (!winning target 22 || (!winning target 17 || false)) at e16
  have h16 : winning target 16 = true := by simpa [twenty_two_loses target ht] using e16
  have h8 : winning target 8 = false := by simpa [h16] using e8
  have h4 : winning target 4 = true := by simpa [h8] using e4
  simpa [h4] using e2

/-- Exact original claim: after the prescribed opening 1,2, Bob wins every target >36. -/
theorem bob_wins_all_targets (target : ℕ) (ht : 36 < target) :
    winning target 2 = false := by
  exact initial_loses target (by omega)

end DigitIncrementGame
