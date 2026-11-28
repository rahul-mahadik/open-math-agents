import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.Order

/-!
# A combinatorial number game

Source: https://mathoverflow.net/questions/315018/a-combinatorial-number-game
Question by Bernardo Recamán Santos (2018), following
https://math.stackexchange.com/questions/2985890/a-number-game-for-two.

Alice writes 1 and Bob writes 2. Alice is next to move. Each subsequent player
adds one nonzero decimal digit of the current number; the first player to reach
or exceed the known positive target wins. A repeated digit gives the same move.
The evaluator is true exactly when the player next to move can force a win.
At or beyond the target, that player has already lost. Each legal move strictly
increases the number, so backward induction is well-founded by target-current.

The conjecture asks whether Bob wins every target greater than 36. The conclusion
is therefore that the player next to move after 1,2 (Alice) loses from current 2.
-/

namespace OMA.S_mo_315018

def winning (target current : ℕ) : Bool :=
  if _h : current < target then
    (Nat.digits 10 current).any fun digit =>
      if _hd : 0 < digit then !(winning target (current + digit)) else false
  else false
termination_by target - current
decreasing_by omega

theorem main : ∀ target : ℕ, 36 < target → winning target 2 = false := by
  sorry

end OMA.S_mo_315018
