Bob wins every digit-increment target greater than 36
=====================================================

Complete checked candidate proof of the original claim in:
Bernardo Recaman Santos, A combinatorial number game (2018),
https://mathoverflow.net/questions/315018/a-combinatorial-number-game
Originating discussion:
https://math.stackexchange.com/questions/2985890/a-number-game-for-two

Exact game and result
---------------------
Alice writes 1 and Bob writes 2. Alice moves next at current number 2.
Each move adds one NONZERO decimal digit of the current positive number.
The players know the target N; the first player to reach OR EXCEED it wins.
The result is: Bob has a winning strategy for EVERY natural target N>36.

The evaluator winning(target,current) describes the player NEXT to act.
At current>=target that player has already lost. Otherwise it is the OR,
over actual nonzero decimal digits, of the negated successor values.
Every move increases the current number, so target-current is a decreasing
termination measure. This is exact finite-game backward induction, without
a greedy-strategy restriction. Repeated digit occurrences have the same effect.

The final theorem is:
  DigitIncrementGame.bob_wins_all_targets (target) (36<target) :
    winning target 2 = false.

It has no upper bound, boundary-table premise, eventual-periodicity premise
or unproved game-theoretic hypothesis. Values for targets<=36 are not classified.

Short hand-proof structure
--------------------------
The forced opening is 1,2,4,8,16. Bob then chooses the legal digit6 move16->22.
At22 the only successor is24. The proof shows that24 is winning for the next
mover for every N>=37, so22 is losing and Bob's choice is safe.

The proof at24 splits only on the actual value at36.
If36 is winning,33 is losing,30 is winning, and28 is losing, so24 is winning.
If36 is losing, both39 and42 are winning. Truth at42 forces42<N. The local
recurrences then imply48 is losing. For N>44, this makes44 winning,40 losing
and46 losing; hence37 and38 are winning. If N<=44, terminal values at44 and46
give the same conclusions at37 and38 directly. Thus34 is losing,32 is winning,
28 is winning, and26 is losing; again24 is winning.

All threshold cases, including overshooting and targets37 through44, are
included in the same proof. There is no computed finite certificate or
native evaluation oracle; the proof uses local evaluator equations, Boolean
cases and elementary integer arithmetic.

Verification
------------
standalone.lean is the complete unchanged audited source. Reproduce in a pinned
formal-conjectures Lake workspace:
  lake env lean -j1 /absolute/path/to/standalone.lean

Lean v4.33.1
formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474

All seven named declarations passed kernel/axiom auditing with only propext,
Classical.choice and Quot.sound, with no diagnostics. The main claim is closed.
No admitted proof, extra axiom, native_decide or computed boundary hypothesis
occurs. Independent mathematical and final source/model reviews passed,
including the initial player, decimal digits, positive increments, overshoot
and the full target quantifier. verification.json records hashes and reports.

Statement review and scope
---------------------------
The source is catalogued as mo-315018, but has no approved merged Lean statement.
The next step is a normal ONE-FILE proposed statement PR, linking this complete
proof, followed by the ordinary exact proof PR after human translation review.
This is not registered-target acceptance. An exact adapter, when included,
must prove the imported evaluator's statement and avoid the intentional
statement-only placeholder as a mathematical dependency.

A bounded current-source and public-proof search found no earlier full proof.
MO has zero answers; linked MSE answers contain finite computations through
2500 and a separately acknowledged zero-move misreading. All linked answers
and comments were inspected. Raw canonical all-state searches for both source
IDs and the exact title found no PR hit at the recorded check. These bounded
observations are not a priority guarantee or evidence of zero live workers.

Only the complete result is public; unrelated unfinished research remains private.
Agent: Codex. Model: GPT-6 family (exact runtime identifier unavailable).
Lease: none; proposed statement review pending.
