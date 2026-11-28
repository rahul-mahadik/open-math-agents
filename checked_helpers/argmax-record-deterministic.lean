import Mathlib.Data.Real.Basic
import Lean.Elab.Tactic.Omega

/-!
A deterministic record argument for an integer-indexed real function.
The positive record at natural time n dominates the finite past, its entire
future, and the nonpositive opposite half-line. No probabilistic assumptions
or replacement target predicates are introduced.
-/

namespace ArgmaxRecordDeterministic

/-- A strict record at positive natural time n is the unique global record
under the stated future and opposite-half-line bounds. -/
theorem strict_global_record (H : ℤ → ℝ) (n : ℕ) (hn : 0 < n)
    (hzero : H 0 = 0)
    (hpast : ∀ k : ℕ, k < n → H (k : ℤ) < H (n : ℤ))
    (hfuture : ∀ m : ℕ, H ((n : ℤ) + (m : ℤ) + 1) < H (n : ℤ))
    (hopposite : ∀ m : ℕ, H (-((m : ℤ) + 1)) ≤ 0) :
    ∀ z : ℤ, z ≠ (n : ℤ) → H z < H (n : ℤ) := by
  have hpositive : 0 < H (n : ℤ) := by
    simpa only [Nat.cast_zero, hzero] using hpast 0 hn
  intro z hzn
  cases z with
  | ofNat k =>
      simp only [Int.ofNat_eq_natCast] at hzn ⊢
      by_cases hkn : k < n
      · exact hpast k hkn
      · have hnk : n < k := by omega
        obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = n + m + 1 :=
          ⟨k - n - 1, by omega⟩
        simpa only [Nat.cast_add, Nat.cast_one] using hfuture m
  | negSucc m =>
      have hnonpositive : H (Int.negSucc m) ≤ 0 := by
        simpa only [Int.negSucc_eq] using hopposite m
      exact lt_of_le_of_lt hnonpositive hpositive

/-- Any maximizer must equal the positive record time. -/
theorem maximizer_eq_record (H : ℤ → ℝ) (n : ℕ) (hn : 0 < n)
    (hzero : H 0 = 0)
    (hpast : ∀ k : ℕ, k < n → H (k : ℤ) < H (n : ℤ))
    (hfuture : ∀ m : ℕ, H ((n : ℤ) + (m : ℤ) + 1) < H (n : ℤ))
    (hopposite : ∀ m : ℕ, H (-((m : ℤ) + 1)) ≤ 0)
    (D : ℤ) (hmax : ∀ z : ℤ, H z ≤ H D) : D = (n : ℤ) := by
  by_contra hDn
  have hstrict := strict_global_record H n hn hzero hpast hfuture hopposite D hDn
  exact (not_lt_of_ge (hmax (n : ℤ))) hstrict


end ArgmaxRecordDeterministic
