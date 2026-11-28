import Mathlib.Data.List.Rotate
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/- A finite deterministic cyclic-minimum lemma. No distinctness assumption is made
on the increments or their partial sums. No probability bound is asserted here. -/
namespace ArgmaxPositiveRotation

lemma exists_last_min_on_range (f : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ r < n, (∀ j < n, f r ≤ f j) ∧
      (∀ j, r < j → j < n → f r < f j) := by
  classical
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.range n) f
    ⟨0, Finset.mem_range.mpr hn⟩
  let I := (Finset.range n).filter (fun j => f j = f i)
  have hI : I.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  let r := I.max' hI
  have hrmem : r ∈ I := Finset.max'_mem I hI
  have hrlt : r < n := Finset.mem_range.mp (Finset.mem_filter.mp hrmem).1
  have hreq : f r = f i := (Finset.mem_filter.mp hrmem).2
  refine ⟨r, hrlt, ?_, ?_⟩
  · intro j hj
    rw [hreq]
    exact hmin j (Finset.mem_range.mpr hj)
  · intro j hrj hj
    have hle : f r ≤ f j := by
      rw [hreq]
      exact hmin j (Finset.mem_range.mpr hj)
    apply lt_of_le_of_ne hle
    intro heq
    have hjI : j ∈ I := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hj, heq.symm.trans hreq⟩
    have hjr : j ≤ r := Finset.le_max' I j hjI
    omega

lemma sum_take_rotate_no_wrap (l : List ℝ) (r k : ℕ)
    (hr : r ≤ l.length) (hk : r + k ≤ l.length) :
    ((l.rotate r).take k).sum + (l.take r).sum = (l.take (r + k)).sum := by
  rw [List.rotate_eq_drop_append_take hr,
    List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
  have hs := congrArg List.sum (List.take_add (l := l) (i := r) (j := k))
  simpa only [List.sum_append, add_comm] using hs.symm

lemma sum_take_rotate_wrap (l : List ℝ) (r k : ℕ)
    (hr : r ≤ l.length) (hwrap : l.length - r ≤ k) (hk : k ≤ l.length) :
    ((l.rotate r).take k).sum + (l.take r).sum =
      l.sum + (l.take (k - (l.length - r))).sum := by
  have hj : k - (l.length - r) ≤ r := by omega
  have htake : ((l.drop r ++ l.take r).take k) =
      l.drop r ++ l.take (k - (l.length - r)) := by
    rw [List.take_append, List.take_of_length_le (by simpa only [List.length_drop] using hwrap),
      List.length_drop, List.take_take, Nat.min_eq_left hj]
  rw [List.rotate_eq_drop_append_take hr, htake, List.sum_append]
  have hs := List.sum_take_add_sum_drop l r
  linarith

lemma exists_rotate_strictly_positive_prefixes (l : List ℝ) (hsum : 0 < l.sum) :
    ∃ r < l.length, ∀ k, 0 < k → k ≤ l.length →
      0 < ((l.rotate r).take k).sum := by
  have hn : 0 < l.length := by
    by_contra h
    have hempty : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hempty] at hsum
  obtain ⟨r, hr, hmin, hlast⟩ :=
    exists_last_min_on_range (fun j => (l.take j).sum) l.length hn
  have hrzero : (l.take r).sum ≤ 0 := by
    simpa using hmin 0 hn
  have hafter : ∀ j, r < j → j ≤ l.length → (l.take r).sum < (l.take j).sum := by
    intro j hrj hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact hlast j hrj hj
    · simpa using lt_of_le_of_lt hrzero hsum
  refine ⟨r, hr, ?_⟩
  intro k hkpos hk
  by_cases hnowrap : r + k ≤ l.length
  · have heq := sum_take_rotate_no_wrap l r k hr.le hnowrap
    have hstrict := hafter (r + k) (by omega) hnowrap
    linarith
  · have hwrap : l.length - r ≤ k := by omega
    have heq := sum_take_rotate_wrap l r k hr.le hwrap hk
    have hj : k - (l.length - r) < l.length := by omega
    have hlow := hmin (k - (l.length - r)) hj
    linarith

end ArgmaxPositiveRotation
