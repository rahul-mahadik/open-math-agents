import Mathlib.Data.List.Rotate
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/- Three checked helpers copied from argmax-positive-rotation.lean. These helper
statements do not require distinct prefix sums. The zero-total uniqueness theorem
below explicitly adds that hypothesis. No probability bound is asserted here. -/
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

end ArgmaxPositiveRotation

/- The canonical rotation of a zero-total list. The distinctness hypothesis is
on S_0,...,S_(length-1), not on S_length=S_0. Only proper prefixes can be
strictly positive because the full rotated sum is zero. -/
namespace ArgmaxZeroTotalRotation

lemma positive_proper_prefixes_iff_strict_minimum (l : List ℝ) (r : ℕ)
    (hr : r < l.length) (hsum : l.sum = 0) :
    (∀ k, 0 < k → k < l.length → 0 < ((l.rotate r).take k).sum) ↔
      (∀ j, j < l.length → j ≠ r → (l.take r).sum < (l.take j).sum) := by
  constructor
  · intro hpos j hj hjr
    by_cases hrj : r < j
    · have hkpos : 0 < j - r := by omega
      have hklt : j - r < l.length := by omega
      have heq := ArgmaxPositiveRotation.sum_take_rotate_no_wrap l r (j - r) hr.le (by omega)
      rw [show r + (j - r) = j by omega] at heq
      have hh := hpos (j - r) hkpos hklt
      linarith
    · have hjrlt : j < r := by omega
      have hkpos : 0 < l.length - r + j := by omega
      have hklt : l.length - r + j < l.length := by omega
      have heq := ArgmaxPositiveRotation.sum_take_rotate_wrap l r
        (l.length - r + j) hr.le (by omega) (by omega)
      rw [hsum, zero_add, show l.length - r + j - (l.length - r) = j by omega] at heq
      have hh := hpos (l.length - r + j) hkpos hklt
      linarith
  · intro hmin k hkpos hklt
    by_cases hnowrap : r + k ≤ l.length
    · have heq := ArgmaxPositiveRotation.sum_take_rotate_no_wrap l r k hr.le hnowrap
      rcases lt_or_eq_of_le hnowrap with hproper | hfinal
      · have hh := hmin (r + k) hproper (by omega)
        linarith
      · rw [hfinal, List.take_length, hsum] at heq
        have hrpos : 0 < r := by omega
        have hh := hmin 0 (by omega) (by omega)
        simp only [List.take_zero, List.sum_nil] at hh
        linarith
    · have hwrap : l.length - r ≤ k := by omega
      have heq := ArgmaxPositiveRotation.sum_take_rotate_wrap l r k hr.le hwrap hklt.le
      rw [hsum, zero_add] at heq
      have hh := hmin (k - (l.length - r)) (by omega) (by omega)
      linarith

lemma existsUnique_rotate_positive_proper_prefixes (l : List ℝ) (hne : l ≠ [])
    (hsum : l.sum = 0)
    (hinj : ∀ i j, i < l.length → j < l.length →
      (l.take i).sum = (l.take j).sum → i = j) :
    ∃! r : ℕ, r < l.length ∧
      (∀ k, 0 < k → k < l.length → 0 < ((l.rotate r).take k).sum) := by
  have hn : 0 < l.length := by
    by_contra h
    exact hne (List.length_eq_zero_iff.mp (by omega))
  obtain ⟨r, hr, hmin, _⟩ :=
    ArgmaxPositiveRotation.exists_last_min_on_range (fun j => (l.take j).sum) l.length hn
  have hstrict : ∀ j, j < l.length → j ≠ r → (l.take r).sum < (l.take j).sum := by
    intro j hj hjr
    apply lt_of_le_of_ne (hmin j hj)
    intro heq
    exact hjr (hinj j r hj hr heq.symm)
  refine ⟨r, ⟨hr, (positive_proper_prefixes_iff_strict_minimum l r hr hsum).mpr hstrict⟩, ?_⟩
  rintro s ⟨hs, hspos⟩
  by_contra hne
  have hrs := hstrict s hs hne
  have hsr := (positive_proper_prefixes_iff_strict_minimum l s hs hsum).mp hspos r hr (Ne.symm hne)
  exact lt_asymm hrs hsr

end ArgmaxZeroTotalRotation
