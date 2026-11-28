import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Finite covering lemmas supporting an attempt at Green's Open Problem 39.
These prove partial results about finite additive groups. They do not prove
Green's asymptotic conjecture or either of its variants.
-/

open scoped Pointwise BigOperators Classical

namespace Green39Partial

lemma cover_card_lower_bound {α : Type*} [Fintype α] [DecidableEq α] [Add α]
    (A T : Finset α) (hcover : A + T = Finset.univ) :
    Fintype.card α ≤ A.card * T.card := by
  have h : (A + T).card ≤ A.card * T.card := Finset.card_add_le
  simpa [hcover] using h

lemma repair_cover {α : Type*} [Fintype α] [DecidableEq α] [AddGroup α]
    (A T : Finset α) (hA : A.Nonempty) :
    ∃ T' : Finset α, T ⊆ T' ∧
      T'.card ≤ T.card + (Finset.univ \ (A + T)).card ∧ A + T' = Finset.univ := by
  classical
  obtain ⟨a, ha⟩ := hA
  let U := (Finset.univ : Finset α) \ (A + T)
  let R := U.image (fun x => -a + x)
  refine ⟨T ∪ R, Finset.subset_union_left, ?_, ?_⟩
  · calc
      (T ∪ R).card ≤ T.card + R.card := Finset.card_union_le _ _
      _ ≤ T.card + U.card := Nat.add_le_add_left (Finset.card_image_le) _
  · apply Finset.eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x ∈ A + T
    · exact Finset.add_subset_add_left Finset.subset_union_left hx
    · apply Finset.mem_add.mpr
      refine ⟨a, ha, -a + x, Finset.mem_union_right _ ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      · simp [← add_assoc]

lemma near_cover_family_card_le {α : Type*} [Fintype α] [DecidableEq α] [AddGroup α]
    (S : Finset (Finset α)) (b r : ℕ) :
    (S.filter (fun A => A.Nonempty ∧ ∃ T : Finset α,
      T.card ≤ b ∧ (Finset.univ \ (A + T)).card ≤ r)).card ≤
    (S.filter (fun A => ∃ T : Finset α,
      T.card ≤ b + r ∧ A + T = Finset.univ)).card := by
  classical
  apply Finset.card_le_card
  intro A hA
  obtain ⟨hAS, hA, T, hT, hU⟩ := Finset.mem_filter.mp hA
  obtain ⟨T', _, hcard, hcover⟩ := repair_cover A T hA
  apply Finset.mem_filter.mpr
  exact ⟨hAS, T', hcard.trans (Nat.add_le_add hT hU), hcover⟩

lemma translate_inter_card_sum {α : Type*} [Fintype α] [DecidableEq α] [AddGroup α]
    (A U : Finset α) :
    (∑ t : α, (U.filter (fun x => x ∈ A + {t})).card) = A.card * U.card := by
  classical
  have hFiber (x : α) :
      ((Finset.univ : Finset α).filter (fun t => x ∈ A + {t})).card = A.card := by
    have heq : ((Finset.univ : Finset α).filter (fun t => x ∈ A + {t})) =
        A.image (fun a => -a + x) := by
      ext t
      constructor
      · intro ht
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp (Finset.mem_filter.mp ht).2
        have hb : b = t := Finset.mem_singleton.mp hb
        subst b
        apply Finset.mem_image.mpr
        refine ⟨a, ha, ?_⟩
        rw [← hab]
        simp [← add_assoc]
      · intro ht
        obtain ⟨a, ha, hat⟩ := Finset.mem_image.mp ht
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, Finset.mem_add.mpr ⟨a, ha, t, Finset.mem_singleton_self _, ?_⟩⟩
        rw [← hat]
        simp [← add_assoc]
    rw [heq]
    apply Finset.card_image_of_injective
    intro a b hab
    exact neg_injective (add_right_cancel hab)
  calc
    _ = ∑ x ∈ U,
        ((Finset.univ : Finset α).filter (fun t => x ∈ A + {t})).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    _ = ∑ _x ∈ U, A.card := Finset.sum_congr rfl (fun x _ => hFiber x)
    _ = A.card * U.card := by simp [Nat.mul_comm]

lemma exists_translate_inter_card_mul_ge {α : Type*} [Fintype α] [DecidableEq α] [AddGroup α]
    (A U : Finset α) :
    ∃ t : α, A.card * U.card ≤ ((A + {t}) ∩ U).card * Fintype.card α := by
  classical
  let d : α → ℕ := fun t => (U.filter (fun x => x ∈ A + {t})).card
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image (Finset.univ : Finset α) d Finset.univ_nonempty
  refine ⟨t, ?_⟩
  have hsum : (∑ s : α, d s) ≤ Fintype.card α * d t := by
    calc
      _ ≤ ∑ _s : α, d t := Finset.sum_le_sum (fun s hs => ht s hs)
      _ = Fintype.card α * d t := by simp
  calc
    A.card * U.card = ∑ s : α, d s := (translate_inter_card_sum A U).symm
    _ ≤ Fintype.card α * d t := hsum
    _ = ((A + {t}) ∩ U).card * Fintype.card α := by
      simp [d, Finset.filter_mem_eq_inter, Finset.inter_comm, Nat.mul_comm]

lemma exists_greedy_extension {α : Type*} [Fintype α] [DecidableEq α] [AddGroup α]
    (A T : Finset α) :
    ∃ t : α,
      (Finset.univ \ (A + insert t T)).card * Fintype.card α ≤
        (Finset.univ \ (A + T)).card * (Fintype.card α - A.card) := by
  classical
  let U := (Finset.univ : Finset α) \ (A + T)
  obtain ⟨t, ht⟩ := exists_translate_inter_card_mul_ge A U
  refine ⟨t, ?_⟩
  have hsplit : (Finset.univ : Finset α) \ (A + insert t T) = U \ (A + {t}) := by
    ext x
    rw [Finset.insert_eq, Finset.add_union]
    simp [U, and_comm]
  rw [hsplit]
  have hcard := Finset.card_sdiff_add_card_inter U (A + {t})
  have hsum : (U \ (A + {t})).card * Fintype.card α + A.card * U.card ≤
      U.card * Fintype.card α := by
    calc
      _ ≤ (U \ (A + {t})).card * Fintype.card α +
          (U ∩ (A + {t})).card * Fintype.card α := by
        apply Nat.add_le_add_left
        simpa [Finset.inter_comm] using ht
      _ = ((U \ (A + {t})).card + (U ∩ (A + {t})).card) * Fintype.card α :=
        (Nat.add_mul _ _ _).symm
      _ = U.card * Fintype.card α := by rw [hcard]
  calc
    _ ≤ U.card * Fintype.card α - A.card * U.card := Nat.le_sub_of_add_le hsum
    _ = U.card * (Fintype.card α - A.card) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_comm A.card U.card]

lemma exists_small_partial_cover {α : Type*} [Fintype α] [DecidableEq α] [AddGroup α]
    (A : Finset α) (b : ℕ) :
    ∃ T : Finset α, T.card ≤ b ∧
      (Finset.univ \ (A + T)).card * (Fintype.card α) ^ b ≤
        Fintype.card α * (Fintype.card α - A.card) ^ b := by
  classical
  induction b with
  | zero =>
      refine ⟨∅, by simp, ?_⟩
      simp
  | succ b ih =>
      obtain ⟨T, hT, hU⟩ := ih
      obtain ⟨t, ht⟩ := exists_greedy_extension A T
      refine ⟨insert t T, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hT), ?_⟩
      calc
        _ = ((Finset.univ \ (A + insert t T)).card * Fintype.card α) *
            (Fintype.card α) ^ b := by
          simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ ((Finset.univ \ (A + T)).card * (Fintype.card α - A.card)) *
            (Fintype.card α) ^ b := Nat.mul_le_mul_right _ ht
        _ = ((Finset.univ \ (A + T)).card * (Fintype.card α) ^ b) *
            (Fintype.card α - A.card) := by
          simp [Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ (Fintype.card α * (Fintype.card α - A.card) ^ b) *
            (Fintype.card α - A.card) := Nat.mul_le_mul_right _ hU
        _ = Fintype.card α * (Fintype.card α - A.card) ^ (b + 1) := by
          rw [Nat.pow_succ, Nat.mul_assoc]

lemma exists_small_cover_of_power_lt {α : Type*} [Fintype α] [DecidableEq α] [AddGroup α]
    (A : Finset α) (b : ℕ)
    (h : Fintype.card α * (Fintype.card α - A.card) ^ b < (Fintype.card α) ^ b) :
    ∃ T : Finset α, T.card ≤ b ∧ A + T = Finset.univ := by
  classical
  obtain ⟨T, hT, hU⟩ := exists_small_partial_cover A b
  refine ⟨T, hT, ?_⟩
  have hlt : (Finset.univ \ (A + T)).card * (Fintype.card α) ^ b <
      1 * (Fintype.card α) ^ b := by simpa using hU.trans_lt h
  have hzero : (Finset.univ \ (A + T)).card = 0 :=
    Nat.lt_one_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)
  have hsub : (Finset.univ : Finset α) ⊆ A + T :=
    Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hzero)
  exact Finset.eq_univ_iff_forall.mpr (fun x => hsub (Finset.mem_univ x))

lemma exists_cover_card_le_greedy_repair {α : Type*} [Fintype α] [DecidableEq α] [AddGroup α]
    (A : Finset α) (hA : A.Nonempty) (b : ℕ) :
    ∃ T : Finset α,
      T.card ≤ b + Fintype.card α * (Fintype.card α - A.card) ^ b / (Fintype.card α) ^ b ∧
      A + T = Finset.univ := by
  classical
  obtain ⟨T, hT, hU⟩ := exists_small_partial_cover A b
  obtain ⟨T', _, hcard, hcover⟩ := repair_cover A T hA
  have hden : 0 < (Fintype.card α) ^ b :=
    Nat.pow_pos_iff.mpr (Or.inl Fintype.card_pos)
  have hholes : (Finset.univ \ (A + T)).card ≤
      Fintype.card α * (Fintype.card α - A.card) ^ b / (Fintype.card α) ^ b :=
    (Nat.le_div_iff_mul_le hden).mpr hU
  exact ⟨T', hcard.trans (Nat.add_le_add hT hholes), hcover⟩

end Green39Partial
