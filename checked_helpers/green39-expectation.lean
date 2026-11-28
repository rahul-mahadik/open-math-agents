import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/- Exact counting for a fixed translate template. No adaptive or asymptotic claim. -/

open scoped Pointwise BigOperators Classical

namespace Green39Expectation

lemma not_mem_add_iff_avoids {G : Type*} [Fintype G] [DecidableEq G] [AddGroup G]
    (A T : Finset G) (x : G) :
    x ∉ A + T ↔ A ⊆ Finset.univ \ T.image (fun t => x - t) := by
  constructor
  · intro hx a ha
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro himage
    obtain ⟨t, ht, hta⟩ := Finset.mem_image.mp himage
    apply hx
    apply Finset.mem_add.mpr
    refine ⟨a, ha, t, ht, ?_⟩
    rw [← hta]
    exact sub_add_cancel x t
  · intro hA hx
    obtain ⟨a, ha, t, ht, hat⟩ := Finset.mem_add.mp hx
    apply (Finset.mem_sdiff.mp (hA ha)).2
    refine Finset.mem_image.mpr ⟨t, ht, ?_⟩
    rw [← hat]
    exact add_sub_cancel_right a t

lemma avoiding_powersetCard_eq {G : Type*} [Fintype G] [DecidableEq G] [AddGroup G]
    (T : Finset G) (k : ℕ) (x : G) :
    ((Finset.univ : Finset G).powersetCard k).filter (fun A => x ∉ A + T) =
      (Finset.univ \ T.image (fun t => x - t)).powersetCard k := by
  ext A
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    not_mem_add_iff_avoids, and_comm]

lemma avoiding_powersetCard_count {G : Type*} [Fintype G] [DecidableEq G] [AddGroup G]
    (T : Finset G) (k : ℕ) (x : G) :
    (((Finset.univ : Finset G).powersetCard k).filter (fun A => x ∉ A + T)).card =
      Nat.choose (Fintype.card G - T.card) k := by
  have hcard : (T.image (fun t => x - t)).card = T.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    apply neg_injective
    apply add_left_cancel (a := x)
    simpa only [sub_eq_add_neg] using hab
  rw [avoiding_powersetCard_eq, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard]

theorem fixed_template_uncovered_sum {G : Type*} [Fintype G] [DecidableEq G] [AddGroup G]
    (T : Finset G) (k : ℕ) :
    (∑ A ∈ (Finset.univ : Finset G).powersetCard k,
      (Finset.univ \ (A + T)).card) =
      Fintype.card G * Nat.choose (Fintype.card G - T.card) k := by
  have hholes (A : Finset G) :
      Finset.univ \ (A + T) = (Finset.univ : Finset G).filter (fun x => x ∉ A + T) := by
    ext x
    simp
  calc
    _ = ∑ x : G,
        (((Finset.univ : Finset G).powersetCard k).filter (fun A => x ∉ A + T)).card := by
      simp only [hholes, Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    _ = ∑ _x : G, Nat.choose (Fintype.card G - T.card) k := by
      apply Finset.sum_congr rfl
      intro x _
      exact avoiding_powersetCard_count T k x
    _ = Fintype.card G * Nat.choose (Fintype.card G - T.card) k := by simp

end Green39Expectation

