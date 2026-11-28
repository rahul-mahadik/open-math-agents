import OMAStatements.S_mo_248118

/- Exact-type adapter for a proposed formalization awaiting human review.
All mathematical declarations below are preserved byte for byte. The direct
Omega import is routed through Mathlib.Tactic.Order to satisfy submission rules.
No use is made of the statement placeholder proof. -/

import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped BigOperators
open Finset

namespace ShuffleModel

noncomputable def symDensity {n : ℕ} {A : Type*}
    (f : (Fin n → A) → ℝ) (x : Fin n → A) : ℝ :=
  (∑ τ : Equiv.Perm (Fin n), f (fun i => x (τ i))) / (n.factorial : ℝ)

noncomputable def shuffleDensity {n m : ℕ} {A : Type*}
    (f : (Fin n → A) → ℝ) (e : Fin n ↪ Fin m) (x : Fin m → A) : ℝ :=
  (∑ σ : Equiv.Perm (Fin m), f (fun i => x (σ (e i)))) / (m.factorial : ℝ)

noncomputable def subsetDensity {n m : ℕ} {A : Type*}
    (f : (Fin n → A) → ℝ) (s : {s : Finset (Fin m) // s.card = n})
    (x : Fin m → A) : ℝ :=
  symDensity f (fun i => x (s.val.orderEmbOfFin s.property i))

end ShuffleModel


namespace ShufflePermutationSubsetBridge

noncomputable def permuteSubset {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (σ : Equiv.Perm α) :
    {s : Finset α // s.card = n} ≃ {s : Finset α // s.card = n} where
  toFun s := ⟨s.val.map σ.toEmbedding, by simpa using s.property⟩
  invFun s := ⟨s.val.map σ.symm.toEmbedding, by simpa using s.property⟩
  left_inv s := by apply Subtype.ext; simp [Finset.map_map]
  right_inv s := by apply Subtype.ext; simp [Finset.map_map]

theorem map_map_perm {α : Type*} (T : Finset α) (σ τ : Equiv.Perm α) :
    (T.map τ.toEmbedding).map σ.toEmbedding = T.map (σ*τ).toEmbedding := by
  rw [Finset.map_map]
  rfl

theorem perm_average_map {α : Type*} [Fintype α] [DecidableEq α]
    (g : Finset α → ℝ) (T : Finset α) (τ : Equiv.Perm α) :
    (𝔼 σ : Equiv.Perm α, g ((T.map τ.toEmbedding).map σ.toEmbedding)) =
      𝔼 σ : Equiv.Perm α, g (T.map σ.toEmbedding) := by
  apply Fintype.expect_equiv (Equiv.mulRight τ)
  intro σ
  rw [map_map_perm]
  rfl

theorem uniform_subset_from_permutations {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (T : Finset α) (hT : T.card = n) (g : Finset α → ℝ) :
    (𝔼 σ : Equiv.Perm α, g (T.map σ.toEmbedding)) =
      𝔼 S : {s : Finset α // s.card = n}, g S.val := by
  let : Nonempty {s : Finset α // s.card = n} := ⟨⟨T,hT⟩⟩
  have hconstant (S : {s : Finset α // s.card = n}) :
      (𝔼 σ : Equiv.Perm α, g (S.val.map σ.toEmbedding)) =
        𝔼 σ : Equiv.Perm α, g (T.map σ.toEmbedding) := by
    obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_map_finset_eq T S.val (hT.trans S.property.symm)
    rw [←hτ]
    exact perm_average_map g T τ
  have hinvariant (σ : Equiv.Perm α) :
      (𝔼 S : {s : Finset α // s.card = n}, g (S.val.map σ.toEmbedding)) =
        𝔼 S : {s : Finset α // s.card = n}, g S.val := by
    apply Fintype.expect_equiv (permuteSubset n σ)
    intro S
    rfl
  calc
    _ = 𝔼 S : {s : Finset α // s.card = n},
        𝔼 σ : Equiv.Perm α, g (S.val.map σ.toEmbedding) := by simp_rw [hconstant]; simp
    _ = 𝔼 σ : Equiv.Perm α,
        𝔼 S : {s : Finset α // s.card = n}, g (S.val.map σ.toEmbedding) :=
      Finset.expect_comm _ _ _
    _ = _ := by simp_rw [hinvariant]; simp

open ShuffleModel

theorem symDensity_eq_expect {n : ℕ} {A : Type*}
    (f : (Fin n → A) → ℝ) (x : Fin n → A) :
    symDensity f x = 𝔼 τ : Equiv.Perm (Fin n), f (fun i => x (τ i)) := by
  simp [symDensity, Fintype.expect_eq_sum_div_card, Fintype.card_perm]

theorem shuffleDensity_eq_expect {n m : ℕ} {A : Type*}
    (f : (Fin n → A) → ℝ) (e : Fin n ↪ Fin m) (x : Fin m → A) :
    shuffleDensity f e x = 𝔼 σ : Equiv.Perm (Fin m), f (fun i => x (σ (e i))) := by
  simp [shuffleDensity, Fintype.expect_eq_sum_div_card, Fintype.card_perm]

theorem symDensity_reindex {n : ℕ} {A : Type*}
    (f : (Fin n → A) → ℝ) (x : Fin n → A) (τ : Equiv.Perm (Fin n)) :
    symDensity f (fun i => x (τ i)) = symDensity f x := by
  rw [symDensity_eq_expect, symDensity_eq_expect]
  apply Fintype.expect_equiv (Equiv.mulLeft τ)
  intro σ
  rfl

theorem shuffleDensity_internal_reindex {n m : ℕ} {A : Type*}
    (f : (Fin n → A) → ℝ) (e : Fin n ↪ Fin m) (x : Fin m → A)
    (τ : Equiv.Perm (Fin n)) :
    (𝔼 σ : Equiv.Perm (Fin m), f (fun i => x (σ (e (τ i))))) =
      shuffleDensity f e x := by
  rw [shuffleDensity_eq_expect]
  apply Fintype.expect_equiv (Equiv.mulRight (τ.viaFintypeEmbedding e))
  intro σ
  congr 1
  funext i
  change x (σ (e (τ i))) = x (σ (τ.viaFintypeEmbedding e (e i)))
  rw [Equiv.Perm.viaFintypeEmbedding_apply_image]

theorem shuffleDensity_symDensity {n m : ℕ} {A : Type*}
    (f : (Fin n → A) → ℝ) (e : Fin n ↪ Fin m) (x : Fin m → A) :
    shuffleDensity (symDensity f) e x = shuffleDensity f e x := by
  rw [shuffleDensity_eq_expect]
  simp_rw [symDensity_eq_expect]
  rw [Finset.expect_comm]
  simp_rw [shuffleDensity_internal_reindex]
  simp

theorem symDensity_embedding {n m : ℕ} {A : Type*}
    (f : (Fin n → A) → ℝ) (e : Fin n ↪ Fin m) (x : Fin m → A) :
    symDensity f (fun i => x (e i)) =
      subsetDensity f ⟨Finset.univ.map e, by simp⟩ x := by
  classical
  let S : Finset (Fin m) := Finset.univ.map e
  have hS : S.card = n := by simp [S]
  let q : Fin n ≃ S := Equiv.ofBijective
    (fun i => ⟨e i, by simp [S]⟩)
    ⟨fun _ _ h => e.injective (congrArg Subtype.val h), by
      intro j
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp j.property
      exact ⟨i, Subtype.ext hi⟩⟩
  let τ : Equiv.Perm (Fin n) := q.trans (S.orderIsoOfFin hS).toEquiv.symm
  have he (i : Fin n) : S.orderEmbOfFin hS (τ i) = e i := by
    have h := congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply (q i))
    exact h
  have hx : (fun i => x (e i)) = fun i => x (S.orderEmbOfFin hS (τ i)) := by
    funext i
    rw [he]
  exact (congrArg (symDensity f) hx).trans
    (symDensity_reindex f (fun i => x (S.orderEmbOfFin hS i)) τ)

theorem shuffleDensity_subsetDensity {n m : ℕ} {A : Type*}
    (f : (Fin n → A) → ℝ) (e : Fin n ↪ Fin m) (x : Fin m → A) :
    shuffleDensity f e x =
      (∑ S : {s : Finset (Fin m) // s.card = n}, subsetDensity f S x) /
        (Nat.choose m n : ℝ) := by
  classical
  let T : Finset (Fin m) := Finset.univ.map e
  have hT : T.card = n := by simp [T]
  let g : Finset (Fin m) → ℝ := fun S =>
    if hS : S.card = n then subsetDensity f ⟨S,hS⟩ x else 0
  calc
    shuffleDensity f e x = shuffleDensity (symDensity f) e x :=
      (shuffleDensity_symDensity f e x).symm
    _ = 𝔼 σ : Equiv.Perm (Fin m), symDensity f (fun i => x (σ (e i))) :=
      shuffleDensity_eq_expect _ _ _
    _ = 𝔼 σ : Equiv.Perm (Fin m), g (T.map σ.toEmbedding) := by
      apply Finset.expect_congr rfl
      intro σ _
      change symDensity f (fun i => x (σ (e i))) =
        if hS : (T.map σ.toEmbedding).card = n then
          subsetDensity f ⟨T.map σ.toEmbedding,hS⟩ x else 0
      rw [dif_pos (by simpa using hT)]
      refine (symDensity_embedding f (e.trans σ.toEmbedding) x).trans ?_
      apply congrArg (fun S : {s : Finset (Fin m) // s.card = n} => subsetDensity f S x)
      apply Subtype.ext
      exact (Finset.map_map e σ.toEmbedding Finset.univ).symm
    _ = 𝔼 S : {s : Finset (Fin m) // s.card = n}, g S.val :=
      uniform_subset_from_permutations n T hT g
    _ = 𝔼 S : {s : Finset (Fin m) // s.card = n}, subsetDensity f S x := by
      apply Finset.expect_congr rfl
      intro S _
      simp [g, S.property]
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_finset_len]
      simp

end ShufflePermutationSubsetBridge






namespace ShuffleCoreOrthogonality

lemma likelihood_le_card {a n : ℕ} (hn : 0 < n)
    (f : (Fin n → Fin a) → ℝ) (hnonneg : ∀ x, 0 ≤ f x)
    (hfiber : ∀ i x, ∑ v : Fin a, f (Function.update x i v) = (a : ℝ)) :
    ∀ x, f x ≤ (a : ℝ) := by
  intro x
  let i : Fin n := ⟨0, hn⟩
  have hh := Finset.single_le_sum (fun v (_ : v ∈ (Finset.univ : Finset (Fin a))) =>
    hnonneg (Function.update x i v)) (Finset.mem_univ (x i))
  rw [Function.update_eq_self, hfiber] at hh
  exact hh

lemma centered_fiber_zero {a n : ℕ} (f : (Fin n → Fin a) → ℝ)
    (hfiber : ∀ i x, ∑ v : Fin a, f (Function.update x i v) = (a : ℝ)) :
    ∀ i x, ∑ v : Fin a, (f (Function.update x i v) - 1) = 0 := by
  intro i x
  rw [Finset.sum_sub_distrib, hfiber]
  simp

lemma sum_comp_embedding {a n m : ℕ} (e : Fin n ↪ Fin m)
    (F : (Fin n → Fin a) → ℝ) :
    (∑ x : Fin m → Fin a, F (x ∘ e)) =
      (a : ℝ) ^ (m - n) * ∑ y : Fin n → Fin a, F y := by
  classical
  let C := {j : Fin m // j ∉ Set.range e}
  let er : Fin n ≃ Set.range e := Equiv.ofInjective e e.injective
  let E : (Fin m → Fin a) ≃ (Fin n → Fin a) × (C → Fin a) :=
    (Equiv.piEquivPiSubtypeProd (fun j : Fin m => j ∈ Set.range e)
      (fun _ => Fin a)).trans
        ((Equiv.arrowCongr er.symm (Equiv.refl (Fin a))).prodCongr
          (Equiv.refl (C → Fin a)))
  have hfirst : ∀ x, (E x).1 = x ∘ e := by intro x; rfl
  have hC : Fintype.card C = m - n := by
    dsimp only [C]
    rw [Fintype.card_subtype_compl]
    simp only [Fintype.card_range e, Fintype.card_fin]
  calc
    (∑ x : Fin m → Fin a, F (x ∘ e)) =
        ∑ z : (Fin n → Fin a) × (C → Fin a), F z.1 := by
      apply Fintype.sum_equiv E
      intro x
      rw [hfirst]
    _ = ∑ y : Fin n → Fin a, ∑ _z : C → Fin a, F y := Fintype.sum_prod_type _
    _ = (Fintype.card (C → Fin a) : ℝ) * ∑ y : Fin n → Fin a, F y := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    _ = _ := by simp [hC]

lemma sum_eq_zero_of_coordinate_zero {a m : ℕ} (i : Fin m)
    (H : (Fin m → Fin a) → ℝ)
    (hzero : ∀ x, ∑ v : Fin a, H (Function.update x i v) = 0) :
    (∑ x : Fin m → Fin a, H x) = 0 := by
  classical
  by_cases ha : 0 < a
  · let E := Equiv.funSplitAt i (Fin a)
    rw [← E.symm.sum_comp H, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro y _
    let x : Fin m → Fin a := E.symm (⟨0, ha⟩, y)
    have hx : ∀ v : Fin a, E.symm (v, y) = Function.update x i v := by
      intro v
      funext j
      by_cases hj : j = i
      · subst j
        simp [E, Equiv.funSplitAt, Equiv.piSplitAt]
      · simp [x, E, Equiv.funSplitAt, Equiv.piSplitAt, hj]
    simpa only [hx] using hzero x
  · have ha0 : a = 0 := by omega
    subst a
    have : Nonempty (Fin m) := ⟨i⟩
    have : IsEmpty (Fin m → Fin 0) := inferInstance
    simp

lemma sum_comp_mul_eq_zero_of_separating_coordinate {a n m : ℕ}
    (f : (Fin n → Fin a) → ℝ)
    (hzero : ∀ i x, ∑ v : Fin a, f (Function.update x i v) = 0)
    (e e' : Fin n ↪ Fin m) (hsep : ∃ i, ∀ j, e i ≠ e' j) :
    (∑ x : Fin m → Fin a, f (x ∘ e) * f (x ∘ e')) = 0 := by
  classical
  obtain ⟨i, hi⟩ := hsep
  apply sum_eq_zero_of_coordinate_zero (e i)
  intro x
  simp_rw [Function.update_comp_eq_of_injective x e.injective i,
    Function.update_comp_eq_of_forall_ne x _ (fun j => (hi j).symm)]
  rw [← Finset.sum_mul, hzero, zero_mul]

lemma sum_comp_mul_eq_zero {a n m : ℕ} (f : (Fin n → Fin a) → ℝ)
    (hzero : ∀ i x, ∑ v : Fin a, f (Function.update x i v) = 0)
    (e e' : Fin n ↪ Fin m) (hrange : Set.range e ≠ Set.range e') :
    (∑ x : Fin m → Fin a, f (x ∘ e) * f (x ∘ e')) = 0 := by
  classical
  apply sum_comp_mul_eq_zero_of_separating_coordinate f hzero e e'
  let s : Finset (Fin m) := Finset.univ.image e
  let t : Finset (Fin m) := Finset.univ.image e'
  have hs : s.card = n := by
    rw [Finset.card_image_of_injective _ e.injective]
    exact Fintype.card_fin n
  have ht : t.card = n := by
    rw [Finset.card_image_of_injective _ e'.injective]
    exact Fintype.card_fin n
  have hnot : ¬s ⊆ t := by
    intro hst
    have heq : s = t := Finset.eq_of_subset_of_card_le hst (by rw [hs, ht])
    apply hrange
    ext j
    have hh := Finset.ext_iff.mp heq j
    simpa [s, t] using hh
  obtain ⟨j, hjs, hjt⟩ := Finset.not_subset.mp hnot
  obtain ⟨i, _, hij⟩ := Finset.mem_image.mp hjs
  refine ⟨i, ?_⟩
  intro k heq
  apply hjt
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, heq.symm.trans hij⟩

end ShuffleCoreOrthogonality


namespace ShuffleSymmetrization

open ShuffleModel
open scoped BigOperators

lemma symDensity_nonneg {n : ℕ} {A : Type*} (f : (Fin n → A) → ℝ)
    (hf : ∀ x, 0 ≤ f x) (x : Fin n → A) : 0 ≤ symDensity f x := by
  unfold symDensity
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => hf _)) (by positivity)

lemma symDensity_le {n : ℕ} {A : Type*} (f : (Fin n → A) → ℝ)
    (c : ℝ) (hf : ∀ x, f x ≤ c) (x : Fin n → A) : symDensity f x ≤ c := by
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  unfold symDensity
  apply (div_le_iff₀ hn).mpr
  calc
    (∑ τ : Equiv.Perm (Fin n), f (fun i => x (τ i))) ≤ ∑ _τ : Equiv.Perm (Fin n), c :=
      Finset.sum_le_sum (fun _ _ => hf _)
    _ = c * n.factorial := by simp [Fintype.card_perm, mul_comm]

lemma symDensity_fiber {n a : ℕ} (f : (Fin n → Fin a) → ℝ)
    (hf : ∀ (i : Fin n) (x : Fin n → Fin a),
      ∑ v : Fin a, f (Function.update x i v) = (a : ℝ))
    (i : Fin n) (x : Fin n → Fin a) :
    (∑ v : Fin a, symDensity f (Function.update x i v)) = (a : ℝ) := by
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hτ (τ : Equiv.Perm (Fin n)) :
      (∑ v : Fin a, f (fun j => Function.update x i v (τ j))) = (a : ℝ) := by
    change (∑ v : Fin a, f (Function.update x i v ∘ τ)) = _
    simp_rw [Function.update_comp_equiv]
    exact hf (τ.symm i) (x ∘ τ)
  unfold symDensity
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [hτ]
  simp [Fintype.card_perm, hn]

lemma sum_perm_comp {n : ℕ} {A : Type*} [Fintype A]
    (f : (Fin n → A) → ℝ) (τ : Equiv.Perm (Fin n)) :
    (∑ x : Fin n → A, f (fun i => x (τ i))) = ∑ x : Fin n → A, f x := by
  let E : (Fin n → A) ≃ (Fin n → A) :=
    { toFun := fun x i => x (τ i)
      invFun := fun x i => x (τ.symm i)
      left_inv := by intro x; funext i; simp
      right_inv := by intro x; funext i; simp }
  exact Fintype.sum_equiv E _ _ (fun _ => rfl)

lemma symDensity_sum {n : ℕ} {A : Type*} [Fintype A]
    (f : (Fin n → A) → ℝ) :
    (∑ x : Fin n → A, symDensity f x) = ∑ x : Fin n → A, f x := by
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  unfold symDensity
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [sum_perm_comp]
  simp [Fintype.card_perm, hn]

lemma sum_centered_sq_le {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (c : ℝ)
    (h0 : ∀ x, 0 ≤ f x) (hc : ∀ x, f x ≤ c)
    (hsum : (∑ x, f x) = (Fintype.card Ω : ℝ)) :
    (∑ x, (f x - 1)^2) ≤ (c - 1) * (Fintype.card Ω : ℝ) := by
  calc
    (∑ x, (f x - 1)^2) ≤ ∑ x, ((c - 2) * f x + 1) := by
      apply Finset.sum_le_sum
      intro x _
      nlinarith [mul_nonneg (h0 x) (sub_nonneg.mpr (hc x))]
    _ = (c - 1) * (Fintype.card Ω : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      ring

end ShuffleSymmetrization

namespace ShuffleOrthogonalAverage

open scoped BigOperators

lemma sum_square_sum_eq {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    (g : I → Ω → ℝ)
    (horth : ∀ i j, i ≠ j → ∑ x, g i x * g j x = 0) :
    (∑ x, (∑ i, g i x)^2) = ∑ i, ∑ x, (g i x)^2 := by
  calc
    (∑ x, (∑ i, g i x)^2) = ∑ x, ∑ i, ∑ j, g i x * g j x := by
      simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ i, ∑ j, ∑ x, g i x * g j x := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ x, (g i x)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp only [pow_two]
      · intro j _ hji
        exact horth i j hji.symm
      · intro hi
        exact (hi (Finset.mem_univ _)).elim

lemma sum_square_mean_eq {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    (g : I → Ω → ℝ)
    (horth : ∀ i j, i ≠ j → ∑ x, g i x * g j x = 0) :
    (∑ x, ((∑ i, g i x) / (Fintype.card I : ℝ))^2) =
      (∑ i, ∑ x, (g i x)^2) / (Fintype.card I : ℝ)^2 := by
  simp_rw [div_pow]
  rw [← Finset.sum_div, sum_square_sum_eq g horth]

lemma mean_sub_one {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) :
    (∑ i, f i) / (Fintype.card I : ℝ) - 1 =
      (∑ i, (f i - 1)) / (Fintype.card I : ℝ) := by
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

end ShuffleOrthogonalAverage


namespace ShuffleChiSquare

open ShuffleModel ShuffleSymmetrization ShuffleCoreOrthogonality ShuffleOrthogonalAverage

lemma chi_square_eq {n m a : ℕ} (ha : 0 < a)
    (f : (Fin n → Fin a) → ℝ) (e : Fin n ↪ Fin m)
    (hfiber : ∀ i x, ∑ v : Fin a, f (Function.update x i v) = (a : ℝ)) :
    (∑ x : Fin m → Fin a, (shuffleDensity f e x - 1)^2) / (a : ℝ)^m =
      ((∑ y : Fin n → Fin a, (symDensity f y - 1)^2) / (a : ℝ)^n) /
        (Nat.choose m n : ℝ) := by
  classical
  let S := {s : Finset (Fin m) // s.card = n}
  let es : S → (Fin n ↪ Fin m) := fun s => (s.val.orderEmbOfFin s.property).toEmbedding
  let g : (Fin n → Fin a) → ℝ := fun y => symDensity f y - 1
  let G : S → (Fin m → Fin a) → ℝ := fun s x => g (x ∘ es s)
  let : Nonempty S := ⟨⟨Finset.univ.map e, by simp⟩⟩
  have hcard : Fintype.card S = Nat.choose m n := by simp [S]
  have hnm : n ≤ m := by
    have h := Fintype.card_le_of_injective e e.injective
    simpa using h
  have hN : (Nat.choose m n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hnm).ne'
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  have hzero : ∀ i x, ∑ v : Fin a, g (Function.update x i v) = 0 :=
    centered_fiber_zero (symDensity f) (symDensity_fiber f hfiber)
  have horth : ∀ s t : S, s ≠ t → ∑ x : Fin m → Fin a, G s x * G t x = 0 := by
    intro s t hst
    apply sum_comp_mul_eq_zero g hzero (es s) (es t)
    intro hr
    apply hst
    apply Subtype.ext
    apply Finset.coe_injective
    change Set.range (s.val.orderEmbOfFin s.property) =
      Set.range (t.val.orderEmbOfFin t.property) at hr
    simpa only [Finset.range_orderEmbOfFin] using hr
  have hdiag (s : S) : (∑ x : Fin m → Fin a, (G s x)^2) =
      (a : ℝ)^(m-n) * ∑ y : Fin n → Fin a, (g y)^2 := by
    exact sum_comp_embedding (es s) (fun y => (g y)^2)
  have hmean (x : Fin m → Fin a) : shuffleDensity f e x - 1 =
      (∑ s : S, G s x) / (Fintype.card S : ℝ) := by
    rw [ShufflePermutationSubsetBridge.shuffleDensity_subsetDensity]
    rw [← hcard]
    exact mean_sub_one (fun s : S => subsetDensity f s x)
  have hdiag_sum : (∑ s : S, ∑ x : Fin m → Fin a, (G s x)^2) =
      (Fintype.card S : ℝ) * ((a : ℝ)^(m-n) * ∑ y : Fin n → Fin a, (g y)^2) := by
    simp_rw [hdiag]
    simp
  have hsum : (∑ x : Fin m → Fin a, (shuffleDensity f e x - 1)^2) =
      ((a : ℝ)^(m-n) * ∑ y : Fin n → Fin a, (g y)^2) / (Nat.choose m n : ℝ) := by
    simp_rw [hmean]
    rw [sum_square_mean_eq G horth, hdiag_sum, hcard]
    field_simp
  have hpow : (a : ℝ)^m = (a : ℝ)^(m-n) * (a : ℝ)^n := by
    rw [← pow_add, Nat.sub_add_cancel hnm]
  rw [hsum, hpow]
  change (((a : ℝ)^(m-n) * ∑ y, (g y)^2) / (Nat.choose m n : ℝ)) /
    ((a : ℝ)^(m-n) * (a : ℝ)^n) =
      ((∑ y, (g y)^2) / (a : ℝ)^n) / (Nat.choose m n : ℝ)
  field_simp

lemma chi_square_le {n m a : ℕ} (ha : 0 < a) (hn : 0 < n)
    (f : (Fin n → Fin a) → ℝ) (e : Fin n ↪ Fin m)
    (h0 : ∀ x, 0 ≤ f x)
    (hsum : (∑ x : Fin n → Fin a, f x) = (a : ℝ)^n)
    (hfiber : ∀ i x, ∑ v : Fin a, f (Function.update x i v) = (a : ℝ)) :
    (∑ x : Fin m → Fin a, (shuffleDensity f e x - 1)^2) / (a : ℝ)^m ≤
      ((a : ℝ)-1) / (Nat.choose m n : ℝ) := by
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  have hnm : n ≤ m := by
    have h := Fintype.card_le_of_injective e e.injective
    simpa using h
  have hNpos : (0 : ℝ) < Nat.choose m n := by exact_mod_cast Nat.choose_pos hnm
  have hcap := likelihood_le_card hn f h0 hfiber
  have hsym_sum : (∑ x : Fin n → Fin a, symDensity f x) = (Fintype.card (Fin n → Fin a) : ℝ) := by
    rw [symDensity_sum f, hsum]
    simp
  have hnorm := sum_centered_sq_le (symDensity f) (a : ℝ)
    (symDensity_nonneg f h0) (symDensity_le f (a : ℝ) hcap) hsym_sum
  have hnorm' : (∑ y : Fin n → Fin a, (symDensity f y - 1)^2) ≤
      ((a : ℝ)-1) * (a : ℝ)^n := by simpa using hnorm
  rw [chi_square_eq ha f e hfiber]
  apply div_le_div_of_nonneg_right _ hNpos.le
  exact (div_le_iff₀ (pow_pos hapos n)).mpr hnorm'

end ShuffleChiSquare


namespace ShuffleTVCauchy

/-- The normalized finite L1 norm is bounded by the normalized L2 norm. -/
theorem mean_abs_le_sqrt_mean_sq {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) :
    (∑ x, |f x|) / (Fintype.card Ω : ℝ) ≤
      Real.sqrt ((∑ x, (f x)^2) / (Fintype.card Ω : ℝ)) := by
  have hN : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Ω => (1 : ℝ)) (fun x : Ω => |f x|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, sq_abs] at hc
  apply Real.le_sqrt_of_sq_le
  calc
    ((∑ x, |f x|) / (Fintype.card Ω : ℝ))^2 =
        (∑ x, |f x|)^2 / (Fintype.card Ω : ℝ)^2 := div_pow _ _ _
    _ ≤ ((Fintype.card Ω : ℝ) * ∑ x, (f x)^2) /
        (Fintype.card Ω : ℝ)^2 := div_le_div_of_nonneg_right hc (sq_nonneg _)
    _ = (∑ x, (f x)^2) / (Fintype.card Ω : ℝ) := by
      field_simp

/-- The standard finite total-variation/chi-squared bound, in likelihood form.
No density assumptions are needed for this algebraic inequality. -/
theorem tv_le_half_sqrt_chiSquare {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (D : Ω → ℝ) :
    (∑ x, |D x - 1|) / (2 * (Fintype.card Ω : ℝ)) ≤
      (1/2 : ℝ) * Real.sqrt ((∑ x, (D x - 1)^2) / (Fintype.card Ω : ℝ)) := by
  have hb := mul_le_mul_of_nonneg_left
    (mean_abs_le_sqrt_mean_sq (fun x => D x - 1)) (by norm_num : 0 ≤ (1/2 : ℝ))
  simpa only [div_eq_mul_inv, mul_inv_rev, one_mul, mul_comm, mul_left_comm,
    mul_assoc] using hb

end ShuffleTVCauchy


namespace ShuffleChiSquare

open ShuffleModel

theorem total_variation_le {n m a : ℕ} (ha : 0 < a) (hn : 0 < n)
    (f : (Fin n → Fin a) → ℝ) (e : Fin n ↪ Fin m)
    (h0 : ∀ x, 0 ≤ f x)
    (hsum : (∑ x : Fin n → Fin a, f x) = (a : ℝ)^n)
    (hfiber : ∀ i x, ∑ v : Fin a, f (Function.update x i v) = (a : ℝ)) :
    (∑ x : Fin m → Fin a, |shuffleDensity f e x - 1|) / (2 * (a : ℝ)^m) ≤
      (1/2 : ℝ) * Real.sqrt (((a : ℝ)-1) / (Nat.choose m n : ℝ)) := by
  let : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have htv := ShuffleTVCauchy.tv_le_half_sqrt_chiSquare (fun x => shuffleDensity f e x)
  have htv' : (∑ x : Fin m → Fin a, |shuffleDensity f e x - 1|) / (2 * (a : ℝ)^m) ≤
      (1/2 : ℝ) * Real.sqrt
        ((∑ x : Fin m → Fin a, (shuffleDensity f e x - 1)^2) / (a : ℝ)^m) := by
    simpa using htv
  exact htv'.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (chi_square_le ha hn f e h0 hsum hfiber)) (by norm_num))

end ShuffleChiSquare


namespace ShuffleProbabilityMassModel

open scoped BigOperators

lemma scaled_likelihood_nonneg {a n : ℕ} (p : (Fin n → Fin a) → ℝ)
    (hp : ∀ x, 0 ≤ p x) : ∀ x, 0 ≤ (a : ℝ) ^ n * p x := by
  intro x
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg a) n) (hp x)

lemma scaled_likelihood_sum {a n : ℕ} (p : (Fin n → Fin a) → ℝ)
    (hsum : ∑ x, p x = 1) :
    (∑ x, (a : ℝ) ^ n * p x) = (a : ℝ) ^ n := by
  rw [← Finset.mul_sum, hsum, mul_one]

lemma scaled_likelihood_fiber {a n : ℕ} (ha : 0 < a) (hn : 0 < n)
    (p : (Fin n → Fin a) → ℝ)
    (hfiber : ∀ i x, ∑ v : Fin a, p (Function.update x i v) =
      1 / (a : ℝ) ^ (n - 1)) :
    ∀ i x, ∑ v : Fin a, (a : ℝ) ^ n * p (Function.update x i v) = (a : ℝ) := by
  intro i x
  rw [← Finset.mul_sum, hfiber]
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt ha)
  have hpow : (a : ℝ) ^ n = (a : ℝ) ^ (n - 1) * (a : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow]
  field_simp [ha0]

lemma embedding_size_le {n m : ℕ} (e : Fin n ↪ Fin m) : n ≤ m := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective

lemma output_mass_eq_likelihood {a n m : ℕ} (ha : 0 < a)
    (e : Fin n ↪ Fin m) (p : (Fin n → Fin a) → ℝ) (x : Fin m → Fin a) :
    (∑ σ : Equiv.Perm (Fin m), p (fun i => x (σ (e i)))) /
        ((m.factorial : ℝ) * (a : ℝ) ^ (m - n)) =
      ShuffleModel.shuffleDensity (fun y => (a : ℝ) ^ n * p y) e x / (a : ℝ) ^ m := by
  unfold ShuffleModel.shuffleDensity
  rw [← Finset.mul_sum]
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt ha)
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hpow : (a : ℝ) ^ m = (a : ℝ) ^ n * (a : ℝ) ^ (m - n) := by
    rw [← pow_add, Nat.add_sub_of_le (embedding_size_le e)]
  rw [hpow]
  field_simp [ha0, hfac]

lemma output_mass_nonneg {a n m : ℕ} (e : Fin n ↪ Fin m)
    (p : (Fin n → Fin a) → ℝ) (hp : ∀ x, 0 ≤ p x) (x : Fin m → Fin a) :
    0 ≤ (∑ σ : Equiv.Perm (Fin m), p (fun i => x (σ (e i)))) /
      ((m.factorial : ℝ) * (a : ℝ) ^ (m - n)) := by
  apply div_nonneg
  · exact Finset.sum_nonneg (fun _ _ => hp _)
  · positivity

lemma output_mass_sum {a n m : ℕ} (ha : 0 < a) (e : Fin n ↪ Fin m)
    (p : (Fin n → Fin a) → ℝ) (hsum : ∑ y, p y = 1) :
    (∑ x : Fin m → Fin a,
      (∑ σ : Equiv.Perm (Fin m), p (fun i => x (σ (e i)))) /
        ((m.factorial : ℝ) * (a : ℝ) ^ (m - n))) = 1 := by
  classical
  have hinner : ∀ σ : Equiv.Perm (Fin m),
      (∑ x : Fin m → Fin a, p (fun i => x (σ (e i)))) = (a : ℝ) ^ (m - n) := by
    intro σ
    have h := ShuffleCoreOrthogonality.sum_comp_embedding (e.trans σ.toEmbedding) p
    simpa only [Function.comp_def, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      hsum, mul_one] using h
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt ha)
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  exact div_self (mul_ne_zero hfac (pow_ne_zero _ ha0))

lemma scaled_likelihood_data {a n : ℕ} (ha : 0 < a) (hn : 0 < n)
    (p : (Fin n → Fin a) → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (hfiber : ∀ i x, ∑ v : Fin a, p (Function.update x i v) =
      1 / (a : ℝ) ^ (n - 1)) :
    (∀ x, 0 ≤ (a : ℝ) ^ n * p x) ∧
      (∑ x, (a : ℝ) ^ n * p x) = (a : ℝ) ^ n ∧
      (∀ i x, ∑ v : Fin a, (a : ℝ) ^ n * p (Function.update x i v) = (a : ℝ)) :=
  ⟨scaled_likelihood_nonneg p hp, scaled_likelihood_sum p hsum,
    scaled_likelihood_fiber ha hn p hfiber⟩

end ShuffleProbabilityMassModel



namespace ShuffleComplete

open ShuffleModel ShuffleProbabilityMassModel

/-- Total variation after genuine independent uniform padding and an independent uniform shuffle.
The original n-word law need not be exchangeable. -/
theorem mass_total_variation_le {n m a : ℕ} (ha : 0 < a) (hn : 0 < n)
    (p : (Fin n → Fin a) → ℝ) (e : Fin n ↪ Fin m)
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (hfiber : ∀ i x, ∑ v : Fin a, p (Function.update x i v) =
      1 / (a : ℝ)^(n-1)) :
    (∑ x : Fin m → Fin a,
      |(∑ σ : Equiv.Perm (Fin m), p (fun i => x (σ (e i)))) /
        ((m.factorial : ℝ) * (a : ℝ)^(m-n)) - 1 / (a : ℝ)^m|) / 2 ≤
      (1/2 : ℝ) * Real.sqrt (((a : ℝ)-1) / (Nat.choose m n : ℝ)) := by
  obtain ⟨h0, hsumf, hfiberf⟩ := scaled_likelihood_data ha hn p hp hsum hfiber
  have h := ShuffleChiSquare.total_variation_le ha hn
    (fun y => (a : ℝ)^n * p y) e h0 hsumf hfiberf
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  have hpoint (x : Fin m → Fin a) :
      |(∑ σ : Equiv.Perm (Fin m), p (fun i => x (σ (e i)))) /
        ((m.factorial : ℝ) * (a : ℝ)^(m-n)) - 1 / (a : ℝ)^m| =
      |shuffleDensity (fun y => (a : ℝ)^n * p y) e x - 1| / (a : ℝ)^m := by
    rw [output_mass_eq_likelihood ha e p x, ← sub_div, abs_div,
      abs_of_pos (pow_pos hapos m)]
  simp_rw [hpoint]
  rw [← Finset.sum_div]
  simpa only [div_div, mul_comm] using h

/-- The output mass is a probability distribution and satisfies the quantitative bound. -/
theorem padded_shuffle_probability_and_tv {n m a : ℕ} (ha : 0 < a) (hn : 0 < n)
    (p : (Fin n → Fin a) → ℝ) (e : Fin n ↪ Fin m)
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (hfiber : ∀ i x, ∑ v : Fin a, p (Function.update x i v) =
      1 / (a : ℝ)^(n-1)) :
    let q : (Fin m → Fin a) → ℝ := fun x =>
      (∑ σ : Equiv.Perm (Fin m), p (fun i => x (σ (e i)))) /
        ((m.factorial : ℝ) * (a : ℝ)^(m-n))
    (∀ x, 0 ≤ q x) ∧ (∑ x, q x) = 1 ∧
      ((∑ x, |q x - 1 / (a : ℝ)^m|) / 2 ≤
        (1/2 : ℝ) * Real.sqrt (((a : ℝ)-1) / (Nat.choose m n : ℝ))) :=
  ⟨output_mass_nonneg e p hp, output_mass_sum ha e p hsum,
    mass_total_variation_le ha hn p e hp hsum hfiber⟩

end ShuffleComplete


namespace ShuffleBinomialGrowth

open Filter
open scoped Topology

/-- Choosing one member from each of n disjoint k-blocks gives distinct n-subsets. -/
theorem pow_le_choose_mul (n k : ℕ) : k^n ≤ (n*k).choose n := by
  classical
  let F : (Fin n → Fin k) → {s : Finset (Fin n × Fin k) // s.card = n} := fun f =>
    ⟨Finset.univ.image (fun i => (i,f i)), by
      rw [Finset.card_image_of_injective _ (by
        intro i j hij
        exact congrArg Prod.fst hij), Finset.card_univ, Fintype.card_fin]⟩
  have hF : Function.Injective F := by
    intro f g hfg
    funext i
    have he : (F f).val = (F g).val := congrArg Subtype.val hfg
    have hi : (i,f i) ∈ (F g).val := by
      rw [← he]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
    have hji : j = i := congrArg Prod.fst hj
    subst j
    exact (congrArg Prod.snd hj).symm
  have hc := Fintype.card_le_of_injective F hF
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_finset_len,
    Fintype.card_prod] using hc

theorem pow_le_choose_square (n : ℕ) : n^n ≤ (n^2).choose n := by
  simpa only [pow_two] using pow_le_choose_mul n n

/-- An explicit polynomial rate after polynomial padding, for any fixed
exponential alphabet base b and any requested polynomial degree d. -/
theorem polynomial_padding_lower (n b d : ℕ) (hn : 1 ≤ n)
    (hb : b^2 ≤ n) (hd : 4*d ≤ n) :
    b^n * n^(2*d) ≤ (n^2).choose n := by
  have hb' : b^(2*n) ≤ n^n := by
    simpa only [pow_mul] using pow_le_pow_left' hb n
  have hd' : n^(4*d) ≤ n^n := pow_le_pow_right' hn hd
  have hs : (b^n * n^(2*d))^2 ≤ (n^n)^2 := by
    calc
      (b^n * n^(2*d))^2 = b^(n*2) * n^((2*d)*2) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
      _ = b^(2*n) * n^(4*d) := by
        congr 1 <;> congr 1 <;> ring
      _ ≤ n^n * n^n := Nat.mul_le_mul hb' hd'
      _ = (n^n)^2 := by rw [pow_two]
  exact ((sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp hs).trans
    (pow_le_choose_square n)

/-- For alphabet sizes at most b^n, the chi-squared square-root bound has
every prescribed polynomial decay rate once an explicit threshold is met. -/
theorem sqrt_binomial_le_pow_inverse (a n b d : ℕ) (ha : 1 ≤ a)
    (han : a ≤ b^n) (hn : 1 ≤ n) (hb : b^2 ≤ n) (hd : 4*d ≤ n) :
    Real.sqrt (((a : ℝ)-1) / ((n^2).choose n : ℝ)) ≤ 1/(n : ℝ)^d := by
  have hnat : a * n^(2*d) ≤ (n^2).choose n :=
    (Nat.mul_le_mul_right (n^(2*d)) han).trans (polynomial_padding_lower n b d hn hb hd)
  have hc : (a : ℝ) * (n : ℝ)^(2*d) ≤ ((n^2).choose n : ℝ) := by
    exact_mod_cast hnat
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hap : 0 < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ha)
  have hC : 0 < ((n^2).choose n : ℝ) := (mul_pos hap (pow_pos hnp _)).trans_le hc
  have hnum : ((a : ℝ)-1) * (n : ℝ)^(2*d) ≤ ((n^2).choose n : ℝ) := by
    exact (mul_le_mul_of_nonneg_right (by linarith : (a : ℝ)-1 ≤ a)
      (pow_nonneg hnp.le _)).trans hc
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [div_pow, one_pow]
  apply (div_le_div_iff₀ hC (sq_pos_of_pos (pow_pos hnp d))).mpr
  simpa only [one_mul, ← pow_mul, Nat.mul_comm d 2] using hnum

theorem half_sqrt_binomial_le_pow_inverse (a n b d : ℕ) (ha : 1 ≤ a)
    (han : a ≤ b^n) (hn : 1 ≤ n) (hb : b^2 ≤ n) (hd : 4*d ≤ n) :
    (1/2 : ℝ) * Real.sqrt (((a : ℝ)-1) / ((n^2).choose n : ℝ)) ≤
      1/(2*(n : ℝ)^d) := by
  have H := mul_le_mul_of_nonneg_left
    (sqrt_binomial_le_pow_inverse a n b d ha han hn hb hd) (by norm_num : 0 ≤ (1/2 : ℝ))
  simpa only [div_eq_mul_inv, mul_inv_rev, one_mul, mul_comm, mul_left_comm,
    mul_assoc] using H

/-- The finite bound implies negligible distance for any exponentially bounded
alphabet: every polynomially rescaled distance tends to zero. -/
theorem negligible_of_exponential_alphabet (a : ℕ → ℕ) (r : ℕ → ℝ) (b : ℕ)
    (ha : ∀ n, 1 ≤ a n) (hgrowth : ∀ n, 1 ≤ n → a n ≤ b^n)
    (hr : ∀ n, 0 ≤ r n)
    (hbound : ∀ n, 1 ≤ n → r n ≤
      (1/2 : ℝ) * Real.sqrt (((a n : ℝ)-1) / ((n^2).choose n : ℝ)))
    (d : ℕ) : Tendsto (fun n : ℕ => (n : ℝ)^d * r n) atTop (𝓝 0) := by
  have hupper : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)^d * r n ≤ 1/(2*(n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max (max 1 (b^2)) (4*(d+1)))] with n hn
    have hn1 : 1 ≤ n := by omega
    have hb : b^2 ≤ n := by omega
    have hd : 4*(d+1) ≤ n := by omega
    have hrate := (hbound n hn1).trans
      (half_sqrt_binomial_le_pow_inverse (a n) n b (d+1)
        (ha n) (hgrowth n hn1) hn1 hb hd)
    have hnp : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
    calc
      (n : ℝ)^d * r n ≤ (n : ℝ)^d * (1/(2*(n : ℝ)^(d+1))) :=
        mul_le_mul_of_nonneg_left hrate (pow_nonneg hnp.le _)
      _ = 1/(2*(n : ℝ)) := by rw [pow_succ]; field_simp
  have hu : Tendsto (fun n : ℕ => 1/(2*(n : ℝ))) atTop (𝓝 0) := by
    have H := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (1 : ℝ)).const_mul
      (1/2 : ℝ)
    simpa only [div_eq_mul_inv, mul_inv_rev, one_mul, mul_zero, zero_mul, mul_comm,
      mul_left_comm, mul_assoc] using H
  exact squeeze_zero' (Eventually.of_forall (fun n =>
    mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (hr n))) hupper hu

theorem exists_integer_exponential_base (C : ℝ) :
    ∃ b : ℕ, ∀ n : ℕ, Real.exp (C*(n : ℝ)) ≤ (b : ℝ)^n := by
  obtain ⟨b, hb⟩ := exists_nat_gt (Real.exp C)
  refine ⟨b, fun n => ?_⟩
  rw [mul_comm C, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_nonneg C) hb.le n

theorem negligible_of_real_exponential_alphabet (a : ℕ → ℕ) (r : ℕ → ℝ) (C : ℝ)
    (ha : ∀ n, 1 ≤ a n)
    (hgrowth : ∀ n, 1 ≤ n → (a n : ℝ) ≤ Real.exp (C*(n : ℝ)))
    (hr : ∀ n, 0 ≤ r n)
    (hbound : ∀ n, 1 ≤ n → r n ≤
      (1/2 : ℝ) * Real.sqrt (((a n : ℝ)-1) / ((n^2).choose n : ℝ)))
    (d : ℕ) : Tendsto (fun n : ℕ => (n : ℝ)^d * r n) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := exists_integer_exponential_base C
  apply negligible_of_exponential_alphabet a r b ha ?_ hr hbound d
  intro n hn
  have H := (hgrowth n hn).trans (hb n)
  exact_mod_cast H

end ShuffleBinomialGrowth


namespace ShuffleComplete

open Filter
open scoped Topology

/-- Polynomial padding hides every almost-fully-independent block even for exponentially
large alphabets. The distance is negligible uniformly over all admissible input laws. -/
theorem exponential_alphabet_negligible
    (a : ℕ → ℕ) (C : ℝ) (e : ∀ n : ℕ, Fin n ↪ Fin (n^2))
    (p : ∀ n : ℕ, (Fin n → Fin (a n)) → ℝ)
    (ha : ∀ n, 1 ≤ a n)
    (hgrowth : ∀ n, 1 ≤ n → (a n : ℝ) ≤ Real.exp (C*(n : ℝ)))
    (hp : ∀ n, 1 ≤ n → ∀ x, 0 ≤ p n x)
    (hsum : ∀ n, 1 ≤ n → ∑ x, p n x = 1)
    (hfiber : ∀ n, 1 ≤ n → ∀ i x,
      ∑ v : Fin (a n), p n (Function.update x i v) = 1 / (a n : ℝ)^(n-1)) :
    let q : (n : ℕ) → (Fin (n^2) → Fin (a n)) → ℝ := fun n x =>
      (∑ σ : Equiv.Perm (Fin (n^2)), p n (fun i => x (σ (e n i)))) /
        (((n^2).factorial : ℝ) * (a n : ℝ)^(n^2-n))
    ∀ d : ℕ, Tendsto
      (fun n : ℕ => (n : ℝ)^d *
        ((∑ x : Fin (n^2) → Fin (a n), |q n x - 1 / (a n : ℝ)^(n^2)|) / 2))
      atTop (𝓝 0) := by
  let r : ℕ → ℝ := fun n =>
    (∑ x : Fin (n^2) → Fin (a n),
      |(∑ σ : Equiv.Perm (Fin (n^2)), p n (fun i => x (σ (e n i)))) /
        (((n^2).factorial : ℝ) * (a n : ℝ)^(n^2-n)) - 1 / (a n : ℝ)^(n^2)|) / 2
  change ∀ d : ℕ, Tendsto (fun n : ℕ => (n : ℝ)^d * r n) atTop (𝓝 0)
  intro d
  apply ShuffleBinomialGrowth.negligible_of_real_exponential_alphabet a r C ha hgrowth ?_ ?_ d
  · intro n
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)
  · intro n hn
    exact mass_total_variation_le (Nat.succ_le_iff.mp (ha n))
      (Nat.succ_le_iff.mp hn) (p n) (e n) (hp n hn) (hsum n hn) (hfiber n hn)

end ShuffleComplete


/-- Exact-type proof of the proposed MathOverflow 248118 statement. -/
theorem OMA.solution : type_of% @OMA.S_mo_248118.main := by
  intro a C p ha hgrowth hp hsum hfiber
  exact ShuffleComplete.exponential_alphabet_negligible a C
    OMA.S_mo_248118.firstCoordinates p ha hgrowth hp hsum hfiber
