import OMAStatements.S_mo_475923
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

namespace OMA.S_mo_475923

/-! Optimal expected hitting time in a controlled fair binary tree. -/
namespace MO475923Bellman
open scoped ENNReal BigOperators

variable {S A : Type*} [Fintype A] [Nonempty A]





theorem fair_mono {x x' y y' : ℝ≥0∞} (hx : x ≤ x') (hy : y ≤ y') :
    fair x y ≤ fair x' y' := by unfold fair; gcongr

theorem fair_limit (x y : ℕ → ℝ≥0∞) (hx : Monotone x) (hy : Monotone y) :
    fair (⨆ n, x n) (⨆ n, y n) = ⨆ n, fair (x n) (y n) := by
  unfold fair
  rw [ENNReal.iSup_add_iSup_of_monotone hx hy, ENNReal.mul_iSup, ENNReal.add_iSup]

noncomputable def envelope (g : Model S A) : ℕ → S → ℝ≥0∞
  | 0, _ => 0
  | n+1, x => if g.terminal x then 0 else
      ⨅ a, fair (envelope g n (g.move x a true)) (envelope g n (g.move x a false))



noncomputable def value (g : Model S A) (x : S) := ⨆ n, envelope g n x

theorem envelope_step (g : Model S A) (n : ℕ) (x : S) :
    envelope g n x ≤ envelope g (n+1) x := by
  induction n generalizing x with
  | zero => exact bot_le
  | succ n ih =>
    simp only [envelope]
    split
    · exact le_rfl
    · exact iInf_mono fun a => fair_mono (ih _) (ih _)

theorem envelope_mono (g : Model S A) (x : S) : Monotone (fun n => envelope g n x) :=
  monotone_nat_of_le_succ fun n => envelope_step g n x

theorem below_truncated (g : Model S A) (p : Strategy S A) (n : ℕ) (h : History A) (x : S) :
    envelope g n x ≤ truncated g p n h x := by
  induction n generalizing h x with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [envelope,truncated]
    split
    · exact le_rfl
    · let C := ⨅ a, fair (envelope g n (g.move x a true)) (envelope g n (g.move x a false))
      calc
        C = (∑ a, p.weight h x a) * C := by rw [p.normalized, one_mul]
        _ = ∑ a, p.weight h x a * C := Finset.sum_mul _ _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro a _
          gcongr
          exact (iInf_le (fun b => fair (envelope g n (g.move x b true))
            (envelope g n (g.move x b false))) a).trans (fair_mono (ih _ _) (ih _ _))

theorem value_lower (g : Model S A) (p : Strategy S A) (x : S) : value g x ≤ expected g p x :=
  iSup_mono fun n => below_truncated g p n [] x

theorem value_eq (g : Model S A) (x : S) :
    value g x = if g.terminal x then 0 else
      ⨅ a, fair (value g (g.move x a true)) (value g (g.move x a false)) := by
  unfold value
  rw [← sup_iSup_nat_succ]
  have hz (z : ℝ≥0∞) : max 0 z = z := max_eq_right bot_le
  simp only [envelope, hz]
  split
  · simp
  · rw [iSup_iInf_of_monotone (f := fun a n => fair (envelope g n (g.move x a true))
         (envelope g n (g.move x a false))) (fun a => fun j k hjk =>
        fair_mono (envelope_mono g _ hjk) (envelope_mono g _ hjk))]
    apply iInf_congr
    intro a
    exact (fair_limit _ _ (envelope_mono g _) (envelope_mono g _)).symm

noncomputable def selector (g : Model S A) (x : S) : A :=
  Classical.choose (exists_eq_ciInf_of_finite
    (f := fun a => fair (value g (g.move x a true)) (value g (g.move x a false))))

theorem selector_min (g : Model S A) (x : S) :
    fair (value g (g.move x (selector g x) true)) (value g (g.move x (selector g x) false)) =
        ⨅ a, fair (value g (g.move x a true)) (value g (g.move x a false)) :=
  Classical.choose_spec (exists_eq_ciInf_of_finite
    (f := fun a => fair (value g (g.move x a true)) (value g (g.move x a false))))


theorem truncated_selector_le (g : Model S A) (n : ℕ) (h : History A) (x : S) :
    truncated g (stationary (selector g)) n h x ≤ value g x := by
  classical
  induction n generalizing h x with
  | zero => exact bot_le
  | succ n ih =>
    rw [value_eq g x]
    simp only [truncated]
    split
    · exact le_rfl
    · simp [stationary, ite_mul]
      intro i
      exact ((fair_mono (ih _ _) (ih _ _)).trans (selector_min g x).le).trans (iInf_le _ i)

theorem exact_optimal (g : Model S A) (x : S) :
    expected g (stationary (selector g)) x = value g x ∧
      ∀ p : Strategy S A, value g x ≤ expected g p x :=
  ⟨le_antisymm (iSup_le fun n => truncated_selector_le g n [] x)
     (value_lower g _ x), fun p => value_lower g p x⟩



theorem first_arrival_optimal (n K : ℕ) :
    ∃ f : Position n → Answers n,
      expected (firstArrival n K) (stationary f) (fun _ => 0) =
        ⨆ t, envelope (firstArrival n K) t (fun _ => 0) ∧
      ∀ p : Strategy (Position n) (Answers n),
        value (firstArrival n K) (fun _ => 0) ≤ expected (firstArrival n K) p (fun _ => 0) :=
  ⟨selector _, exact_optimal _ _⟩

end MO475923Bellman

namespace MO475923Bellman
open scoped ENNReal BigOperators

theorem envelope_super {S A : Type*} [Fintype A] [Nonempty A] (g : Model S A)
    (v : S → ℝ≥0∞) (hv : ∀ x, g.terminal x = false →
      ∃ a, fair (v (g.move x a true)) (v (g.move x a false)) ≤ v x) :
    ∀ n x, envelope g n x ≤ v x := by
  intro n
  induction n with
  | zero => intro _; exact bot_le
  | succ n ih =>
    intro x
    simp only [envelope]
    split
    · exact bot_le
    · rename_i ht
      have hx : g.terminal x = false := by simpa using ht
      obtain ⟨a, ha⟩ := hv x hx
      exact (iInf_le _ a).trans ((fair_mono (ih _) (ih _)).trans ha)

noncomputable def productCost {n : ℕ} (K : ℕ) (i j : Fin n) (x : Position n) : ℝ≥0∞ :=
  ENNReal.ofReal (((K : ℝ) - (x i : ℝ)) * ((K : ℝ) - (x j : ℝ)))

theorem product_exit_identity (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    fair (ENNReal.ofReal ((a-1)*(b+1))) (ENNReal.ofReal ((a+1)*(b-1))) =
      ENNReal.ofReal (a*b) := by
  have h1 : 0 ≤ (a-1)*(b+1) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (a+1)*(b-1) := mul_nonneg (by linarith) (by linarith)
  have hθ : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2 : ℝ) := by norm_num [ENNReal.ofReal_div_of_pos]
  unfold fair
  rw [hθ, ← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2)]
  have h := ENNReal.ofReal_add (by norm_num : (0:ℝ)≤1)
    (mul_nonneg (by norm_num : (0:ℝ)≤1/2) (add_nonneg h1 h2))
  rw [ENNReal.ofReal_one] at h
  rw [← h]
  congr 1
  ring

theorem two_fallback {n : ℕ} (K : ℕ) (i j : Fin n) (hij : i ≠ j) (x : Position n) :
    value (firstArrival n K) x ≤ productCost K i j x := by
  classical
  apply iSup_le
  intro horizon
  apply envelope_super (firstArrival n K) (productCost K i j) _ horizon x
  intro x ht
  let a : Answers n := fun r => decide (r = i)
  have hj : j ≠ i := Ne.symm hij
  have hxi : x i < (K : ℤ) := by
    by_contra hh
    have hex : ∃ r, (K : ℤ) ≤ x r := ⟨i, by omega⟩
    simp [firstArrival,hex] at ht
  have hxj : x j < (K : ℤ) := by
    by_contra hh
    have hex : ∃ r, (K : ℤ) ≤ x r := ⟨j, by omega⟩
    simp [firstArrival,hex] at ht
  have hi' : (1:ℝ) ≤ (K:ℝ) - (x i : ℝ) := by exact_mod_cast (show (1:ℤ) ≤ (K:ℤ)-x i by omega)
  have hj' : (1:ℝ) ≤ (K:ℝ) - (x j : ℝ) := by exact_mod_cast (show (1:ℤ) ≤ (K:ℤ)-x j by omega)
  use a
  apply le_of_eq
  simp [productCost, firstArrival, a, hj]
  convert product_exit_identity _ _ hi' hj' using 2 <;> push_cast <;> ring_nf

theorem first_arrival_finite (n K : ℕ) (hn : 2 ≤ n) :
    value (firstArrival n K) (fun _ => 0) ≤ (K:ℝ≥0∞)^2 := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  have h := two_fallback K i j hij (fun _ => 0)
  simpa [productCost,pow_two,ENNReal.ofReal_mul (by positivity : (0:ℝ)≤K)] using h

end MO475923Bellman
namespace MO475923Tree
open Filter Topology
variable {S : Type*}

structure Chain (S : Type*) where
  alive : S → Bool
  next : S → Bool → S

noncomputable def one (c : Chain S) (v : S → ℝ) (x : S) : ℝ :=
  if c.alive x then (v (c.next x true) + v (c.next x false))/2 else v x

noncomputable def mean (c : Chain S) : ℕ → (S → ℝ) → S → ℝ
  | 0,v,x => v x
  | n+1,v,x => one c (mean c n v) x

noncomputable def live (c : Chain S) (x : S) : ℝ := if c.alive x then 1 else 0

noncomputable def cost (c : Chain S) : ℕ → S → ℝ
  | 0,_ => 0
  | n+1,x => live c x + one c (cost c n) x

theorem one_const (c : Chain S) (k : ℝ) (x : S) : one c (fun _ => k) x = k := by
  simp only [one]; split <;> ring

theorem one_linear (c : Chain S) (u v : S → ℝ) (p q : ℝ) (x : S) :
    one c (fun z => p*u z+q*v z) x = p*one c u x+q*one c v x := by
  simp only [one]; split <;> ring

theorem one_mono (c : Chain S) {u v : S → ℝ} (h : ∀ x, u x ≤ v x) (x : S) :
    one c u x ≤ one c v x := by
  simp only [one]; split
  · linarith [h (c.next x true), h (c.next x false)]
  · exact h x

theorem mean_mono (c : Chain S) {u v : S → ℝ} (h : ∀ x, u x ≤ v x) (n : ℕ) :
    ∀ x, mean c n u x ≤ mean c n v x := by
  induction n with
  | zero => exact h
  | succ n ih => exact one_mono c ih

theorem mean_const (c : Chain S) (k : ℝ) (n : ℕ) (x : S) : mean c n (fun _ => k) x = k := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [mean, one, ih]; split <;> ring

theorem mean_linear (c : Chain S) (u v : S → ℝ) (p q : ℝ) (n : ℕ) (x : S) :
    mean c n (fun z => p*u z+q*v z) x = p*mean c n u x+q*mean c n v x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [mean, one, ih]; split <;> ring

theorem mean_add_time (c : Chain S) (n j : ℕ) (u : S → ℝ) (x : S) :
    mean c (n+j) u x = mean c n (mean c j u) x := by
  induction n generalizing x with
  | zero => simp [mean]
  | succ n ih => simp only [Nat.succ_add, mean, one, ih]

theorem cost_add_time (c : Chain S) (n j : ℕ) (x : S) :
    cost c (n+j) x = cost c n x + mean c n (cost c j) x := by
  induction n generalizing x with
  | zero => simp [cost,mean]
  | succ n ih =>
    simp only [Nat.succ_add,cost,mean,ih]
    have h := one_linear c (cost c n) (mean c n (cost c j)) 1 1 x
    simp only [one_mul] at h
    rw [funext ih, h]; ring

theorem cost_succ (c : Chain S) (n : ℕ) (x : S) :
    cost c (n+1) x = cost c n x + mean c n (live c) x := by
  rw [cost_add_time]
  have h : cost c 1 = live c := by funext y; simp [cost,one,live]
  rw [h]

theorem mean_live_nonneg (c : Chain S) (n : ℕ) (x : S) : 0 ≤ mean c n (live c) x := by
  rw [← mean_const c 0 n x]
  apply mean_mono
  intro y
  unfold live
  split <;> norm_num

theorem cost_monotone (c : Chain S) (x : S) : Monotone (fun n => cost c n x) :=
  monotone_nat_of_le_succ fun n => by rw [cost_succ]; linarith [mean_live_nonneg c n x]

theorem survival_vanishes (c : Chain S) (x : S) (h : BddAbove (Set.range fun n => cost c n x)) :
    Tendsto (fun n => mean c n (live c) x) atTop (𝓝 0) := by
  have h1 := tendsto_atTop_ciSup (cost_monotone c x) h
  have h2 := h1.comp (tendsto_add_atTop_nat 1)
  have hd := h2.sub h1
  convert hd using 1
  · funext n
    simp [Function.comp_def,cost_succ]
  · simp

/-- Each coordinate is a simple symmetric walk up to absorption. -/
def SymmetricCoordinate (c : Chain S) (z : S → ℝ) : Prop :=
  ∀ x, c.alive x = true →
    (z (c.next x true)=z x+1 ∧ z (c.next x false)=z x-1) ∨
    (z (c.next x true)=z x-1 ∧ z (c.next x false)=z x+1)

theorem moment (c : Chain S) (z : S → ℝ) (hz : SymmetricCoordinate c z)
    (a : ℝ) (n : ℕ) (x : S) :
    mean c n (fun y => (z y-a)^2) x = (z x-a)^2 + cost c n x := by
  induction n generalizing x with
  | zero => simp [mean,cost]
  | succ n ih =>
    simp only [mean,cost,ih,one,live]
    split
    · rename_i hh
      rcases hz x hh with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;> rw [hl,hr] <;> ring
    · ring

theorem finite_mean_continuous (c : Chain S) (n : ℕ) (f : ℕ → S → ℝ) (g : S → ℝ)
    (h : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (g x))) (x : S) :
    Tendsto (fun j => mean c n (f j) x) atTop (𝓝 (mean c n g x)) := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih =>
    simp only [mean,one]
    split
    · exact ((ih _).add (ih _)).div_const 2
    · exact ih x

theorem tail_split (c : Chain S) (z : S → ℝ) (hz : SymmetricCoordinate c z)
    (a : ℝ) (t j : ℕ) (x : S) :
    mean c (t+j) (fun y => live c y * (z y-a)^2) x ≤
      2 * mean c t (fun y => (z y-a)^2 * mean c j (live c) y) x +
      2 * (cost c (t+j) x - cost c t x) := by
  have stage (y : S) :
      mean c j (fun w => live c w * (z w-a)^2) y ≤
        2*((z y-a)^2 * mean c j (live c) y) + 2*cost c j y := by
    have h := mean_mono c (u:=fun w => live c w*(z w-a)^2)
      (v:=fun w => (2*(z y-a)^2)*live c w + 2*(z w-z y)^2) (fun w => by
        simp only [live]
        split <;> nlinarith [sq_nonneg ((z w-z y)-(z y-a)),sq_nonneg (z w-z y)]) j y
    rw [mean_linear, moment c z hz (z y) j y] at h
    nlinarith
  rw [mean_add_time, cost_add_time]
  have h := mean_mono c stage t x
  rw [mean_linear] at h
  linarith

end MO475923Tree

namespace MO475923Tree
open Filter Topology
variable {S : Type*}

theorem live_sq_nonneg (c : Chain S) (z : S → ℝ) (a : ℝ) (n : ℕ) (x : S) :
    0 ≤ mean c n (fun y => live c y * (z y-a)^2) x := by
  rw [← mean_const c 0 n x]
  apply mean_mono
  intro y
  simp only [live]
  split <;> nlinarith [sq_nonneg (z y-a)]

theorem live_sq_vanishes (c : Chain S) (H : ∀ x, BddAbove (Set.range fun n => cost c n x))
    (z : S → ℝ) (hz : SymmetricCoordinate c z) (a : ℝ) (x : S) :
    Tendsto (fun n => mean c n (fun y => live c y * (z y-a)^2) x) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro k hk
    exact Eventually.of_forall fun n => hk.trans_le (live_sq_nonneg c z a n x)
  · intro ε hε
    let L := ⨆ n, cost c n x
    have hL : Tendsto (fun n => cost c n x) atTop (𝓝 L) := tendsto_atTop_ciSup (cost_monotone c x) (H x)
    have hd : Tendsto (fun t => 2*(L-cost c t x)) atTop (𝓝 0) := by
      simpa only [sub_self,mul_zero] using ((tendsto_const_nhds (x := L) (f := (atTop : Filter ℕ))).sub hL).const_mul 2
    obtain ⟨t,ht⟩ := (hd.eventually_lt_const (show 0<ε/2 by linarith)).exists
    have hc (y : S) : Tendsto (fun j => (z y-a)^2 * mean c j (live c) y) atTop (𝓝 0) := by
      simpa using (survival_vanishes c y (H y)).const_mul ((z y-a)^2)
    have hf := (finite_mean_continuous c t _ (fun _ => 0) hc x).const_mul 2
    rw [mean_const,mul_zero] at hf
    obtain ⟨k,hk⟩ := eventually_atTop.1 (hf.eventually_lt_const (show 0<ε/2 by linarith))
    apply eventually_atTop.2
    use t+k
    intro n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show t≤n by omega)
    have hj : k≤j := by omega
    have hb := tail_split c z hz a t j x
    have hcost : cost c (t+j) x ≤ L := le_ciSup (H x) (t+j)
    linarith [hk j hj]

theorem mean_tail_bound (c : Chain S) (H : ∀ x, BddAbove (Set.range fun n => cost c n x))
    (z w : S → ℝ) (hz : SymmetricCoordinate c z) (hw : SymmetricCoordinate c w)
    (a : ℝ) (F : S → ℝ)
    (hF : ∀ y, 0 ≤ F y ∧ F y ≤ live c y * ((z y-a)^2 + (w y-a)^2)) (x : S) :
    Tendsto (fun n => mean c n F x) atTop (𝓝 0) := by
  have hn (n : ℕ) : 0 ≤ mean c n F x := by
    rw [← mean_const c 0 n x]; exact mean_mono c (fun y => (hF y).1) n x
  have hp (n : ℕ) : mean c n F x ≤ mean c n (fun y => live c y*(z y-a)^2) x +
      mean c n (fun y => live c y*(w y-a)^2) x := by
    have h := mean_mono c (fun y => (hF y).2) n x
    have he := mean_linear c (fun y => live c y*(z y-a)^2) (fun y => live c y*(w y-a)^2) 1 1 n x
    simpa only [mul_add,one_mul] using h.trans_eq (by simpa only [mul_add,one_mul] using he)
  apply squeeze_zero hn hp
  simpa using (live_sq_vanishes c H z hz a x).add (live_sq_vanishes c H w hw a x)

end MO475923Tree

namespace MO475923Verification
open MO475923Bellman MO475923Tree Filter Topology
open scoped ENNReal
variable {S A : Type*} [Fintype A] [Nonempty A]

noncomputable def chainOf (g : Model S A) (f : S → A) : Chain S :=
  ⟨fun x => !(g.terminal x), fun x b => g.move x (f x) b⟩

theorem cost_dead (c : Chain S) (x : S) (h : c.alive x=false) (n : ℕ) : cost c n x=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cost,live,one,h,ih]

theorem cost_nonneg (c : Chain S) (n : ℕ) (x : S) : 0 ≤ cost c n x :=
  (cost_monotone c x) (Nat.zero_le n)

theorem mean_nonneg (c : Chain S) (F : S → ℝ) (hp : ∀ x, 0≤F x) (n : ℕ) (x : S) :
    0 ≤ mean c n F x := by
  rw [← mean_const c 0 n x]
  exact mean_mono c hp n x

theorem fair_cast (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    fair (ENNReal.ofReal x) (ENNReal.ofReal y) = ENNReal.ofReal (1+(x+y)/2) := by
  unfold fair
  have hθ : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2 : ℝ) := by norm_num [ENNReal.ofReal_div_of_pos]
  rw [hθ, ← ENNReal.ofReal_add hx hy, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2),
    ENNReal.ofReal_add (by norm_num : (0:ℝ)≤1) (by positivity : 0 ≤ (x+y)/2), ENNReal.ofReal_one]
  congr 2
  ring

theorem stationary_real (g : Model S A) (f : S → A) (n : ℕ) (h : History A) (x : S) :
    truncated g (stationary f) n h x = ENNReal.ofReal (cost (chainOf g f) n x) := by
  classical
  induction n generalizing h x with
  | zero => simp [truncated,cost]
  | succ n ih =>
    by_cases ht : g.terminal x = true
    · have ha : (chainOf g f).alive x=false := by simp [chainOf,ht]
      simp [truncated,ht,cost_dead _ _ ha]
    · have ha : (chainOf g f).alive x=true := by simp [chainOf,ht]
      simp only [truncated,ht,if_false,ih,cost,live,one,ha,if_true]
      simp only [stationary,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      exact fair_cast _ _ (cost_nonneg _ _ _) (cost_nonneg _ _ _)

theorem value_finite {n : ℕ} (K : ℕ) (hn : 2≤n) (x : Position n) :
    value (firstArrival n K) x ≠ ∞ := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i≠j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (two_fallback K i j hij x)

theorem optimal_cost_le {n : ℕ} (K : ℕ) (hn : 2≤n) (d : ℕ) (x : Position n) :
    cost (chainOf (firstArrival n K) (selector (firstArrival n K))) d x ≤
      (value (firstArrival n K) x).toReal := by
  apply (ENNReal.ofReal_le_iff_le_toReal (value_finite K hn x)).mp
  rw [←stationary_real _ _ _ []]
  exact truncated_selector_le _ _ _ _

theorem coordinate_symmetric {n : ℕ} (K : ℕ) (f : Position n → Answers n) (i : Fin n) :
    SymmetricCoordinate (chainOf (firstArrival n K) f) (fun x => (x i : ℝ)) := by
  intro x _
  cases hb : f x i <;> simp [chainOf,firstArrival,hb]

noncomputable def withFallback (g : Model S A) (B : S → ℝ≥0∞) : ℕ → S → ℝ≥0∞
  | 0,x => B x
  | n+1,x => if g.terminal x then 0 else
      ⨅ a, fair (withFallback g B n (g.move x a true)) (withFallback g B n (g.move x a false))

theorem fallback_above (g : Model S A) (B : S → ℝ≥0∞) (hB : ∀ x, value g x ≤ B x) :
    ∀ n x, value g x ≤ withFallback g B n x := by
  intro n
  induction n with
  | zero => exact hB
  | succ n ih =>
    intro x
    rw [value_eq g x]
    unfold withFallback
    split
    · exact le_rfl
    · exact iInf_mono fun a => fair_mono (ih _) (ih _)

theorem fallback_real (g : Model S A) (f : S → A) (F : S → ℝ) (hF : ∀ x, 0 ≤ F x)
    (n : ℕ) (x : S) :
    withFallback g (fun y => ENNReal.ofReal (F y)) n x ≤
      ENNReal.ofReal (cost (chainOf g f) n x + mean (chainOf g f) n F x) := by
  let c := chainOf g f
  induction n generalizing x with
  | zero => simp [withFallback,cost,mean]
  | succ n ih =>
    by_cases ht : g.terminal x = true
    · simp [withFallback,ht]
    · have ha : c.alive x=true := by simp [c,chainOf,ht]
      simp only [withFallback,ht,if_false]
      refine (iInf_le _ (f x)).trans ((fair_mono (ih _) (ih _)).trans ?_)
      rw [fair_cast _ _ (add_nonneg (cost_nonneg _ _ _) (mean_nonneg _ _ hF _ _))
        (add_nonneg (cost_nonneg _ _ _) (mean_nonneg _ _ hF _ _))]
      apply le_of_eq
      congr 1
      change 1 + _ = cost c (n+1) x + mean c (n+1) F x
      simp only [cost,mean,one,live,ha,if_true]
      change 1 + ((cost c n (c.next x true) + mean c n F (c.next x true)) +
        (cost c n (c.next x false) + mean c n F (c.next x false)))/2 = _
      ring

theorem lower_from_drift (c : Chain S) (F : S → ℝ)
    (h : ∀ x, F x ≤ live c x+one c F x) (n : ℕ) (x : S) :
    F x ≤ cost c n x + mean c n F x := by
  induction n generalizing x with
  | zero => simp [cost,mean]
  | succ n ih =>
    calc
      _ ≤ live c x + one c F x := h x
      _ ≤ live c x + one c (fun y => cost c n y + mean c n F y) x :=
        add_le_add_right (one_mono c ih x) _
      _ = _ := by
        have he := one_linear c (cost c n) (mean c n F) 1 1 x
        simp only [one_mul] at he
        simp only [cost,mean,he]; ring

end MO475923Verification

namespace MO475923Verification
open MO475923Bellman MO475923Tree Filter Topology
open scoped ENNReal

theorem verify_on {n K : ℕ} (hn : 2≤n) (i j : Fin n)
    (good : Position n → Prop) (F : Position n → ℝ)
    (hterminal : ∀ x, good x → (firstArrival n K).terminal x=true → F x=0)
    (hbound : ∀ x, good x → 0≤F x ∧ F x ≤ ((x i:ℝ)-K)^2+((x j:ℝ)-K)^2)
    (hstable : ∀ x, good x → (firstArrival n K).terminal x=false → ∀ u bit,
        good ((firstArrival n K).move x u bit))
    (hstep : ∀ x, good x → (firstArrival n K).terminal x=false →
      (∀ u, F x ≤ 1+(F ((firstArrival n K).move x u true)+F ((firstArrival n K).move x u false))/2) ∧
      (∃ u, F x = 1+(F ((firstArrival n K).move x u true)+F ((firstArrival n K).move x u false))/2))
    (s : Position n) (hs : good s) : value (firstArrival n K) s = ENNReal.ofReal (F s) := by
  classical
  let g := firstArrival n K
  have hu (d : ℕ) : ∀ x, good x → envelope g d x ≤ ENNReal.ofReal (F x) := by
    induction d with
    | zero => intro x _; exact bot_le
    | succ d ih =>
      intro x hx
      simp only [envelope]
      split
      · exact bot_le
      · rename_i h
        have ht : g.terminal x=false := by simpa using h
        obtain ⟨u,he⟩ := (hstep x hx ht).2
        have ht' := hstable x hx ht u true
        have hf' := hstable x hx ht u false
        refine (iInf_le _ u).trans ((fair_mono (ih _ ht') (ih _ hf')).trans ?_)
        rw [fair_cast _ _ (hbound _ ht').1 (hbound _ hf').1,←he]
  apply le_antisymm (iSup_le fun d => hu d s hs)
  apply (ENNReal.ofReal_le_iff_le_toReal (value_finite K hn s)).mpr
  let c := chainOf g (selector g)
  let f := fun x => if good x then F x else 0
  have hb (x) : 0 ≤ f x := by dsimp [f]; split <;> first | exact (hbound _ ‹_›).1 | exact le_rfl
  have H (x) : BddAbove (Set.range fun d => cost c d x) := by
    use (value g x).toReal
    rintro _ ⟨d,rfl⟩
    exact optimal_cost_le K hn d x
  have hdom (x) : 0≤f x ∧ f x ≤ live c x * (((x i:ℝ)-K)^2+((x j:ℝ)-K)^2) := by
    refine ⟨hb _,?_⟩
    by_cases hx : good x <;> by_cases ht : g.terminal x = true
    · simp [f,hx,hterminal _ hx ht,live,c,chainOf,ht]
    · simpa [f,hx,live,c,chainOf,ht] using (hbound _ hx).2
    · simp [f,hx,live,c,chainOf,ht]
    · simp [f,hx,live,c,chainOf,ht]; positivity
  have tail : Tendsto (fun d => mean c d f s) atTop (𝓝 0) :=
    mean_tail_bound c H _ _ (coordinate_symmetric K _ i) (coordinate_symmetric K _ j) (K:ℝ) f hdom s
  have drift (x) : f x ≤ live c x+one c f x := by
    by_cases ht : g.terminal x=true
    · simp [c,live,one,chainOf,ht]
    · have hfalse : g.terminal x=false := by simpa using ht
      by_cases hx : good x
      · have hy1 := hstable x hx hfalse (selector g x) true
        have hy2 := hstable x hx hfalse (selector g x) false
        simpa [f,hx,hy1,hy2,live,one,c,chainOf,ht,g] using (hstep x hx hfalse).1 (selector g x)
      · have l := hb (c.next x true)
        have r := hb (c.next x false)
        have hca : c.alive x=true := by simp [c,chainOf,ht]
        simp only [one,live,hca,if_true]
        rw [show f x=0 by simp [f,hx]]
        linarith
  have ha (d) := (lower_from_drift c f drift d s).trans
    (add_le_add_left (optimal_cost_le K hn d s) (mean c d f s))
  have lim : Tendsto (fun d => (value g s).toReal + mean c d f s) atTop (𝓝 ((value g s).toReal)) := by
    simpa only [add_zero] using tail.const_add ((value g s).toReal)
  simp only [f,hs,if_true] at ha
  exact ge_of_tendsto lim (Eventually.of_forall ha)

end MO475923Verification

namespace MO475923Brackets
open MO475923Bellman MO475923Tree MO475923Verification Filter Topology
open scoped ENNReal

theorem live_dist {n : ℕ} (K : ℕ) (x : Position n) (hx : (firstArrival n K).terminal x≠true)
    (i : Fin n) : 0 ≤ (K:ℤ)-x i := by
  by_contra h
  have he : ∃ j, (K:ℤ)≤x j := ⟨i,by omega⟩
  simpa [firstArrival,he] using hx

theorem fallback_cast_live {n : ℕ} (K : ℕ) (i j : Fin n) (x : Position n)
    (hx : (firstArrival n K).terminal x≠true) :
    (fallbackNat K i j x:ℝ) = ((K:ℝ)-(x i:ℝ))*((K:ℝ)-(x j:ℝ)) := by
  have castD (k : Fin n) : (((K:ℤ)-x k).toNat:ℝ) = (K:ℝ)-(x k:ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (live_dist K x hx k)]
    push_cast
    rfl
  simp [fallbackNat,hx,castD]

theorem bracket_above {n : ℕ} (K : ℕ) (i j : Fin n) (hij : i≠j) (d : ℕ) (x : Position n) :
    value (firstArrival n K) x ≤
    withFallback (firstArrival n K) (fun y => ENNReal.ofReal (fallbackNat K i j y:ℝ)) d x := by
  apply fallback_above
  intro y
  by_cases hy : (firstArrival n K).terminal y=true
  · rw [value_eq]
    simp [hy]
  · rw [fallback_cast_live K i j y hy]
    exact two_fallback K i j hij y

theorem tail_zero {n : ℕ} (K : ℕ) (hn : 2≤n) (i j : Fin n) (x : Position n) :
    Tendsto (fun d => mean (chainOf (firstArrival n K) (selector (firstArrival n K))) d
      (fun y => (fallbackNat K i j y:ℝ)) x) atTop (𝓝 0) := by
  let g := firstArrival n K
  let c := chainOf g (selector g)
  have hb (y : Position n) : BddAbove (Set.range (fun d => MO475923Tree.cost c d y)) :=
    ⟨(value g y).toReal, by rintro _ ⟨d,rfl⟩; exact optimal_cost_le K hn d y⟩
  apply mean_tail_bound c hb (fun y => (y i:ℝ)) (fun y => (y j:ℝ))
    (coordinate_symmetric K _ i) (coordinate_symmetric K _ j) (K:ℝ)
  intro y
  refine ⟨by positivity,?_⟩
  by_cases hy : g.terminal y=true
  · simp [fallbackNat,live,chainOf,c,g] at hy ⊢
    simp [hy]
  · rw [fallback_cast_live K i j y hy]
    have hy' : c.alive y=true := by simp [c,chainOf,hy]
    simp only [live,hy',if_true,one_mul]
    nlinarith only [sq_nonneg ((y i:ℝ)-K),sq_nonneg ((y j:ℝ)-K),
      sq_nonneg ((y i:ℝ)-(y j:ℝ))]

/-- Both endpoints converge to the same value in the ordinary real numbers. -/
theorem limiting_brackets {n : ℕ} (K : ℕ) (hn : 2≤n) (i j : Fin n) (hij : i≠j)
    (x : Position n) :
    Tendsto (fun d => (envelope (firstArrival n K) d x).toReal) atTop
      (𝓝 (value (firstArrival n K) x).toReal) ∧
    Tendsto (fun d => (withFallback (firstArrival n K)
      (fun y => ENNReal.ofReal (fallbackNat K i j y:ℝ)) d x).toReal) atTop
      (𝓝 (value (firstArrival n K) x).toReal) := by
  let g := firstArrival n K
  let f := selector g
  let c := chainOf g f
  let F := fun y : Position n => (fallbackNat K i j y:ℝ)
  have hFi (y) : 0≤F y := by apply Nat.cast_nonneg
  have hv : value g x ≠ ∞ := value_finite K hn x
  constructor
  · apply (ENNReal.tendsto_toReal_iff (fun d => ne_top_of_le_ne_top hv
      (show envelope g d x ≤ value g x from le_iSup (fun t : ℕ => envelope g t x) d)) hv).mpr
    exact tendsto_atTop_iSup (envelope_mono g x)
  · have htail : Tendsto (fun d => mean c d F x) atTop (𝓝 0) := tail_zero K hn i j x
    have htop := (tendsto_const_nhds (x := (value g x).toReal) (f := (atTop : Filter ℕ))).add htail
    rw [add_zero] at htop
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
    · intro d
      have hu := fallback_real g f F hFi d x
      exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu)
        (bracket_above K i j hij d x)
    · intro d
      have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top (fallback_real g f F hFi d x)
      rw [ENNReal.toReal_ofReal (add_nonneg (cost_nonneg _ _ _) (mean_nonneg _ _ hFi _ _))] at hu
      exact hu.trans (add_le_add (optimal_cost_le K hn d x) le_rfl)

end MO475923Brackets

namespace MO475923Brackets
open MO475923Bellman MO475923Tree MO475923Verification Filter Topology
open scoped ENNReal
variable {S A : Type*} [Fintype A] [Nonempty A]

theorem decode_ge_zero (d z : ℕ) : 0 ≤ decode d z := by
  unfold decode; positivity

theorem decode_mono (d : ℕ) : Monotone (decode d) := by
  intro x y h; unfold decode
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem decode_step (d a b : ℕ) :
    ENNReal.ofReal (decode (d+1) (2^(d+1)+a+b)) =
      fair (ENNReal.ofReal (decode d a)) (ENNReal.ofReal (decode d b)) := by
  rw [fair_cast _ _ (decode_ge_zero _ _) (decode_ge_zero _ _)]
  congr 1
  simp only [decode,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  field_simp <;> push_cast <;> ring

theorem numerator_correct (g : Model S A) (B : S → ℕ) (d : ℕ) (x : S) :
    ENNReal.ofReal (decode d (numerator g B d x)) =
      withFallback g (fun y => ENNReal.ofReal (B y:ℝ)) d x := by
  induction d generalizing x with
  | zero => simp [numerator,withFallback,decode]
  | succ d ih =>
    by_cases hx : g.terminal x=true
    · simp [numerator,withFallback,hx,decode]
    simp only [numerator,withFallback,hx,if_false]
    let F := fun a => 2^(d+1)+numerator g B d (g.move x a true)+numerator g B d (g.move x a false)
    change ENNReal.ofReal (decode (d+1) (Finset.univ.inf' Finset.univ_nonempty F)) = _
    have he (a : A) : ENNReal.ofReal (decode (d+1) (F a)) =
        fair (withFallback g (fun y => ENNReal.ofReal (B y:ℝ)) d (g.move x a true))
             (withFallback g (fun y => ENNReal.ofReal (B y:ℝ)) d (g.move x a false)) := by
      unfold F; rw [decode_step,ih,ih]
    apply le_antisymm
    · apply le_iInf
      intro a
      rw [← he]
      exact ENNReal.ofReal_le_ofReal (decode_mono _
        (Finset.inf'_le _ (Finset.mem_univ a)))
    · obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty F
      rw [ha,he]
      exact iInf_le _ a

theorem lower_zero (g : Model S A) (d : ℕ) (x : S) :
    withFallback g (fun _ => 0) d x = envelope g d x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => simp only [withFallback,envelope,ih]

/-- Exact integer recursions converge from opposite sides. Any positive requested
precision is eventually certified by the gap between computable dyadics. -/
theorem certified_dyadics {n : ℕ} (K : ℕ) (hn : 2≤n) (i j : Fin n) (hij : i≠j)
    (x : Position n) (ε : ℝ) (hε : 0<ε) :
    ∃ d : ℕ,
      let g := firstArrival n K
      let lo := decode d (numerator g (fun _ => 0) d x)
      let hi := decode d (numerator g (fallbackNat K i j) d x)
      lo ≤ (value g x).toReal ∧ (value g x).toReal ≤ hi ∧ hi-lo < ε := by
  let g := firstArrival n K
  let U := fun d => withFallback g (fun y => ENNReal.ofReal (fallbackNat K i j y:ℝ)) d x
  have hlo (d) : ENNReal.ofReal (decode d (numerator g (fun _ => 0) d x)) = envelope g d x := by
    simpa only [Nat.cast_zero,ENNReal.ofReal_zero,lower_zero] using
      numerator_correct g (fun _ => 0) d x
  have hhi (d) : ENNReal.ofReal (decode d (numerator g (fallbackNat K i j) d x)) = U d :=
    numerator_correct g _ d x
  obtain ⟨hl,hu⟩ := limiting_brackets K hn i j hij x
  have hgap := hu.sub hl
  rw [sub_self] at hgap
  obtain ⟨d,hd⟩ := (hgap.eventually_lt_const hε).exists
  refine ⟨d,?_,?_,?_⟩
  · apply (ENNReal.ofReal_le_iff_le_toReal (value_finite K hn x)).mp
    rw [hlo]
    exact le_iSup (fun t : ℕ => envelope g t x) d
  · have H := ENNReal.toReal_mono (by rw [←hhi]; exact ENNReal.ofReal_ne_top)
      (show value g x ≤ U d from bracket_above K i j hij d x)
    rw [←hhi,ENNReal.toReal_ofReal (decode_ge_zero _ _)] at H
    exact H
  · change (U d).toReal-(envelope g d x).toReal < ε at hd
    rw [←hhi,←hlo,ENNReal.toReal_ofReal (decode_ge_zero _ _),
      ENNReal.toReal_ofReal (decode_ge_zero _ _)] at hd
    exact hd

end MO475923Brackets

namespace MO475923Brackets
open MO475923Bellman MO475923Verification
open scoped ENNReal

def gapLt {n : ℕ} (K : ℕ) (i j : Fin n) (x : Position n) (p q d : ℕ) : Prop :=
  q*numerator (firstArrival n K) (fallbackNat K i j) d x <
    q*numerator (firstArrival n K) (fun _ => 0) d x + p*2^d

instance {n : ℕ} (K : ℕ) (i j : Fin n) (x : Position n) (p q d : ℕ) :
    Decidable (gapLt K i j x p q d) := inferInstanceAs (Decidable (_ < (_:ℕ)))

theorem gap_iff {d lo hi p q : ℕ} (hq : 0<q) :
    decode d hi - decode d lo < (p:ℝ)/q ↔ q*hi < q*lo+p*2^d := by
  unfold decode
  rw [← sub_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h : ((q:ℝ)*hi < (q:ℝ)*lo+(p:ℝ)*2^d) ↔ q*hi < q*lo+p*2^d := by
    exact_mod_cast Iff.rfl
  rw [←h]
  constructor <;> intro hh <;> nlinarith only [hh]

theorem depth_exists {n : ℕ} (K : ℕ) (hn : 2≤n) (i j : Fin n) (hij : i≠j)
    (x : Position n) (p q : ℕ) (hp : 0<p) (hq : 0<q) : ∃ d, gapLt K i j x p q d := by
  obtain ⟨d,_,_,h⟩ := certified_dyadics K hn i j hij x ((p:ℝ)/q) (by positivity)
  exact ⟨d,(gap_iff hq).mp h⟩

/-- Search for the first depth meeting the integer stopping test for error p/q. -/
def adaptiveDepth {n : ℕ} (K : ℕ) (hn : 2≤n) (i j : Fin n) (hij : i≠j)
    (x : Position n) (p q : ℕ) (hp : 0<p) (hq : 0<q) : ℕ :=
  Nat.find (depth_exists K hn i j hij x p q hp hq)

/-- The total search returns certified lower and upper dyadics enclosing the expectation. -/
theorem adaptive_correct {n : ℕ} (K : ℕ) (hn : 2≤n) (i j : Fin n) (hij : i≠j)
    (x : Position n) (p q : ℕ) (hp : 0<p) (hq : 0<q) :
    let d := adaptiveDepth K hn i j hij x p q hp hq
    let g := firstArrival n K
    let lo := decode d (numerator g (fun _ => 0) d x)
    let hi := decode d (numerator g (fallbackNat K i j) d x)
    lo ≤ (value g x).toReal ∧ (value g x).toReal ≤ hi ∧ hi-lo < (p:ℝ)/q := by
  let d := adaptiveDepth K hn i j hij x p q hp hq
  let g := firstArrival n K
  have hlo : ENNReal.ofReal (decode d (numerator g (fun _ => 0) d x)) = envelope g d x := by
    simpa only [Nat.cast_zero,ENNReal.ofReal_zero,lower_zero] using
      numerator_correct g (fun _ => 0) d x
  have hhi := numerator_correct g (fallbackNat K i j) d x
  refine ⟨?_,?_,(gap_iff hq).mpr (Nat.find_spec (depth_exists K hn i j hij x p q hp hq))⟩
  · apply (ENNReal.ofReal_le_iff_le_toReal (value_finite K hn x)).mp
    rw [hlo]
    exact le_iSup (fun t : ℕ => envelope g t x) d
  · have H := ENNReal.toReal_mono (by rw [←hhi]; exact ENNReal.ofReal_ne_top)
      (bracket_above K i j hij d x)
    rw [←hhi,ENNReal.toReal_ofReal (decode_ge_zero _ _)] at H
    exact H

end MO475923Brackets

namespace MO475923Verification
open MO475923Bellman
open scoped ENNReal

/-- An action rule attaining the candidate's one-step equation also attains its
verified optimal expected hitting time. -/
theorem controller_on {S A : Type*} [Fintype A] [Nonempty A] (g : Model S A)
    (f : S → A) (good : S → Prop) (F : S → ℝ)
    (hpositive : ∀ x, good x → 0 ≤ F x)
    (hstable : ∀ x, good x → g.terminal x=false → ∀ b, good (g.move x (f x) b))
    (hstep : ∀ x, good x → g.terminal x=false →
      F x = 1 + (F (g.move x (f x) true) + F (g.move x (f x) false))/2)
    (s : S) (hs : good s) (hv : value g s = ENNReal.ofReal (F s)) :
    expected g (stationary f) s = value g s := by
  classical
  have H (d : ℕ) : ∀ h x, good x → truncated g (stationary f) d h x ≤ ENNReal.ofReal (F x) := by
    induction d with
    | zero => intro h x _; exact bot_le
    | succ d ih =>
      intro h x hx
      by_cases ht : g.terminal x = false
      · simp only [truncated, ht, Bool.false_eq_true, if_false, stationary, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have ht' := hstable x hx ht true
        have hf' := hstable x hx ht false
        refine (fair_mono (ih _ _ ht') (ih _ _ hf')).trans ?_
        rw [fair_cast _ _ (hpositive _ ht') (hpositive _ hf'), ← hstep x hx ht]
      · have ht' : g.terminal x=true := by simpa using ht
        simp [truncated,ht']
  exact le_antisymm (hv ▸ iSup_le (fun d => H d [] s hs)) (value_lower g _ s)

end MO475923Verification

namespace MO475923Bellman
open scoped ENNReal

theorem optimum_eq_value {n : ℕ} (K : ℕ) (x : Position n) :
    optimum K x = value (firstArrival n K) x := by
  apply le_antisymm
  · exact (iInf_le _ (stationary (selector (firstArrival n K)))).trans_eq
      (exact_optimal (firstArrival n K) x).1
  · exact le_iInf fun p => value_lower (firstArrival n K) p x

end MO475923Bellman

namespace MO475923Two
open MO475923Bellman
open scoped ENNReal

def good (K : ℕ) (x : Position 2) : Prop := ∀ i, x i ≤ (K:ℤ)
noncomputable def candidate (K : ℕ) (x : Position 2) : ℝ :=
  ((K:ℝ)-x 0) * ((K:ℝ)-x 1)

def opposite (_ : Position 2) (i : Fin 2) : Bool := decide (i=0)

theorem no_terminal {K : ℕ} {x : Position 2} (h : (firstArrival 2 K).terminal x=false) :
    ∀ i, x i < (K:ℤ) := by simpa [firstArrival] using h

theorem candidate_terminal {K : ℕ} {x : Position 2} (hx : good K x)
    (h : (firstArrival 2 K).terminal x=true) : candidate K x=0 := by
  obtain ⟨i,hi⟩ : ∃ i, (K:ℤ)≤x i := by simpa [firstArrival] using h
  have H : (x i:ℝ)=(K:ℝ) := by exact_mod_cast (hx i).antisymm hi
  fin_cases i <;> dsimp at H <;> simp [candidate,H]

theorem candidate_bound (K : ℕ) (x : Position 2) (hx : good K x) :
    0≤candidate K x ∧ candidate K x≤((x 0:ℝ)-K)^2+((x 1:ℝ)-K)^2 := by
  have h0 : (x 0:ℝ) ≤ K := by exact_mod_cast hx 0
  have h1 : (x 1:ℝ) ≤ K := by exact_mod_cast hx 1
  exact ⟨mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1),by
    unfold candidate
    nlinarith [sq_nonneg ((K:ℝ)-x 0),sq_nonneg ((K:ℝ)-x 1),sq_nonneg ((x 0:ℝ)-x 1)]⟩

theorem good_stable {K : ℕ} {x : Position 2} (ht : (firstArrival 2 K).terminal x=false)
    (u : Answers 2) (b : Bool) : good K ((firstArrival 2 K).move x u b) := by
  intro i
  have H := no_terminal ht i
  simp only [firstArrival]
  split <;> omega

theorem candidate_step (K : ℕ) (x : Position 2) :
    (∀ u, candidate K x ≤ 1+(candidate K ((firstArrival 2 K).move x u true)+
       candidate K ((firstArrival 2 K).move x u false))/2) ∧
    candidate K x = 1+(candidate K ((firstArrival 2 K).move x (opposite x) true)+
       candidate K ((firstArrival 2 K).move x (opposite x) false))/2 := by
  constructor
  · intro u
    cases h0 : u 0 <;> cases h1 : u 1 <;>
      simp [candidate,firstArrival,h0,h1] <;> ring_nf <;> norm_num
  · norm_num [candidate,firstArrival,opposite]
    <;> ring

theorem two_players (K : ℕ) :
    expected (firstArrival 2 K) (stationary opposite) (fun _ => 0) = optimum K (fun _ : Fin 2 => 0) ∧
    optimum K (fun _ : Fin 2 => 0) = (K:ℝ≥0∞)^2 := by
  let g := firstArrival 2 K
  let x0 : Position 2 := fun _ => 0
  have hx : good K x0 := fun i => by simp [x0]
  have hv := MO475923Verification.verify_on (n:=2) (K:=K) (by decide) 0 1 (good K) (candidate K)
    (fun _ => candidate_terminal) (candidate_bound K) (fun _ _ => good_stable)
    (fun x _ _ => ⟨(candidate_step K x).1,opposite x,(candidate_step K x).2⟩) x0 hx
  rw [optimum_eq_value]
  constructor
  · exact MO475923Verification.controller_on g opposite (good K) (candidate K)
      (fun x hx => (candidate_bound K x hx).1) (fun x _ ht => good_stable ht (opposite x))
      (fun x _ _ => (candidate_step K x).2) x0 hx hv
  · convert hv using 1
    simp [candidate,x0,pow_two,ENNReal.ofReal_mul (by positivity : (0:ℝ)≤K)]

end MO475923Two

namespace MO475923Bellman
open scoped ENNReal

/-- Before any coordinate can have reached K the game always costs one turn. -/
theorem envelope_reach {n : ℕ} (K d : ℕ) (x : Position n)
    (h : ∀ i, x i + (d : ℤ) ≤ K) :
    (d : ℝ≥0∞) ≤ envelope (firstArrival n K) d x := by
  induction d generalizing x with
  | zero => simp [envelope]
  | succ d ih =>
    have hdist (i : Fin n) := h i
    have ht : (firstArrival n K).terminal x = false := by
      simp [firstArrival]
      intro i
      have hd := hdist i
      omega
    rw [envelope, if_neg (by simpa using ht)]
    apply le_iInf
    intro u
    have child (b : Bool) : ∀ i, ((firstArrival n K).move x u b) i + (d:ℤ) ≤ K := by
      intro i
      have hd := hdist i
      simp only [firstArrival]
      split <;> omega
    refine le_trans ?_ (fair_mono (ih _ (child true)) (ih _ (child false)))
    have eqreal : (1+(d+d:ℝ)/2)=(d+1:ℝ) := by ring
    have hh := MO475923Verification.fair_cast (d:ℝ) d (by positivity) (by positivity)
    simp only [ENNReal.ofReal_natCast,eqreal] at hh
    rw [hh,ENNReal.ofReal_add (by positivity) (by norm_num),ENNReal.ofReal_natCast,ENNReal.ofReal_one]
    simp

theorem first_arrival_lower (n K : ℕ) :
    (K:ℝ≥0∞) ≤ value (firstArrival n K) (fun _ => 0) :=
  (envelope_reach K K _ (fun _ => by simp)).trans (le_iSup_of_le K le_rfl)

end MO475923Bellman

namespace MO475923Bellman
open MO475923Brackets
open scoped ENNReal

theorem all_players (n K : ℕ) (hn : 2 ≤ n) :
    ∃ f : Position n → Answers n,
        (∀ x, expected (firstArrival n K) (stationary f) x = optimum K x) ∧
        (∀ x u, predictionCost K x (f x) ≤ predictionCost K x u) ∧
        (K:ℝ≥0∞) ≤ optimum K (fun _ : Fin n => 0) ∧
        optimum K (fun _ : Fin n => 0) ≤ (K : ℝ≥0∞)^2 ∧
        ∀ (i j : Fin n), i ≠ j → ∀ (x : Position n) (ε : ℝ), 0 < ε → ∃ d : ℕ,
          let g := firstArrival n K
          let lo := decode d (numerator g (fun _ => 0) d x)
          let hi := decode d (numerator g (fallbackNat K i j) d x)
          lo ≤ (optimum K x).toReal ∧ (optimum K x).toReal ≤ hi ∧ hi-lo < ε := by
  simp only [predictionCost, optimum_eq_value]
  let g := firstArrival n K
  refine ⟨selector g, fun x => (exact_optimal g x).1, ?_, first_arrival_lower n K, first_arrival_finite n K hn, ?_⟩
  · intro x u
    exact (selector_min g x).le.trans (iInf_le _ u)
  · intro i j hij x ε hε
    exact certified_dyadics K hn i j hij x ε hε

end MO475923Bellman

/-! Scalar Bellman inequalities for three coordinated prediction players.
Distances a ≤ b ≤ c have the same parity, m=(a+b)/2 and d=(c-b)/2.
The all-same and farthest-isolated actions correspond to h=0 and h=1
respectively. The farthest-isolated derivation here assumes d≥1. -/
namespace N3BellmanAlgebra

/-- A weighted exponential sequence remains above the middle exponential
when the mass and first central moment have the required signs. -/
theorem weighted_power (A B C l r u : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hru : r ≤ u) (hmass : B ≤ A+C)
    (hsl : A*(r-l) ≤ C*(u-r)) (k : ℕ) :
    B*r^k ≤ A*l^k+C*u^k := by
  induction k with
  | zero => simpa using hmass
  | succ k ih =>
    have hstep := mul_le_mul hsl (pow_le_pow_left₀ hl (hlr.trans hru) k)
      (pow_nonneg hl k) (mul_nonneg hC (sub_nonneg.mpr hru))
    have hbase := mul_le_mul_of_nonneg_right ih (hl.trans hlr)
    simp only [pow_succ]
    nlinarith only [hstep, hbase]

noncomputable def coef (m : ℝ) : ℝ := 2*(3*m^2-2)/(15*m)
noncomputable def rho (m : ℝ) : ℝ := (m-1)/(m+1)

noncomputable def left (m a : ℝ) (h : ℕ) :=
  (a-1)*coef (m-1)*(rho (m-1))^(2*h)
noncomputable def right (m a : ℝ) := (a+1)*coef (m+1)
noncomputable def mid (m a : ℝ) (h : ℕ) := 2*a*coef m*(rho m)^h

noncomputable def massSlack (m a : ℝ) (h : ℕ) :=
  left m a h*(1-rho (m-1))+right m a*(1-rho (m+1))-mid m a h*(1-rho m)
noncomputable def momentSlack (m a : ℝ) (h : ℕ) :=
  left m a h*(1-rho (m-1))*(rho (m-1)-rho m)+
  right m a*(1-rho (m+1))*(rho (m+1)-rho m)
noncomputable def boundSlack (m a : ℝ) (h : ℕ) := 4-(left m a h+right m a-mid m a h)

theorem massSlack_0_one (z : ℝ) (hz : 0 ≤ z) : 0 ≤ massSlack (z+3) 1 0 := by
  have he : massSlack (z+3) 1 0 = (24*z + 104) / (15*z^3 + 180*z^2 + 705*z + 900) := by
    simp only [massSlack, left, mid, right, coef, rho]
    field_simp (disch := first | positivity | linarith | norm_num) <;> ring_nf <;>
      field_simp (disch := first | positivity | linarith | norm_num) <;> ring
  rw [he]
  positivity

theorem massSlack_0_full (z : ℝ) (hz : 0 ≤ z) : 0 ≤ massSlack (z+3) (z+3) 0 := by
  have he : massSlack (z+3) (z+3) 0 = (8) / (15*z^3 + 180*z^2 + 705*z + 900) := by
    simp only [massSlack, left, mid, right, coef, rho]
    field_simp (disch := first | positivity | linarith | norm_num) <;> ring_nf <;>
      field_simp (disch := first | positivity | linarith | norm_num) <;> ring
  rw [he]
  positivity

theorem momentSlack_0_one (z : ℝ) (hz : 0 ≤ z) : 0 ≤ momentSlack (z+3) 1 0 := by
  have he : momentSlack (z+3) 1 0 = (48*z^2 + 384*z + 736) / (15*z^4 + 270*z^3 + 1815*z^2 + 5400*z + 6000) := by
    simp only [momentSlack, left, mid, right, coef, rho]
    field_simp (disch := first | positivity | linarith | norm_num) <;> ring_nf <;>
      field_simp (disch := first | positivity | linarith | norm_num) <;> ring
  rw [he]
  positivity

theorem momentSlack_0_full (z : ℝ) (hz : 0 ≤ z) : 0 ≤ momentSlack (z+3) (z+3) 0 := by
  have he : momentSlack (z+3) (z+3) 0 = (96*z^2 + 736*z + 1312) / (15*z^5 + 300*z^4 + 2370*z^3 + 9240*z^2 + 17775*z + 13500) := by
    simp only [momentSlack, left, mid, right, coef, rho]
    field_simp (disch := first | positivity | linarith | norm_num) <;> ring_nf <;>
      field_simp (disch := first | positivity | linarith | norm_num) <;> ring
  rw [he]
  positivity

theorem boundSlack_0_one (z : ℝ) (hz : 0 ≤ z) : 0 ≤ boundSlack (z+3) 1 0 := by
  have he : boundSlack (z+3) 1 0 = (48*z^2 + 336*z + 568) / (15*z^2 + 105*z + 180) := by
    simp only [boundSlack, left, mid, right, coef, rho]
    field_simp (disch := first | positivity | linarith | norm_num) <;> ring_nf <;>
      field_simp (disch := first | positivity | linarith | norm_num) <;> ring
  rw [he]
  positivity

theorem boundSlack_0_full (z : ℝ) (hz : 0 ≤ z) : 0 ≤ boundSlack (z+3) (z+3) 0 := by
  have he : boundSlack (z+3) (z+3) 0 = (16) / (5) := by
    simp only [boundSlack, left, mid, right, coef, rho]
    field_simp (disch := first | positivity | linarith | norm_num) <;> ring_nf <;>
      field_simp (disch := first | positivity | linarith | norm_num) <;> ring
  rw [he]
  positivity

theorem massSlack_1_one (z : ℝ) (hz : 0 ≤ z) : 0 ≤ massSlack (z+3) 1 1 := by
  have he : massSlack (z+3) 1 1 = (48*z^3 + 552*z^2 + 2040*z + 2416) / (15*z^4 + 240*z^3 + 1425*z^2 + 3720*z + 3600) := by
    simp only [massSlack, left, mid, right, coef, rho]
    field_simp (disch := first | positivity | linarith | norm_num) <;> ring_nf <;>
      field_simp (disch := first | positivity | linarith | norm_num) <;> ring
  rw [he]
  positivity

theorem massSlack_1_full (z : ℝ) (hz : 0 ≤ z) : 0 ≤ massSlack (z+3) (z+3) 1 := by
  have he : massSlack (z+3) (z+3) 1 = (48*z^5 + 912*z^4 + 6760*z^3 + 24352*z^2 + 42504*z + 28688) / (15*z^6 + 330*z^5 + 3000*z^4 + 14430*z^3 + 38745*z^2 + 55080*z + 32400) := by
    simp only [massSlack, left, mid, right, coef, rho]
    field_simp (disch := first | positivity | linarith | norm_num) <;> ring_nf <;>
      field_simp (disch := first | positivity | linarith | norm_num) <;> ring
  rw [he]
  positivity

theorem momentSlack_1_one (z : ℝ) (hz : 0 ≤ z) : 0 ≤ momentSlack (z+3) 1 1 := by
  have he : momentSlack (z+3) 1 1 = (48*z^2 + 384*z + 736) / (15*z^4 + 270*z^3 + 1815*z^2 + 5400*z + 6000) := by
    simp only [momentSlack, left, mid, right, coef, rho]
    field_simp (disch := first | positivity | linarith | norm_num) <;> ring_nf <;>
      field_simp (disch := first | positivity | linarith | norm_num) <;> ring
  rw [he]
  positivity

theorem momentSlack_1_full (z : ℝ) (hz : 0 ≤ z) : 0 ≤ momentSlack (z+3) (z+3) 1 := by
  have he : momentSlack (z+3) (z+3) 1 = (96*z^5 + 1632*z^4 + 10560*z^3 + 32512*z^2 + 48096*z + 27808) / (15*z^7 + 390*z^6 + 4305*z^5 + 26160*z^4 + 94545*z^3 + 203310*z^2 + 240975*z + 121500) := by
    simp only [momentSlack, left, mid, right, coef, rho]
    field_simp (disch := first | positivity | linarith | norm_num) <;> ring_nf <;>
      field_simp (disch := first | positivity | linarith | norm_num) <;> ring
  rw [he]
  positivity

theorem boundSlack_1_one (z : ℝ) (hz : 0 ≤ z) : 0 ≤ boundSlack (z+3) 1 1 := by
  have he : boundSlack (z+3) 1 1 = (24*z^2 + 192*z + 368) / (15*z^2 + 105*z + 180) := by
    simp only [boundSlack, left, mid, right, coef, rho]
    field_simp (disch := first | positivity | linarith | norm_num) <;> ring_nf <;>
      field_simp (disch := first | positivity | linarith | norm_num) <;> ring
  rw [he]
  positivity

theorem boundSlack_1_full (z : ℝ) (hz : 0 ≤ z) : 0 ≤ boundSlack (z+3) (z+3) 1 := by
  have he : boundSlack (z+3) (z+3) 1 = (48*z^2 + 336*z + 568) / (15*z^3 + 150*z^2 + 495*z + 540) := by
    simp only [boundSlack, left, mid, right, coef, rho]
    field_simp (disch := first | positivity | linarith | norm_num) <;> ring_nf <;>
      field_simp (disch := first | positivity | linarith | norm_num) <;> ring
  rw [he]
  positivity

theorem massSlack_nonneg (m a : ℝ) (h : ℕ) (hm : 3 ≤ m)
    (ha : 1 ≤ a) (ham : a ≤ m) (hh : h = 0 ∨ h = 1) : 0 ≤ massSlack m a h := by
  obtain ⟨z, hz, rfl⟩ : ∃ z : ℝ, 0 ≤ z ∧ m = z+3 := ⟨m-3, by linarith, by ring⟩
  have hend : 0 ≤ massSlack (z+3) 1 h ∧ 0 ≤ massSlack (z+3) (z+3) h := by
    rcases hh with rfl | rfl
    · exact ⟨massSlack_0_one z hz, massSlack_0_full z hz⟩
    · exact ⟨massSlack_1_one z hz, massSlack_1_full z hz⟩
  have hmix : (z+3-1)*massSlack (z+3) a h =
      (z+3-a)*massSlack (z+3) 1 h+(a-1)*massSlack (z+3) (z+3) h := by
    simp only [massSlack, left, mid, right] <;> ring
  have hpos : 0 ≤ (z+3-1)*massSlack (z+3) a h := hmix.symm ▸
    add_nonneg (mul_nonneg (by linarith) hend.1) (mul_nonneg (by linarith) hend.2)
  exact nonneg_of_mul_nonneg_right hpos (by linarith)

theorem momentSlack_nonneg (m a : ℝ) (h : ℕ) (hm : 3 ≤ m)
    (ha : 1 ≤ a) (ham : a ≤ m) (hh : h = 0 ∨ h = 1) : 0 ≤ momentSlack m a h := by
  obtain ⟨z, hz, rfl⟩ : ∃ z : ℝ, 0 ≤ z ∧ m = z+3 := ⟨m-3, by linarith, by ring⟩
  have hend : 0 ≤ momentSlack (z+3) 1 h ∧ 0 ≤ momentSlack (z+3) (z+3) h := by
    rcases hh with rfl | rfl
    · exact ⟨momentSlack_0_one z hz, momentSlack_0_full z hz⟩
    · exact ⟨momentSlack_1_one z hz, momentSlack_1_full z hz⟩
  have hmix : (z+3-1)*momentSlack (z+3) a h =
      (z+3-a)*momentSlack (z+3) 1 h+(a-1)*momentSlack (z+3) (z+3) h := by
    simp only [momentSlack, left, mid, right] <;> ring
  have hpos : 0 ≤ (z+3-1)*momentSlack (z+3) a h := hmix.symm ▸
    add_nonneg (mul_nonneg (by linarith) hend.1) (mul_nonneg (by linarith) hend.2)
  exact nonneg_of_mul_nonneg_right hpos (by linarith)

theorem boundSlack_nonneg (m a : ℝ) (h : ℕ) (hm : 3 ≤ m)
    (ha : 1 ≤ a) (ham : a ≤ m) (hh : h = 0 ∨ h = 1) : 0 ≤ boundSlack m a h := by
  obtain ⟨z, hz, rfl⟩ : ∃ z : ℝ, 0 ≤ z ∧ m = z+3 := ⟨m-3, by linarith, by ring⟩
  have hend : 0 ≤ boundSlack (z+3) 1 h ∧ 0 ≤ boundSlack (z+3) (z+3) h := by
    rcases hh with rfl | rfl
    · exact ⟨boundSlack_0_one z hz, boundSlack_0_full z hz⟩
    · exact ⟨boundSlack_1_one z hz, boundSlack_1_full z hz⟩
  have hmix : (z+3-1)*boundSlack (z+3) a h =
      (z+3-a)*boundSlack (z+3) 1 h+(a-1)*boundSlack (z+3) (z+3) h := by
    simp only [boundSlack, left, mid, right] <;> ring
  have hpos : 0 ≤ (z+3-1)*boundSlack (z+3) a h := hmix.symm ▸
    add_nonneg (mul_nonneg (by linarith) hend.1) (mul_nonneg (by linarith) hend.2)
  exact nonneg_of_mul_nonneg_right hpos (by linarith)

theorem rho_range (x : ℝ) (hx : 1 ≤ x) : 0 ≤ rho x ∧ rho x ≤ 1 := by
  unfold rho
  constructor
  · exact div_nonneg (by linarith) (by linarith)
  · apply (div_le_iff₀ (by linarith : 0 < x+1)).mpr
    linarith

theorem rho_mono (x y : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) : rho x ≤ rho y := by
  unfold rho
  apply (div_le_div_iff₀ (by linarith : 0 < x+1) (by linarith : 0 < y+1)).mpr
  nlinarith only [hxy]

theorem coef_nonneg (x : ℝ) (hx : 1 ≤ x) : 0 ≤ coef x := by
  unfold coef
  apply div_nonneg _ (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0 ≤ x+1)]

noncomputable def curvature (m a : ℝ) (h k : ℕ) : ℝ :=
  left m a h*(rho (m-1))^k+right m a*(rho (m+1))^k-mid m a h*(rho m)^k

/-- The second difference of the candidate correction cannot exceed four.
This proves both non-boundary competing-action Bellman inequalities. -/
theorem curvature_le_four (m a : ℝ) (h k : ℕ) (hm : 3 ≤ m)
    (ha : 1 ≤ a) (ham : a ≤ m) (hh : h=0 ∨ h=1) : curvature m a h k ≤ 4 := by
  have ⟨hl0,hl1⟩ := rho_range (m-1) (by linarith)
  have ⟨hu0,hu1⟩ := rho_range (m+1) (by linarith)
  have hl : 0 ≤ left m a h := by
    unfold left
    exact mul_nonneg (mul_nonneg (by linarith) (coef_nonneg _ (by linarith)))
      (pow_nonneg hl0 _)
  have hu : 0 ≤ right m a := by
    unfold right
    exact mul_nonneg (by linarith) (coef_nonneg _ (by linarith))
  have hmass := massSlack_nonneg m a h hm ha ham hh
  have hmom := momentSlack_nonneg m a h hm ha ham hh
  unfold massSlack at hmass
  unfold momentSlack at hmom
  have hdec (j : ℕ) : curvature m a h (j+1) ≤ curvature m a h j := by
    have h := weighted_power
      (left m a h*(1-rho (m-1))) (mid m a h*(1-rho m)) (right m a*(1-rho (m+1)))
      (rho (m-1)) (rho m) (rho (m+1))
      (mul_nonneg hl (by linarith)) (mul_nonneg hu (by linarith)) hl0
      (rho_mono _ _ (by linarith) (by linarith)) (rho_mono _ _ (by linarith) (by linarith))
      (by linarith only [hmass]) (by nlinarith only [hmom]) j
    unfold curvature
    simp only [pow_succ]
    nlinarith only [h]
  induction k with
  | zero =>
    have h := boundSlack_nonneg m a h hm ha ham hh
    unfold boundSlack at h
    simpa [curvature] using (show left m a _+right m a-mid m a _ ≤ 4 by linarith only [h])
  | succ k ih => exact (hdec k).trans ih

end N3BellmanAlgebra

/-! Coordinate model for full-feedback three-player predictions on a fair shared bit.
For a sorted vector of positive distances a ≤ b ≤ c of common parity, use
m=(a+b)/2, d=(c-b)/2. Then b=2m−a and c=2m−a+2d. -/
namespace ThreePlayerSorted

structure State where
  a : ℕ
  m : ℕ
  d : ℕ
  deriving DecidableEq

inductive Action | lowest | middle | highest | same
  deriving DecidableEq

def Valid (s : State) : Prop := s.a ≤ s.m

noncomputable def g (m : ℕ) : ℝ :=
  if m ≤ 1 then 0 else 2*(3*(m:ℝ)^2-2)/(15*(m:ℝ))
noncomputable def r (m : ℕ) : ℝ := ((m:ℝ)-1)/((m:ℝ)+1)

noncomputable def value (s : State) : ℝ :=
  (s.a:ℝ)*(2*(s.m:ℝ)-(s.a:ℝ))-(s.a:ℝ)*g s.m*(r s.m)^s.d

def lowest (s : State) : State × State :=
  if s.a < s.m then (⟨s.a-1,s.m,s.d⟩,⟨s.a+1,s.m,s.d⟩)
  else if 0 < s.d then (⟨s.a-1,s.m,s.d⟩,⟨s.a-1,s.m,s.d-1⟩)
  else (⟨s.a-1,s.m,0⟩,⟨s.a-1,s.m-1,1⟩)

def middle (s : State) : State × State :=
  if s.a = s.m then lowest s
  else if 0 < s.d then (⟨s.a-1,s.m,s.d-1⟩,⟨s.a+1,s.m,s.d+1⟩)
  else (⟨s.a-1,s.m-1,1⟩,⟨s.a+1,s.m,1⟩)

def highest (s : State) : State × State :=
  if s.d = 0 then middle s
  else (⟨s.a-1,s.m-1,s.d+1⟩,⟨s.a+1,s.m+1,s.d-1⟩)

def same (s : State) : State × State :=
  (⟨s.a-1,s.m-1,s.d⟩,⟨s.a+1,s.m+1,s.d⟩)

def children (s : State) (u : Action) : State × State :=
  if s.a = 0 then (s,s) else match u with
  | .lowest => lowest s
  | .middle => middle s
  | .highest => highest s
  | .same => same s

noncomputable def cost (s : State) (u : Action) : ℝ :=
  if s.a = 0 then 0 else 1+(value (children s u).1 + value (children s u).2)/2

end ThreePlayerSorted

namespace ThreePlayerSorted
open N3BellmanAlgebra

theorem g_eq (m : ℕ) (hm : 2 ≤ m) : g m = coef (m:ℝ) := by
  simp [g,coef,show ¬(m ≤ 1) by omega]

theorem r_eq (m : ℕ) : r m = rho (m:ℝ) := rfl

theorem r_bounds (m : ℕ) (hm : 1 ≤ m) : 0 ≤ r m ∧ r m ≤ 1 :=
  rho_range _ (by exact_mod_cast hm)

theorem g_bounds (m : ℕ) : 0 ≤ g m ∧ g m ≤ (m:ℝ) := by
  by_cases hm : m ≤ 1
  · simp [g,hm]
  rw [g_eq m (by omega)]
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  refine ⟨coef_nonneg _ hm', ?_⟩
  unfold coef
  apply (div_le_iff₀ (by positivity : 0 < 15*(m:ℝ))).mpr
  nlinarith [sq_nonneg (m:ℝ)]

theorem zero_value (m d : ℕ) : value ⟨0,m,d⟩=0 := by simp [value]

theorem value_bounds (s : State) (hs : Valid s) :
    0 ≤ value s ∧ value s ≤ (s.a:ℝ)*(2*(s.m:ℝ)-(s.a:ℝ)) := by
  obtain ⟨a,m,d⟩ := s
  change a ≤ m at hs
  by_cases ha : a=0
  · simp [ha,value]
  have hma : (a:ℝ) ≤ m := by exact_mod_cast hs
  have hm : 1≤m := by omega
  obtain ⟨hr0,hr1⟩ := r_bounds m hm
  obtain ⟨hg0,hg1⟩ := g_bounds m
  have hp := pow_nonneg hr0 d
  have hp' : (r m)^d ≤ 1 := pow_le_one₀ hr0 hr1
  have hc : g m*(r m)^d ≤ m := by
    calc
      _ ≤ g m*1 := mul_le_mul_of_nonneg_left hp' hg0
      _ ≤ _ := by simpa using hg1
  simp only [value]
  constructor
  · nlinarith only [mul_nonneg (show 0 ≤ (a:ℝ) by positivity)
      (show 0 ≤ 2*(m:ℝ)-a-g m*(r m)^d by linarith)]
  · nlinarith only [mul_nonneg (show 0 ≤ (a:ℝ)*g m by positivity) hp]

theorem r_balance (m : ℕ) : ((m:ℝ)+1)*r m = (m:ℝ)-1 := by
  unfold r
  field_simp

theorem g_recurrence (m : ℕ) (hm : 1 ≤ m) :
    ((m:ℝ)+1)*g m =
    2*((m:ℝ)-1)+((m:ℝ)-1)*g (m-1)*r (m-1) := by
  by_cases hsmall : m ≤ 2
  · interval_cases m <;> norm_num [g,r]
  have hcast : ((m-1:ℕ):ℝ) = (m:ℝ)-1 := by exact_mod_cast Nat.cast_sub hm (R:=ℝ)
  rw [g_eq m (by omega),g_eq (m-1) (by omega),r_eq,hcast]
  unfold coef rho
  have hlarge : 3 ≤ (m:ℝ) := by exact_mod_cast (show 3 ≤ m by omega)
  field_simp (disch := first | positivity | linarith) <;> ring

theorem lowest_interior (a m d : ℕ) (ha : 1 ≤ a) :
    value ⟨a,m,d⟩ = 1+(value ⟨a-1,m,d⟩+value ⟨a+1,m,d⟩)/2 := by
  simp only [value, Nat.cast_sub ha, Nat.cast_add, Nat.cast_one]
  ring

theorem lowest_tied (m k : ℕ) (hm : 1 ≤ m) :
    value ⟨m,m,k+1⟩ = 1+(value ⟨m-1,m,k+1⟩+value ⟨m-1,m,k⟩)/2 := by
  have h := congrArg (fun t : ℝ => g m*(r m)^k*t) (r_balance m)
  simp only [value,Nat.cast_sub hm,Nat.cast_one,pow_succ]
  nlinarith only [h]

theorem lowest_all_tied (m : ℕ) (hm : 1 ≤ m) :
    value ⟨m,m,0⟩ = 1+(value ⟨m-1,m,0⟩+value ⟨m-1,m-1,1⟩)/2 := by
  simp only [value,Nat.cast_sub hm,Nat.cast_one,pow_zero,pow_one,mul_one]
  nlinarith only [g_recurrence m hm]

theorem lowest_optimal_equation (s : State) (hs : Valid s) : value s = cost s .lowest := by
  obtain ⟨a,m,d⟩ := s
  change a ≤ m at hs
  by_cases hz : a=0
  · simp [hz,cost,value]
  by_cases ha : a<m
  · simpa [cost,children,lowest,hz,ha] using lowest_interior a m d (by omega)
  have he : a=m := by omega
  subst a
  cases d with
  | zero =>
    simpa [cost,children,lowest,hz] using lowest_all_tied m (by omega)
  | succ k =>
    simpa [cost,children,lowest,hz] using lowest_tied m k (by omega)

theorem middle_interior (a m k : ℕ) (ha : 1 ≤ a) (ham : a ≤ m) :
    value ⟨a,m,k+1⟩ ≤ 1+(value ⟨a-1,m,k⟩+value ⟨a+1,m,k+2⟩)/2 := by
  have hma : (a:ℝ) ≤ m := by exact_mod_cast ham
  have hratio : (a:ℝ)-1-((a:ℝ)+1)*r m ≤ 0 := by
    unfold r
    have hr : 0 < (m:ℝ)+1 := by positivity
    have hscale : ((a:ℝ)-1)*((m:ℝ)+1) ≤ ((a:ℝ)+1)*((m:ℝ)-1) := by
      nlinarith only [hma]
    have hscaled := (le_div_iff₀ hr).mpr hscale
    rw [mul_div_assoc] at hscaled
    linarith
  obtain ⟨hr0,hr1⟩ := r_bounds m (by omega)
  have H := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (g_bounds m).1 (pow_nonneg hr0 k)) (sub_nonneg.mpr hr1)) hratio
  simp only [value,Nat.cast_sub ha,Nat.cast_add,Nat.cast_one,pow_succ]
  nlinarith only [H]

/-- When the two most distant players are tied, isolating either gives the same sorted states. -/
theorem middle_far_tie (a m : ℕ) (ha : 1 ≤ a) (ham : a < m) :
    value ⟨a,m,0⟩ ≤ 1+(value ⟨a-1,m-1,1⟩+value ⟨a+1,m,1⟩)/2 := by
  have hm : 2 ≤ m := by omega
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have ha' : (a:ℝ) ≤ m := by exact_mod_cast ham.le
  have hcast : ((m-1:ℕ):ℝ)=(m:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
  have hprod : g (m-1)*r (m-1) =
      (((m:ℝ)+1)*g m-2*((m:ℝ)-1))/((m:ℝ)-1) := by
    apply (eq_div_iff (by linarith : (m:ℝ)-1≠0)).mpr
    nlinarith only [g_recurrence m (by omega)]
  have hlo : 0 ≤ 2*((m:ℝ)-a)*g m/(((m:ℝ)-1)*((m:ℝ)+1)) := by
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ha')) (g_bounds m).1)
      (mul_nonneg (by linarith) (by linarith))
  suffices he : (1+(value ⟨a-1,m-1,1⟩+value ⟨a+1,m,1⟩)/2)-value ⟨a,m,0⟩ =
      2*((m:ℝ)-a)*g m/(((m:ℝ)-1)*((m:ℝ)+1)) by linarith
  simp only [value,Nat.cast_sub ha,Nat.cast_add,Nat.cast_one,hcast,pow_zero,pow_one,mul_one]
  rw [mul_assoc ((a:ℝ)-1),hprod]
  unfold r
  field_simp (disch := first | positivity | linarith) <;> ring

theorem middle_inequality (s : State) (hs : Valid s) : value s ≤ cost s .middle := by
  obtain ⟨a,m,d⟩ := s
  change a ≤ m at hs
  by_cases hz : a=0
  · simp [hz,cost,value]
  by_cases he : a=m
  · subst a
    simpa [cost,children,middle,hz] using (lowest_optimal_equation ⟨m,m,d⟩ (le_refl m)).le
  cases d with
  | zero =>
    simpa [cost,children,middle,hz,he] using middle_far_tie a m (by omega) (by omega)
  | succ k =>
    simpa [cost,children,middle,hz,he] using middle_interior a m k (by omega) hs

theorem same_sign_core (a m h k : ℕ) (ha : 1 ≤ a) (ham : a ≤ m) (hh : h=0 ∨ h=1) :
    value ⟨a,m,k+h⟩ ≤ 1+(value ⟨a-1,m-1,k+2*h⟩+value ⟨a+1,m+1,k⟩)/2 := by
  have hm : 1≤m := by omega
  have hcast : ((m-1:ℕ):ℝ)=(m:ℝ)-1 := by rw [Nat.cast_sub hm,Nat.cast_one]
  suffices H :
      ((a:ℝ)-1)*g (m-1)*(r (m-1))^(k+2*h)+
      ((a:ℝ)+1)*g (m+1)*(r (m+1))^k-2*(a:ℝ)*g m*(r m)^(k+h) ≤ 4 by
    simp only [value,Nat.cast_sub ha,Nat.cast_add,Nat.cast_one,hcast]
    nlinarith only [H]
  by_cases hbig : 3≤m
  · have HC := curvature_le_four (m:ℝ) (a:ℝ) h k (by exact_mod_cast hbig)
      (by exact_mod_cast ha) (by exact_mod_cast ham) hh
    simp only [g_eq (m-1) (by omega),g_eq (m+1) (by omega),g_eq m (by omega),
      r_eq,Nat.cast_sub hm,Nat.cast_one,Nat.cast_add,pow_add]
    unfold curvature left mid right at HC
    nlinarith only [HC]
  · have hz : g (m-1) = 0 := by unfold g; rw [if_pos (by omega)]
    have hupper : ((a:ℝ)+1)*g (m+1) ≤ 4 := by
      have hm2 : m ≤ 2 := by omega
      interval_cases m <;> interval_cases a <;> norm_num [g]
    have hcoef : 0 ≤ ((a:ℝ)+1)*g (m+1) := mul_nonneg (by positivity) (g_bounds _).1
    have hpow : (r (m+1))^k ≤ 1 := pow_le_one₀ (r_bounds _ (by omega)).1 (r_bounds _ (by omega)).2
    have hup := mul_le_mul_of_nonneg_left hpow hcoef
    have hmid : 0 ≤ 2*(a:ℝ)*g m*(r m)^(k+h) :=
      mul_nonneg (mul_nonneg (by positivity) (g_bounds _).1) (pow_nonneg (r_bounds m hm).1 _)
    rw [hz]; nlinarith only [hupper,hup,hmid]

theorem same_inequality (s : State) (hs : Valid s) : value s ≤ cost s .same := by
  obtain ⟨a,m,d⟩ := s
  change a ≤ m at hs
  by_cases hz : a=0
  · simp [hz,cost,value]
  simpa [cost,children,same,hz] using same_sign_core a m 0 d (by omega) hs (Or.inl rfl)

theorem highest_inequality (s : State) (hs : Valid s) : value s ≤ cost s .highest := by
  obtain ⟨a,m,d⟩ := s
  change a ≤ m at hs
  by_cases hz : a=0
  · simp [hz,cost,value]
  cases d with
  | zero =>
    simpa [cost,children,highest,hz] using middle_inequality ⟨a,m,0⟩ hs
  | succ k =>
    simpa [cost,children,highest,hz] using same_sign_core a m 1 k (by omega) hs (Or.inr rfl)

theorem bellman (s : State) (hs : Valid s) :
    (∀ u : Action, value s ≤ cost s u) ∧ value s = cost s .lowest := by
  refine ⟨?_, lowest_optimal_equation s hs⟩
  intro u
  cases u with
  | lowest => exact (lowest_optimal_equation s hs).le
  | middle => exact middle_inequality s hs
  | highest => exact highest_inequality s hs
  | same => exact same_inequality s hs

theorem common_start_value (K : ℕ) (hK : 2 ≤ K) :
    value ⟨K,K,0⟩ = (9*(K:ℝ)^2+4)/15 := by
  simp only [value,g_eq K hK,coef,pow_zero,mul_one]
  have hp : 0 < (K:ℝ) := by exact_mod_cast (show 0<K by omega)
  field_simp <;> ring

theorem valid_children (s : State) (hs : Valid s) (u : Action) :
    Valid (children s u).1 ∧ Valid (children s u).2 := by
  obtain ⟨a,m,d⟩ := s
  change a≤m at hs
  cases u <;> simp only [children,lowest,middle,highest,same,Valid] <;>
    split_ifs <;> simp only <;> constructor <;> omega

end ThreePlayerSorted

namespace MO475923Vector
open ThreePlayerSorted

def encode (a b c : ℤ) : State := ⟨a.toNat, ((a+b)/2).toNat, ((c-b)/2).toNat⟩

def fold (a b c : ℤ) : State := encode (min a (min b c))
  (a+b+c - min a (min b c) - max a (max b c)) (max a (max b c))

def step (a : ℤ) (choice outcome : Bool) : ℤ := if choice=outcome then a-1 else a+1

def pair (a b c : ℤ) (x y z : Bool) : State × State :=
  (fold (step a x true) (step b y true) (step c z true),
   fold (step a x false) (step b y false) (step c z false))

def EquivPair (X Y : State × State) : Prop := X=Y ∨ X=(Y.2,Y.1)

theorem EquivPair.flip {P Q : State × State} (h : EquivPair P Q) :
    EquivPair (P.2,P.1) Q := by
  obtain ⟨p₁,p₂⟩ := P
  obtain ⟨q₁,q₂⟩ := Q
  rcases h with h | h
  · right; cases h; rfl
  · left; cases h; rfl

theorem fold_abc (a b c : ℤ) (h₁ : a ≤ b) (h₂ : b ≤ c) :
    fold a b c = encode a b c := by
  have hlo : min b c = b := min_eq_left (by omega)
  have hhi : max b c = c := max_eq_right (by omega)
  have hL : min a b = a := min_eq_left (by omega)
  have hH : max a c = c := max_eq_right (by omega)
  simp only [fold,hlo,hhi,hL,hH,show a+b+c-a-c=b by omega]

theorem fold_acb (a b c : ℤ) (h₁ : a ≤ c) (h₂ : c ≤ b) :
    fold a b c = encode a c b := by
  have hlo : min b c = c := min_eq_right (by omega)
  have hhi : max b c = b := max_eq_left (by omega)
  have hL : min a c = a := min_eq_left (by omega)
  have hH : max a b = b := max_eq_right (by omega)
  simp only [fold,hlo,hhi,hL,hH,show a+b+c-a-b=c by omega]

theorem fold_bac (a b c : ℤ) (h₁ : b ≤ a) (h₂ : a ≤ c) :
    fold a b c = encode b a c := by
  have hlo : min b c = b := min_eq_left (by omega)
  have hhi : max b c = c := max_eq_right (by omega)
  have hL : min a b = b := min_eq_right (by omega)
  have hH : max a c = c := max_eq_right (by omega)
  simp only [fold,hlo,hhi,hL,hH,show a+b+c-b-c=a by omega]

theorem fold_bca (a b c : ℤ) (h₁ : b ≤ c) (h₂ : c ≤ a) :
    fold a b c = encode b c a := by
  have hlo : min b c = b := min_eq_left (by omega)
  have hhi : max b c = c := max_eq_right (by omega)
  have hL : min a b = b := min_eq_right (by omega)
  have hH : max a c = a := max_eq_left (by omega)
  simp only [fold,hlo,hhi,hL,hH,show a+b+c-b-a=c by omega]

theorem fold_cab (a b c : ℤ) (h₁ : c ≤ a) (h₂ : a ≤ b) :
    fold a b c = encode c a b := by
  have hlo : min b c = c := min_eq_right (by omega)
  have hhi : max b c = b := max_eq_left (by omega)
  have hL : min a c = c := min_eq_right (by omega)
  have hH : max a b = b := max_eq_right (by omega)
  simp only [fold,hlo,hhi,hL,hH,show a+b+c-c-b=a by omega]

theorem fold_cba (a b c : ℤ) (h₁ : c ≤ b) (h₂ : b ≤ a) :
    fold a b c = encode c b a := by
  have hlo : min b c = c := min_eq_right (by omega)
  have hhi : max b c = b := max_eq_left (by omega)
  have hL : min a c = c := min_eq_right (by omega)
  have hH : max a b = a := max_eq_left (by omega)
  simp only [fold,hlo,hhi,hL,hH,show a+b+c-c-a=b by omega]

theorem sorted_lowest (a b c : ℤ) (ha : 0<a) (hab : a≤b) (hbc : b≤c)
    (hp : a%2=b%2) (hq : b%2=c%2) :
    EquivPair (pair a b c true false false) (children (encode a b c) .lowest) := by
  have h₀ : a.toNat ≠ 0 := by omega
  by_cases e₁ : a=b <;> by_cases e₂ : b=c
  · left
    change (fold (a-1) (b+1) (c+1),fold (a+1) (b-1) (c-1)) = _
    rw [fold_abc (a-1) (b+1) (c+1) (by omega) (by omega),
        fold_bca (a+1) (b-1) (c-1) (by omega) (by omega)]
    have hAM : a.toNat = ((a+b)/2).toNat := by omega
    have hlAM : ¬ a.toNat < ((a+b)/2).toNat := by omega
    have hD : ((c-b)/2).toNat = 0 := by omega
    have hDpos : ¬ 0 < ((c-b)/2).toNat := by omega
    simp only [encode,children,lowest,h₀,hAM,hlAM,hD,hDpos,if_false,if_true,Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]
    all_goals (try split_ifs) <;> (try simp only [Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]) <;> omega
  · left
    change (fold (a-1) (b+1) (c+1),fold (a+1) (b-1) (c-1)) = _
    rw [fold_abc (a-1) (b+1) (c+1) (by omega) (by omega),
        fold_bac (a+1) (b-1) (c-1) (by omega) (by omega)]
    have hAM : a.toNat = ((a+b)/2).toNat := by omega
    have hlAM : ¬ a.toNat < ((a+b)/2).toNat := by omega
    have hD : ((c-b)/2).toNat ≠ 0 := by omega
    have hDpos : 0 < ((c-b)/2).toNat := by omega
    simp only [encode,children,lowest,h₀,hAM,hlAM,hD,hDpos,if_false,if_true,Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]
    all_goals (try split_ifs) <;> (try simp only [Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]) <;> omega
  · left
    change (fold (a-1) (b+1) (c+1),fold (a+1) (b-1) (c-1)) = _
    rw [fold_abc (a-1) (b+1) (c+1) (by omega) (by omega),
        fold_abc (a+1) (b-1) (c-1) (by omega) (by omega)]
    have hAM : a.toNat ≠ ((a+b)/2).toNat := by omega
    have hlAM : a.toNat < ((a+b)/2).toNat := by omega
    have hD : ((c-b)/2).toNat = 0 := by omega
    have hDpos : ¬ 0 < ((c-b)/2).toNat := by omega
    simp only [encode,children,lowest,h₀,hAM,hlAM,hD,hDpos,if_false,if_true,Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]
    all_goals (try split_ifs) <;> (try simp only [Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]) <;> omega
  · left
    change (fold (a-1) (b+1) (c+1),fold (a+1) (b-1) (c-1)) = _
    rw [fold_abc (a-1) (b+1) (c+1) (by omega) (by omega),
        fold_abc (a+1) (b-1) (c-1) (by omega) (by omega)]
    have hAM : a.toNat ≠ ((a+b)/2).toNat := by omega
    have hlAM : a.toNat < ((a+b)/2).toNat := by omega
    have hD : ((c-b)/2).toNat ≠ 0 := by omega
    have hDpos : 0 < ((c-b)/2).toNat := by omega
    simp only [encode,children,lowest,h₀,hAM,hlAM,hD,hDpos,if_false,if_true,Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]
    all_goals (try split_ifs) <;> (try simp only [Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]) <;> omega

theorem sorted_middle (a b c : ℤ) (ha : 0<a) (hab : a≤b) (hbc : b≤c)
    (hp : a%2=b%2) (hq : b%2=c%2) :
    EquivPair (pair a b c false true false) (children (encode a b c) .middle) := by
  have h₀ : a.toNat ≠ 0 := by omega
  by_cases e₁ : a=b <;> by_cases e₂ : b=c
  · left
    change (fold (a+1) (b-1) (c+1),fold (a-1) (b+1) (c-1)) = _
    rw [fold_bac (a+1) (b-1) (c+1) (by omega) (by omega),
        fold_acb (a-1) (b+1) (c-1) (by omega) (by omega)]
    have hAM : a.toNat = ((a+b)/2).toNat := by omega
    have hlAM : ¬ a.toNat < ((a+b)/2).toNat := by omega
    have hD : ((c-b)/2).toNat = 0 := by omega
    have hDpos : ¬ 0 < ((c-b)/2).toNat := by omega
    simp only [encode,children,middle,lowest,h₀,hAM,hlAM,hD,hDpos,if_false,if_true,Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]
    all_goals (try split_ifs) <;> (try simp only [Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]) <;> omega
  · left
    change (fold (a+1) (b-1) (c+1),fold (a-1) (b+1) (c-1)) = _
    rw [fold_bac (a+1) (b-1) (c+1) (by omega) (by omega),
        fold_abc (a-1) (b+1) (c-1) (by omega) (by omega)]
    have hAM : a.toNat = ((a+b)/2).toNat := by omega
    have hlAM : ¬ a.toNat < ((a+b)/2).toNat := by omega
    have hD : ((c-b)/2).toNat ≠ 0 := by omega
    have hDpos : 0 < ((c-b)/2).toNat := by omega
    simp only [encode,children,middle,lowest,h₀,hAM,hlAM,hD,hDpos,if_false,if_true,Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]
    all_goals (try split_ifs) <;> (try simp only [Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]) <;> omega
  · right
    change (fold (a+1) (b-1) (c+1),fold (a-1) (b+1) (c-1)) = _
    rw [fold_abc (a+1) (b-1) (c+1) (by omega) (by omega),
        fold_acb (a-1) (b+1) (c-1) (by omega) (by omega)]
    have hAM : a.toNat ≠ ((a+b)/2).toNat := by omega
    have hlAM : a.toNat < ((a+b)/2).toNat := by omega
    have hD : ((c-b)/2).toNat = 0 := by omega
    have hDpos : ¬ 0 < ((c-b)/2).toNat := by omega
    simp only [encode,children,middle,lowest,h₀,hAM,hlAM,hD,hDpos,if_false,if_true,Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]
    all_goals (try split_ifs) <;> (try simp only [Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]) <;> omega
  · right
    change (fold (a+1) (b-1) (c+1),fold (a-1) (b+1) (c-1)) = _
    rw [fold_abc (a+1) (b-1) (c+1) (by omega) (by omega),
        fold_abc (a-1) (b+1) (c-1) (by omega) (by omega)]
    have hAM : a.toNat ≠ ((a+b)/2).toNat := by omega
    have hlAM : a.toNat < ((a+b)/2).toNat := by omega
    have hD : ((c-b)/2).toNat ≠ 0 := by omega
    have hDpos : 0 < ((c-b)/2).toNat := by omega
    simp only [encode,children,middle,lowest,h₀,hAM,hlAM,hD,hDpos,if_false,if_true,Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]
    all_goals (try split_ifs) <;> (try simp only [Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]) <;> omega

theorem sorted_highest (a b c : ℤ) (ha : 0<a) (hab : a≤b) (hbc : b≤c)
    (hp : a%2=b%2) (hq : b%2=c%2) :
    EquivPair (pair a b c false false true) (children (encode a b c) .highest) := by
  have h₀ : a.toNat ≠ 0 := by omega
  by_cases e₁ : a=b <;> by_cases e₂ : b=c
  · left
    change (fold (a+1) (b+1) (c-1),fold (a-1) (b-1) (c+1)) = _
    rw [fold_cab (a+1) (b+1) (c-1) (by omega) (by omega),
        fold_abc (a-1) (b-1) (c+1) (by omega) (by omega)]
    have hAM : a.toNat = ((a+b)/2).toNat := by omega
    have hlAM : ¬ a.toNat < ((a+b)/2).toNat := by omega
    have hD : ((c-b)/2).toNat = 0 := by omega
    have hDpos : ¬ 0 < ((c-b)/2).toNat := by omega
    simp only [encode,children,highest,lowest,middle,h₀,hAM,hlAM,hD,hDpos,if_false,if_true,Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]
    all_goals (try split_ifs) <;> (try simp only [Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]) <;> omega
  · right
    change (fold (a+1) (b+1) (c-1),fold (a-1) (b-1) (c+1)) = _
    rw [fold_abc (a+1) (b+1) (c-1) (by omega) (by omega),
        fold_abc (a-1) (b-1) (c+1) (by omega) (by omega)]
    have hAM : a.toNat = ((a+b)/2).toNat := by omega
    have hlAM : ¬ a.toNat < ((a+b)/2).toNat := by omega
    have hD : ((c-b)/2).toNat ≠ 0 := by omega
    have hDpos : 0 < ((c-b)/2).toNat := by omega
    simp only [encode,children,highest,lowest,middle,h₀,hAM,hlAM,hD,hDpos,if_false,if_true,Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]
    all_goals (try split_ifs) <;> (try simp only [Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]) <;> omega
  · right
    change (fold (a+1) (b+1) (c-1),fold (a-1) (b-1) (c+1)) = _
    rw [fold_acb (a+1) (b+1) (c-1) (by omega) (by omega),
        fold_abc (a-1) (b-1) (c+1) (by omega) (by omega)]
    have hAM : a.toNat ≠ ((a+b)/2).toNat := by omega
    have hlAM : a.toNat < ((a+b)/2).toNat := by omega
    have hD : ((c-b)/2).toNat = 0 := by omega
    have hDpos : ¬ 0 < ((c-b)/2).toNat := by omega
    simp only [encode,children,highest,lowest,middle,h₀,hAM,hlAM,hD,hDpos,if_false,if_true,Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]
    all_goals (try split_ifs) <;> (try simp only [Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]) <;> omega
  · right
    change (fold (a+1) (b+1) (c-1),fold (a-1) (b-1) (c+1)) = _
    rw [fold_abc (a+1) (b+1) (c-1) (by omega) (by omega),
        fold_abc (a-1) (b-1) (c+1) (by omega) (by omega)]
    have hAM : a.toNat ≠ ((a+b)/2).toNat := by omega
    have hlAM : a.toNat < ((a+b)/2).toNat := by omega
    have hD : ((c-b)/2).toNat ≠ 0 := by omega
    have hDpos : 0 < ((c-b)/2).toNat := by omega
    simp only [encode,children,highest,lowest,middle,h₀,hAM,hlAM,hD,hDpos,if_false,if_true,Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]
    all_goals (try split_ifs) <;> (try simp only [Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]) <;> omega

theorem sorted_same (a b c : ℤ) (ha : 0<a) (hab : a≤b) (hbc : b≤c)
    (hp : a%2=b%2) (hq : b%2=c%2) :
    EquivPair (pair a b c true true true) (children (encode a b c) .same) := by
  have h₀ : a.toNat ≠ 0 := by omega
  by_cases e₁ : a=b <;> by_cases e₂ : b=c
  · left
    change (fold (a-1) (b-1) (c-1),fold (a+1) (b+1) (c+1)) = _
    rw [fold_abc (a-1) (b-1) (c-1) (by omega) (by omega),
        fold_abc (a+1) (b+1) (c+1) (by omega) (by omega)]
    have hAM : a.toNat = ((a+b)/2).toNat := by omega
    have hlAM : ¬ a.toNat < ((a+b)/2).toNat := by omega
    have hD : ((c-b)/2).toNat = 0 := by omega
    have hDpos : ¬ 0 < ((c-b)/2).toNat := by omega
    simp only [encode,children,same,h₀,hAM,hlAM,hD,hDpos,if_false,if_true,Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]
    all_goals (try split_ifs) <;> (try simp only [Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]) <;> omega
  · left
    change (fold (a-1) (b-1) (c-1),fold (a+1) (b+1) (c+1)) = _
    rw [fold_abc (a-1) (b-1) (c-1) (by omega) (by omega),
        fold_abc (a+1) (b+1) (c+1) (by omega) (by omega)]
    have hAM : a.toNat = ((a+b)/2).toNat := by omega
    have hlAM : ¬ a.toNat < ((a+b)/2).toNat := by omega
    have hD : ((c-b)/2).toNat ≠ 0 := by omega
    have hDpos : 0 < ((c-b)/2).toNat := by omega
    simp only [encode,children,same,h₀,hAM,hlAM,hD,hDpos,if_false,if_true,Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]
    all_goals (try split_ifs) <;> (try simp only [Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]) <;> omega
  · left
    change (fold (a-1) (b-1) (c-1),fold (a+1) (b+1) (c+1)) = _
    rw [fold_abc (a-1) (b-1) (c-1) (by omega) (by omega),
        fold_abc (a+1) (b+1) (c+1) (by omega) (by omega)]
    have hAM : a.toNat ≠ ((a+b)/2).toNat := by omega
    have hlAM : a.toNat < ((a+b)/2).toNat := by omega
    have hD : ((c-b)/2).toNat = 0 := by omega
    have hDpos : ¬ 0 < ((c-b)/2).toNat := by omega
    simp only [encode,children,same,h₀,hAM,hlAM,hD,hDpos,if_false,if_true,Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]
    all_goals (try split_ifs) <;> (try simp only [Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]) <;> omega
  · left
    change (fold (a-1) (b-1) (c-1),fold (a+1) (b+1) (c+1)) = _
    rw [fold_abc (a-1) (b-1) (c-1) (by omega) (by omega),
        fold_abc (a+1) (b+1) (c+1) (by omega) (by omega)]
    have hAM : a.toNat ≠ ((a+b)/2).toNat := by omega
    have hlAM : a.toNat < ((a+b)/2).toNat := by omega
    have hD : ((c-b)/2).toNat ≠ 0 := by omega
    have hDpos : 0 < ((c-b)/2).toNat := by omega
    simp only [encode,children,same,h₀,hAM,hlAM,hD,hDpos,if_false,if_true,Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]
    all_goals (try split_ifs) <;> (try simp only [Prod.mk.injEq,State.mk.injEq,Prod.fst,Prod.snd]) <;> omega

theorem sorted_pair (a b c : ℤ) (ha : 0<a) (hab : a≤b) (hbc : b≤c)
    (hp : a%2=b%2) (hq : b%2=c%2) :
    (∀ x y z, ∃ u, EquivPair (pair a b c x y z) (children (encode a b c) u)) ∧
    EquivPair (pair a b c true false false) (children (encode a b c) .lowest) := by
  have L := sorted_lowest a b c ha hab hbc hp hq
  have M := sorted_middle a b c ha hab hbc hp hq
  have H := sorted_highest a b c ha hab hbc hp hq
  have S := sorted_same a b c ha hab hbc hp hq
  refine ⟨?_,L⟩
  intro x y z
  cases x <;> cases y <;> cases z
  · exact ⟨.same, S.flip⟩
  · exact ⟨.highest, H⟩
  · exact ⟨.middle, M⟩
  · exact ⟨.lowest, L.flip⟩
  · exact ⟨.lowest, L⟩
  · exact ⟨.middle, M.flip⟩
  · exact ⟨.highest, H.flip⟩
  · exact ⟨.same, S⟩

end MO475923Vector

namespace MO475923Vector
open MO475923Bellman
open ThreePlayerSorted

abbrev Ranks := Fin 3 × Fin 3 × Fin 3

def ranks (x : Position 3) : Ranks :=
  if x 1 ≤ x 0 then
    if x 2 ≤ x 1 then (0,1,2) else if x 2 ≤ x 0 then (0,2,1) else (2,0,1)
  else if x 2 ≤ x 0 then (1,0,2) else if x 2 ≤ x 1 then (1,2,0) else (2,1,0)

def ListsAll (t : Ranks) : Prop :=
  t=(0,1,2) ∨ t=(0,2,1) ∨ t=(1,0,2) ∨ t=(1,2,0) ∨ t=(2,0,1) ∨ t=(2,1,0)
def Descending (x : Position 3) (t : Ranks) : Prop := x t.2.2 ≤ x t.2.1 ∧ x t.2.1 ≤ x t.1

theorem ranks_spec (x : Position 3) : ListsAll (ranks x) ∧ Descending x (ranks x) := by
  unfold ranks
  repeat' split
  all_goals simp [ListsAll, Descending, *] <;> omega

def leader (x : Position 3) (j : Fin 3) : Bool := decide (j=(ranks x).1)

lemma rank_distinct {t : Ranks} (h : ListsAll t) : t.2.1 ≠ t.1 ∧ t.2.2 ≠ t.1 := by
  rcases h with h|h|h|h|h|h <;> rw [h] <;> decide

lemma three_values (j : Fin 3) : j=0 ∨ j=1 ∨ j=2 := by fin_cases j <;> decide

theorem leader_isolates_maximal (x : Position 3) :
    ∃ i, (∀ j, x j ≤ x i) ∧ ∀ j, j ≠ i → leader x i ≠ leader x j := by
  have ⟨hr,hx⟩ := ranks_spec x
  refine ⟨(ranks x).1,?_,?_⟩
  · intro j
    rcases hr with h|h|h|h|h|h <;> rw [h] at hx ⊢ <;>
      simp only [Descending] at hx <;> rcases three_values j with rfl|rfl|rfl <;> dsimp at * <;> omega
  · intro j hj
    simp [leader,hj]

def distAt (K : ℕ) (x : Position 3) (i : Fin 3) : ℤ := K-x i
def folded (K : ℕ) (x : Position 3) : State := fold (distAt K x 0) (distAt K x 1) (distAt K x 2)
noncomputable def candidate (K : ℕ) (x : Position 3) : ℝ := ThreePlayerSorted.value (folded K x)

def Good (K : ℕ) (x : Position 3) : Prop :=
  (∀ i, 0 ≤ distAt K x i) ∧ (∀ i j, distAt K x i % 2 = distAt K x j % 2)

lemma fold_sorted {a b c : ℤ} (hab : a≤b) (hbc : b≤c) : fold a b c = encode a b c := by
  simp only [fold,min_eq_left hbc,min_eq_left hab, max_eq_right hbc,max_eq_right (hab.trans hbc)]
  congr 1 <;> omega

lemma fold_comm12 (a b c : ℤ) : fold b a c = fold a b c := by
  simp only [fold, min_left_comm b a c, max_left_comm b a c, add_comm b a]

lemma fold_comm23 (a b c : ℤ) : fold a c b = fold a b c := by
  simp only [fold,min_comm c b,max_comm c b]
  congr 1 <;> omega

theorem fold_reordered (f : Fin 3 → ℤ) {t : Ranks} (ht : ListsAll t) :
    fold (f 0) (f 1) (f 2) = fold (f t.1) (f t.2.1) (f t.2.2) := by
  rcases ht with h|h|h|h|h|h <;> rw [h] <;> dsimp
  · exact (fold_comm23 _ _ _).symm
  · exact (fold_comm12 _ _ _).symm
  · exact (fold_comm12 _ _ _).symm.trans (fold_comm23 _ _ _).symm
  · exact (fold_comm23 _ _ _).symm.trans (fold_comm12 _ _ _).symm
  · exact (fold_comm12 _ _ _).symm.trans ((fold_comm23 _ _ _).symm.trans (fold_comm12 _ _ _).symm)

lemma sorted_dists (K : ℕ) (x : Position 3) :
    distAt K x (ranks x).1 ≤ distAt K x (ranks x).2.1 ∧
    distAt K x (ranks x).2.1 ≤ distAt K x (ranks x).2.2 := by
  have ⟨h,j⟩ := (ranks_spec x).2
  unfold distAt; omega

theorem folded_eq (K : ℕ) (x : Position 3) :
    folded K x = encode (distAt K x (ranks x).1) (distAt K x (ranks x).2.1) (distAt K x (ranks x).2.2) :=
  (fold_reordered (distAt K x) (ranks_spec x).1).trans (fold_sorted (sorted_dists K x).1 (sorted_dists K x).2)

theorem no_terminal {K : ℕ} {x : Position 3} (ht : (firstArrival 3 K).terminal x=false) :
    ∀ i, 0 < distAt K x i := by
  have h : ¬ ∃ i, (K:ℤ) ≤ x i := by simpa [firstArrival] using ht
  intro i; unfold distAt; exact sub_pos.mpr (lt_of_not_ge (fun hi => h ⟨i,hi⟩))

lemma dist_move (K : ℕ) (x : Position 3) (u : Answers 3) (b : Bool) (i : Fin 3) :
    distAt K ((firstArrival 3 K).move x u b) i = step (distAt K x i) (u i) b := by
  by_cases h : u i=b <;> simp [distAt,step,firstArrival,h] <;> ring

theorem good_stable {K : ℕ} {x : Position 3} (hx : Good K x) (ht : (firstArrival 3 K).terminal x=false)
    (u : Answers 3) (b : Bool) : Good K ((firstArrival 3 K).move x u b) := by
  have ha := no_terminal ht
  constructor
  · intro i; rw [dist_move]; unfold step; split <;> have h := ha i <;> omega
  · intro i j; rw [dist_move,dist_move]; unfold step; have h := hx.2 i j
    split <;> split <;> omega

theorem good_initial (K : ℕ) : Good K (fun _ => 0) := by
  simp [Good, distAt]

theorem folded_initial (K : ℕ) : folded K (fun _ => 0) = ⟨K,K,0⟩ := by
  simp [folded,distAt,fold,encode] <;> congr 1 <;> omega

theorem folded_child (K : ℕ) (x : Position 3) (u : Answers 3) (bit : Bool) :
    folded K ((firstArrival 3 K).move x u bit) =
    fold (step (distAt K x (ranks x).1) (u (ranks x).1) bit)
      (step (distAt K x (ranks x).2.1) (u (ranks x).2.1) bit)
      (step (distAt K x (ranks x).2.2) (u (ranks x).2.2) bit) := by
  unfold folded
  rw [fold_reordered _ (ranks_spec x).1]
  simp only [dist_move]

end MO475923Vector

namespace MO475923Vector
open MO475923Bellman ThreePlayerSorted

lemma rank_smallest (K : ℕ) (x : Position 3) (i : Fin 3) :
    distAt K x (ranks x).1 ≤ distAt K x i := by
  have ⟨hr,hx⟩ := ranks_spec x
  rcases hr with h|h|h|h|h|h <;> rw [h] at hx ⊢ <;>
    simp only [Descending] at hx <;> rcases three_values i with rfl|rfl|rfl <;> dsimp [distAt] at * <;> omega

lemma middle_le_max01 (K : ℕ) (x : Position 3) :
    distAt K x (ranks x).2.1 ≤ max (distAt K x 0) (distAt K x 1) := by
  have ⟨hr,hx⟩ := ranks_spec x
  rcases hr with h|h|h|h|h|h <;> rw [h] at hx ⊢ <;> dsimp [Descending,distAt] at * <;> omega

lemma encode_valid {a b c : ℤ} (h : a≤b) : Valid (encode a b c) := by
  change a.toNat ≤ ((a+b)/2).toNat
  omega

lemma folded_valid (K : ℕ) (x : Position 3) : Valid (folded K x) := by
  rw [folded_eq]
  exact encode_valid (sorted_dists K x).1

lemma encode_product_bound {a b c : ℤ} (ha : 0≤a) (hab : a≤b) (hp : a%2=b%2) :
    ThreePlayerSorted.value (encode a b c) ≤ (a:ℝ)*(b:ℝ) := by
  have h := (value_bounds (encode a b c) (encode_valid hab)).2
  change ThreePlayerSorted.value (encode a b c) ≤
    (a.toNat:ℝ)*(2*(((a+b)/2).toNat:ℝ)-(a.toNat:ℝ)) at h
  have hAi : (a.toNat:ℤ) = a := by omega
  have hMi : 2*(((a+b)/2).toNat:ℤ) - (a.toNat:ℤ) = b := by omega
  have hA : (a.toNat:ℝ) = (a:ℝ) := by exact_mod_cast hAi
  have hM : 2*(((a+b)/2).toNat:ℝ) - (a.toNat:ℝ) = (b:ℝ) := by exact_mod_cast hMi
  rw [hM,hA] at h
  exact h

theorem candidate_bound (K : ℕ) (x : Position 3) (hx : Good K x) :
    0≤ candidate K x ∧ candidate K x ≤ ((x 0:ℝ)-K)^2+((x 1:ℝ)-K)^2 := by
  refine ⟨(value_bounds _ (folded_valid K x)).1,?_⟩
  let a := distAt K x (ranks x).1
  let b := distAt K x (ranks x).2.1
  let c := distAt K x (ranks x).2.2
  have hab : a ≤ b := (sorted_dists K x).1
  have hab' : (a:ℝ) ≤ (b:ℝ) := by exact_mod_cast hab
  have hb : 0 ≤ (b:ℝ) := by exact_mod_cast hx.1 (ranks x).2.1
  have hmax : b ≤ max (distAt K x 0) (distAt K x 1) := middle_le_max01 K x
  have hp : a%2=b%2 := hx.2 _ _
  have hprod : candidate K x ≤ (a:ℝ)*(b:ℝ) := by
    rw [candidate,folded_eq]; exact encode_product_bound (c:=c) (hx.1 _) hab hp
  have hs := hprod.trans (mul_le_mul_of_nonneg_right hab' hb)
  rcases le_total (distAt K x 0) (distAt K x 1) with h | h
  · rw [max_eq_right h] at hmax
    have h' : (b:ℝ) ≤ (K:ℝ) - x 1 := by dsimp [distAt] at hmax; exact_mod_cast hmax
    nlinarith [sq_nonneg ((x 0:ℝ)-K),sq_le_sq' (by linarith : -((K:ℝ) - x 1) ≤ b) h']
  · rw [max_eq_left h] at hmax
    have h' : (b:ℝ) ≤ (K:ℝ) - x 0 := by dsimp [distAt] at hmax; exact_mod_cast hmax
    nlinarith [sq_nonneg ((x 1:ℝ)-K),sq_le_sq' (by linarith : -((K:ℝ) - x 0) ≤ b) h']

theorem candidate_terminal {K : ℕ} {x : Position 3} (hx : Good K x)
    (ht : (firstArrival 3 K).terminal x=true) : candidate K x=0 := by
  have he : ∃ i, (K:ℤ) ≤ x i := by simpa only [firstArrival, decide_eq_true_eq] using ht
  obtain ⟨i,hi⟩ := he
  have h := rank_smallest K x i
  have hd : distAt K x i ≤ 0 := by dsimp [distAt]; omega
  have hz : (distAt K x (ranks x).1).toNat = 0 := by omega
  rw [candidate,folded_eq]
  simp [encode,ThreePlayerSorted.value,hz]

def movePair (K : ℕ) (x : Position 3) (u : Answers 3) : State × State :=
  (folded K ((firstArrival 3 K).move x u true),folded K ((firstArrival 3 K).move x u false))

lemma movePair_eq (K : ℕ) (x : Position 3) (u : Answers 3) :
    movePair K x u = pair (distAt K x (ranks x).1) (distAt K x (ranks x).2.1)
      (distAt K x (ranks x).2.2) (u (ranks x).1) (u (ranks x).2.1) (u (ranks x).2.2) := by
  unfold movePair pair
  rw [folded_child K x u true,folded_child K x u false]

theorem represented_steps {K : ℕ} {x : Position 3} (hx : Good K x)
    (ht : (firstArrival 3 K).terminal x=false) :
    (∀ u : Answers 3, ∃ v, EquivPair (movePair K x u) (children (folded K x) v)) ∧
      EquivPair (movePair K x (leader x)) (children (folded K x) .lowest) := by
  have hs := sorted_pair _ _ _ (no_terminal ht (ranks x).1)
    (sorted_dists K x).1 (sorted_dists K x).2 (hx.2 _ _) (hx.2 _ _)
  constructor
  · intro u
    rw [movePair_eq,folded_eq]
    exact hs.1 _ _ _
  · rw [movePair_eq,folded_eq]
    have hd := rank_distinct (ranks_spec x).1
    simpa [leader,hd.1,hd.2] using hs.2

lemma matched_cost {K : ℕ} {x : Position 3} {u : Answers 3} {v : Action}
    (ht : (firstArrival 3 K).terminal x=false)
    (h : EquivPair (movePair K x u) (children (folded K x) v)) :
    cost (folded K x) v = 1+(candidate K ((firstArrival 3 K).move x u true)+
      candidate K ((firstArrival 3 K).move x u false))/2 := by
  have ha := no_terminal ht (ranks x).1
  have hz : (folded K x).a ≠ 0 := by rw [folded_eq]; change (distAt K x (ranks x).1).toNat ≠ 0; omega
  simp only [cost,hz,if_false]
  change _ = 1+(ThreePlayerSorted.value (movePair K x u).1+
    ThreePlayerSorted.value (movePair K x u).2)/2
  rcases h with h | h <;> rw [h] <;> dsimp <;> ring

theorem step_exact {K : ℕ} {x : Position 3} (hx : Good K x)
    (ht : (firstArrival 3 K).terminal x=false) :
    (∀ u, candidate K x ≤ 1+(candidate K ((firstArrival 3 K).move x u true)+
      candidate K ((firstArrival 3 K).move x u false))/2) ∧
    candidate K x = 1+(candidate K ((firstArrival 3 K).move x (leader x) true)+
      candidate K ((firstArrival 3 K).move x (leader x) false))/2 := by
  have hm := represented_steps hx ht
  have hbell := bellman _ (folded_valid K x)
  constructor
  · intro u
    obtain ⟨v,hv⟩ := hm.1 u
    exact (hbell.1 v).trans_eq (matched_cost ht hv)
  · exact hbell.2.trans (matched_cost ht hm.2)

theorem exact_value {K : ℕ} (hK : 2≤K) :
    MO475923Bellman.value (firstArrival 3 K) (fun _ => 0) =
      ENNReal.ofReal ((9*(K:ℝ)^2+4)/15) := by
  have h := MO475923Verification.verify_on (n:=3) (K:=K) (by decide) 0 1 (Good K) (candidate K)
    (fun _ => candidate_terminal) (candidate_bound K)
    (fun _ => good_stable) (fun x hx ht => ⟨(step_exact hx ht).1,leader x,(step_exact hx ht).2⟩)
    (fun _ => 0) (good_initial K)
  rw [candidate,folded_initial,common_start_value K hK] at h
  exact h

end MO475923Vector

namespace MO475923Vector
open MO475923Bellman
open scoped ENNReal

theorem three_players (K : ℕ) (hK : 0<K) :
    ∃ f : Position 3 → Answers 3,
      (∀ x, ∃ i : Fin 3, (∀ j, x j ≤ x i) ∧ ∀ j, j ≠ i → f x i ≠ f x j) ∧
      expected (firstArrival 3 K) (stationary f) (fun _ => 0) = optimum K (fun _ : Fin 3 => 0) ∧
      optimum K (fun _ : Fin 3 => 0) =
        if K=1 then 1 else ENNReal.ofReal ((9*(K:ℝ)^2+4)/15) := by
  let g := firstArrival 3 K
  let x0 : Position 3 := fun _ => 0
  have hv := MO475923Verification.verify_on (n:=3) (K:=K) (by decide) 0 1 (Good K) (candidate K)
    (fun _ => candidate_terminal) (candidate_bound K) (fun _ => good_stable)
    (fun x hx ht => ⟨(step_exact hx ht).1,leader x,(step_exact hx ht).2⟩) x0 (good_initial K)
  rw [optimum_eq_value]
  refine ⟨leader, leader_isolates_maximal, ?_,?_⟩
  · exact MO475923Verification.controller_on g leader (Good K) (candidate K)
      (fun x hx => (candidate_bound K x hx).1) (fun x hx ht => good_stable hx ht (leader x))
      (fun _ hx ht => (step_exact hx ht).2) x0 (good_initial K) hv
  · change MO475923Bellman.value (firstArrival 3 K) x0 = _
    rw [hv]
    change ENNReal.ofReal (ThreePlayerSorted.value (folded K (fun _ => 0))) = _
    rw [folded_initial]
    split
    · rename_i h
      subst K
      norm_num [ThreePlayerSorted.value,ThreePlayerSorted.g]
    · rename_i h
      rw [ThreePlayerSorted.common_start_value K (by omega)]

end MO475923Vector
end OMA.S_mo_475923

open OMA.S_mo_475923 in
theorem OMA.solution : type_of% @OMA.S_mo_475923.main := by
  exact ⟨fun n K hn _ => MO475923Bellman.all_players n K hn, MO475923Two.two_players,
    MO475923Vector.three_players⟩
