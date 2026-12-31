import Mathlib.Tactic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Conditional avoidance and collision separation
An abstract finite-event mass interface for the conditional local-lemma step
in David Rosa, Erdős 1186, 22 Dec 2026, §5 (9f4d599). This proves the
conditioning mechanism, not the progression construction or its asymptotics.
-/

open Finset
namespace Svyable.Conditioning
variable {ι : Type*} [DecidableEq ι]

def loss (P : Finset ι → ℝ) (i : ι) (S : Finset ι) : ℝ :=
  P S - P (insert i S)

theorem union_cost (P : Finset ι → ℝ) (c : ι → ℝ) (T U : Finset ι)
    (step : ∀ V ⊆ U, ∀ i ∈ U, i ∉ V →
      loss P i (T ∪ V) ≤ c i * P T) :
    P T - P (T ∪ U) ≤ (∑ i ∈ U, c i) * P T := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    have hs : ∀ V ⊆ U, ∀ j ∈ U, j ∉ V →
        loss P j (T ∪ V) ≤ c j * P T := by
      intro V hV j hj hjV
      exact step V (hV.trans (Finset.subset_insert i U)) j
        (Finset.mem_insert_of_mem hj) hjV
    have h₁ := ih hs
    have h₂ := step U (Finset.subset_insert i U) i (Finset.mem_insert_self i U) hi
    unfold loss at h₂
    have he : T ∪ insert i U = insert i (T ∪ U) := by
      ext x
      simp only [mem_union, mem_insert]
      tauto
    rw [he, sum_insert hi, add_mul]
    linarith

/-- Multiplicative inflation by at most two. The mass conditions are the
finite-event identities: avoidance decreases under further conditioning,
event-and-avoidance also decreases, and nonneighbors are jointly independent. -/
theorem local_loss
    (P : Finset ι → ℝ) (b : ι → ℝ) (adj : ι → ι → Prop)
    (hmono : ∀ T S, T ⊆ S → 0 ≤ P S ∧ P S ≤ P T)
    (hdec : ∀ i T S, T ⊆ S → loss P i S ≤ loss P i T)
    (hb : ∀ i, 0 ≤ b i)
    (hind : ∀ i S, i ∉ S → (∀ j ∈ S, ¬ adj i j) →
      loss P i S ≤ b i * P S)
    (hbudget : ∀ i U, (∀ j ∈ U, adj i j) → (∑ j ∈ U, 2*b j) ≤ 1/2) :
    ∀ S i, i ∉ S → loss P i S ≤ 2*b i*P S := by
  classical
  have main : ∀ n : ℕ, ∀ S : Finset ι, S.card = n →
      ∀ i, i ∉ S → loss P i S ≤ 2*b i*P S := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hS i hi
      let T := S.filter (fun j => ¬ adj i j)
      let U := S.filter (adj i)
      have hT : T ⊆ S := filter_subset _ _
      have hU : U ⊆ S := filter_subset _ _
      have hsep : T ∪ U = S := by
        ext j
        simp [T,U]; tauto
      have hstep : ∀ V ⊆ U, ∀ j ∈ U, j ∉ V →
          loss P j (T ∪ V) ≤ (2*b j)*P T := by
        intro V hV j hj hjV
        have hjT : j ∉ T := by
          intro ht
          exact (mem_filter.mp ht).2 (mem_filter.mp hj).2
        have hjTV : j ∉ T ∪ V := by simp [hjT,hjV]
        have hsub : T ∪ V ⊆ S := union_subset hT (hV.trans hU)
        have hsub' : insert j (T ∪ V) ⊆ S := insert_subset (hU hj) hsub
        have hcard := card_le_card hsub'
        rw [card_insert_of_notMem hjTV,hS] at hcard
        have hlt : (T ∪ V).card < n := by omega
        have hL := ih _ hlt (T ∪ V) rfl j hjTV
        have hM := (hmono T (T ∪ V) subset_union_left).2
        exact hL.trans (mul_le_mul_of_nonneg_left hM (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hb j)))
      have hC := union_cost P (fun j=>2*b j) T U hstep
      rw [hsep] at hC
      have hsum := hbudget i U (fun j hj => (mem_filter.mp hj).2)
      have hpos := (hmono T T Subset.rfl).1
      have hhalf := mul_le_mul_of_nonneg_right hsum hpos
      have hlower : P T ≤ 2*P S := by linarith
      have hiT : i ∉ T := fun ht => hi (hT ht)
      have hnon : ∀ j∈T, ¬adj i j := fun j hj => (mem_filter.mp hj).2
      have hL := (hdec i T S hT).trans (hind i T hiT hnon)
      calc
        loss P i S ≤ b i * P T := hL
        _ ≤ b i * (2 * P S) := mul_le_mul_of_nonneg_left hlower (hb i)
        _ = 2*b i*P S := by ring
  exact fun S i hi => main S.card S rfl i hi

theorem avoidance_positive (P : Finset ι → ℝ) (b : ι → ℝ)
    (h0 : 0 < P ∅) (hb : ∀ i, 2*b i < 1)
    (hL : ∀ S i, i ∉ S → loss P i S ≤ 2*b i*P S) :
    ∀ S, 0 < P S := by
  intro S
  induction S using Finset.induction_on with
  | empty => exact h0
  | @insert i S hi ih =>
    have h := hL S i hi
    unfold loss at h
    have hp : 0 < (1-2*b i)*P S := mul_pos (by linarith [hb i]) ih
    linarith

/-- The query need not itself be one of the forbidden events. -/
theorem query_inflation (P Q : Finset ι → ℝ) (b : ι → ℝ) (p : ℝ)
    (T U : Finset ι)
    (hb : ∀ i, 0 ≤ b i) (hp : 0 ≤ p)
    (hn : 0 ≤ P T)
    (hmono : ∀ V, T ⊆ V → P V ≤ P T)
    (hqmono : Q (T ∪ U) ≤ Q T)
    (hqi : Q T ≤ p * P T)
    (hdis : Disjoint T U)
    (hL : ∀ S i, i ∉ S → loss P i S ≤ 2*b i*P S)
    (hbudget : (∑ j ∈ U, 2*b j) ≤ 1/2) :
    Q (T ∪ U) ≤ 2*p*P (T ∪ U) := by
  have step : ∀ V ⊆ U, ∀ i ∈ U, i ∉ V →
      loss P i (T ∪ V) ≤ (2*b i)*P T := by
    intro V hV i hi hiV
    have hiT : i ∉ T := fun ht => (Finset.disjoint_left.mp hdis ht hi)
    have hitv : i ∉ T ∪ V := by simp [hiT,hiV]
    exact (hL _ _ hitv).trans
      (mul_le_mul_of_nonneg_left (hmono _ subset_union_left) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hb i)))
  have hc := union_cost P (fun i=>2*b i) T U step
  have hhalf := mul_le_mul_of_nonneg_right hbudget hn
  have hlower : P T ≤ 2*P (T∪U) := by linarith
  calc
    Q (T∪U) ≤ p*P T := hqmono.trans hqi
    _ ≤ p*(2*P (T∪U)) := mul_le_mul_of_nonneg_left hlower hp
    _ = _ := by ring

/-- In one coordinate with separation at least one, two collision-center
values are less than one unit apart, regardless of the other coordinates. -/
theorem collision_center_width (x y C z w : ℝ)
    (hxy : 1 ≤ x-y) (_hzw : z ≤ w)
    (hz : |(x-z)^2-(y-z)^2+C| < 1)
    (hw : |(x-w)^2-(y-w)^2+C| < 1) : w-z < 1 := by
  have hz' := abs_lt.mp hz
  have hw' := abs_lt.mp hw
  by_contra! h
  have hprod := mul_nonneg (show 0 ≤ x-y-1 by linarith)
    (show 0 ≤ w-z by linarith)
  nlinarith [hz'.2,hw'.1]

/-- Squared-distance bands separate unit-spaced points on the same ray. -/
theorem ray_band_separation (x y : ℝ) (hx : 0 ≤ x)
    (hxy : x+1 ≤ y) : 1 ≤ y^2-x^2 := by
  have h := mul_nonneg (show 0 ≤ y-x-1 by linarith)
    (show 0 ≤ y+x by linarith)
  nlinarith

#print axioms union_cost
#print axioms local_loss
#print axioms avoidance_positive
#print axioms query_inflation
#print axioms collision_center_width
#print axioms ray_band_separation
end Svyable.Conditioning


namespace Svyable.Conditioning
open Finset
variable {ι Ω : Type*} [DecidableEq ι] [Fintype Ω]

/-- Weighted event mass on a finite probability space. No normalization needed. -/
noncomputable def eventMass (μ : Ω → ℝ) (E : Ω → Prop) : ℝ := by
  classical
  exact ∑ z, if E z then μ z else 0

def avoiding (B : ι → Ω → Prop) (S : Finset ι) (z : Ω) : Prop :=
  ∀ i ∈ S, ¬ B i z

noncomputable def avoidMass (μ : Ω → ℝ) (B : ι → Ω → Prop) (S : Finset ι) : ℝ :=
  eventMass μ (avoiding B S)

theorem eventMass_nonneg (μ : Ω → ℝ) (hμ : ∀ z, 0 ≤ μ z) (E : Ω → Prop) :
    0 ≤ eventMass μ E := by
  classical
  unfold eventMass
  exact sum_nonneg (fun z _ => by
    by_cases hz : E z <;> simp [hz,hμ z])

theorem eventMass_mono (μ : Ω → ℝ) (hμ : ∀ z, 0 ≤ μ z) {E F : Ω → Prop}
    (h : ∀ z, E z → F z) : eventMass μ E ≤ eventMass μ F := by
  classical
  unfold eventMass
  apply sum_le_sum
  intro z _
  by_cases hz : E z
  · simp [hz, h z hz]
  · by_cases hf : F z <;> simp [hz,hf,hμ z]

omit [Fintype Ω] in
theorem avoiding_insert (B : ι → Ω → Prop) (i : ι) (S : Finset ι) (z : Ω) :
    avoiding B (insert i S) z ↔ ¬B i z ∧ avoiding B S z := by
  simp [avoiding]

theorem avoidMass_loss_eq (μ : Ω → ℝ) (B : ι → Ω → Prop)
    (i : ι) (S : Finset ι) :
    loss (avoidMass μ B) i S =
      eventMass μ (fun z => B i z ∧ avoiding B S z) := by
  classical
  unfold loss avoidMass eventMass
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  rw [avoiding_insert]
  by_cases h₁ : B i z <;> by_cases h₂ : avoiding B S z <;> simp [h₁,h₂]

/-- All abstract mass laws are discharged by the actual finite probability
space. The remaining premise is precisely local independence, expressed
as the original event bound under avoidance of non-neighbors. -/
theorem finite_local_loss (μ : Ω → ℝ) (B : ι → Ω → Prop)
    (b : ι → ℝ) (adj : ι → ι → Prop)
    (hμ : ∀ z, 0 ≤ μ z) (hb : ∀ i, 0 ≤ b i)
    (hind : ∀ i S, i ∉ S → (∀ j ∈ S, ¬adj i j) →
        eventMass μ (fun z => B i z ∧ avoiding B S z) ≤ b i * avoidMass μ B S)
    (hbudget : ∀ i U, (∀ j∈U, adj i j) → (∑ j∈U, 2*b j) ≤ 1/2) :
    ∀ S i, i ∉ S →
      eventMass μ (fun z => B i z ∧ avoiding B S z) ≤ 2*b i * avoidMass μ B S := by
  have h := local_loss (avoidMass μ B) b adj
      (fun T S hTS => ⟨eventMass_nonneg μ hμ _, eventMass_mono μ hμ
        (fun z hz i hi => hz i (hTS hi))⟩)
      (by
        intro i T S hTS
        rw [avoidMass_loss_eq,avoidMass_loss_eq]
        exact eventMass_mono μ hμ (fun z hz => ⟨hz.1,fun j hj => hz.2 j (hTS hj)⟩))
      hb
      (by
        intro i S hi hnon
        rw [avoidMass_loss_eq]
        exact hind i S hi hnon)
      hbudget
  intro S i hi
  rw [←avoidMass_loss_eq]
  exact h S i hi

theorem finite_avoidance_positive (μ : Ω → ℝ) (B : ι → Ω → Prop)
    (b : ι → ℝ) (adj : ι → ι → Prop)
    (hμ : ∀ z, 0 ≤ μ z) (hpos : 0 < ∑ z, μ z)
    (hb : ∀ i, 0 ≤ b i) (hsmall : ∀ i, 2*b i < 1)
    (hind : ∀ i S, i ∉ S → (∀ j ∈ S, ¬adj i j) →
        eventMass μ (fun z => B i z ∧ avoiding B S z) ≤ b i * avoidMass μ B S)
    (hbudget : ∀ i U, (∀ j∈U, adj i j) → (∑ j∈U, 2*b j) ≤ 1/2) :
    ∀ S, 0 < avoidMass μ B S := by
  apply avoidance_positive (avoidMass μ B) b
  · simpa [avoidMass,eventMass,avoiding] using hpos
  · exact hsmall
  · intro S i hi
    rw [avoidMass_loss_eq]
    exact finite_local_loss μ B b adj hμ hb hind hbudget S i hi

#print axioms avoidMass_loss_eq
#print axioms finite_local_loss
#print axioms finite_avoidance_positive
end Svyable.Conditioning

namespace Svyable.Conditioning
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Discrete box version: one admissible center along the separating
coordinate per fixed choice of all other coordinates. -/
theorem grid_collision_count (q : ℕ) (x y : ℝ) (C : α → ℝ)
    (hxy : 1 ≤ x-y) (D : Finset (Fin q × α))
    (hD : ∀ a∈D, |(x-(a.1.val : ℝ))^2-(y-(a.1.val : ℝ))^2+C a.2| < 1) :
    D.card ≤ Fintype.card α := by
  classical
  have hinj : Set.InjOn Prod.snd (↑D : Set (Fin q × α)) := by
    intro a ha b hb hab
    have h₁ := hD a ha
    have h₂ := hD b hb
    change a.2 = b.2 at hab
    rw [← hab] at h₂
    have he : a.1.val = b.1.val := by
      rcases lt_trichotomy a.1.val b.1.val with hl|he|hg
      · have hle : (a.1.val : ℝ) ≤ (b.1.val : ℝ) := by exact_mod_cast hl.le
        have hd := collision_center_width x y (C a.2) _ _ hxy hle h₁ h₂
        have hh : a.1.val + 1 ≤ b.1.val := by omega
        have hh' : (a.1.val : ℝ)+1 ≤ (b.1.val : ℝ) := by exact_mod_cast hh
        linarith
      · exact he
      · have hle : (b.1.val : ℝ) ≤ (a.1.val : ℝ) := by exact_mod_cast hg.le
        have hd := collision_center_width x y (C a.2) _ _ hxy hle h₂ h₁
        have hh : b.1.val + 1 ≤ a.1.val := by omega
        have hh' : (b.1.val : ℝ)+1 ≤ (a.1.val : ℝ) := by exact_mod_cast hh
        linarith
    exact Prod.ext (Fin.ext he) hab
  rw [← card_image_of_injOn hinj]
  exact (card_le_card (subset_univ _)).trans_eq card_univ

#print axioms grid_collision_count
end Svyable.Conditioning

namespace Svyable.Conditioning
open Finset
variable {ι : Type*} [DecidableEq ι]

/-- Retain the actual neighboring-event budget rather than replacing it by
one half. If that budget is small, the inflation is close to one. -/
theorem query_budget_exact (P Q : Finset ι → ℝ) (b : ι → ℝ) (p : ℝ)
    (T U : Finset ι)
    (hb : ∀ i, 0 ≤ b i) (hp : 0 ≤ p)
    (hmono : ∀ V, T ⊆ V → P V ≤ P T)
    (hqmono : Q (T ∪ U) ≤ Q T)
    (hqi : Q T ≤ p * P T)
    (hdis : Disjoint T U)
    (hL : ∀ S i, i ∉ S → loss P i S ≤ 2*b i*P S)
    (hbudget : (∑ j∈U, 2*b j) ≤ 1) :
    (1-∑ j∈U,2*b j)*Q (T∪U) ≤ p*P (T∪U) := by
  have step : ∀ V ⊆ U, ∀ i ∈ U, i ∉ V →
      loss P i (T ∪ V) ≤ (2*b i)*P T := by
    intro V hV i hi hiV
    have hiT : i ∉ T := fun ht => (Finset.disjoint_left.mp hdis ht hi)
    have hitv : i ∉ T ∪ V := by simp [hiT,hiV]
    exact (hL _ _ hitv).trans
      (mul_le_mul_of_nonneg_left (hmono _ subset_union_left) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hb i)))
  have hc := union_cost P (fun i=>2*b i) T U step
  let c := ∑ j∈U,2*b j
  have hc' : (1-c)*P T ≤ P (T∪U) := by
    change P T-P (T∪U) ≤ c*P T at hc
    linarith
  have hnn : 0 ≤ 1-c := by
    dsimp [c]
    linarith
  change (1-c)*Q (T∪U) ≤ p*P (T∪U)
  calc
    _ ≤ (1-c)*(p*P T) := mul_le_mul_of_nonneg_left (hqmono.trans hqi) hnn
    _ = p*((1-c)*P T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc' hp

#print axioms query_budget_exact
end Svyable.Conditioning

namespace Svyable.Conditioning
open Finset
variable {ι Ω : Type*} [DecidableEq ι] [Fintype Ω]

/-- The finite-space conditional bound with no need to divide by avoidance
mass until after positivity has been proved. -/
theorem finite_query_budget (μ : Ω → ℝ) (B : ι → Ω → Prop)
    (E : Ω → Prop) (b : ι → ℝ) (p : ℝ) (adj : ι → ι → Prop)
    (T U : Finset ι)
    (hμ : ∀ z, 0 ≤ μ z) (hb : ∀ i, 0 ≤ b i) (hp : 0 ≤ p)
    (hind : ∀ i S, i ∉ S → (∀ j∈S, ¬adj i j) →
        eventMass μ (fun z => B i z ∧ avoiding B S z) ≤ b i*avoidMass μ B S)
    (hbudget : ∀ i V, (∀ j∈V,adj i j) → (∑ j∈V,2*b j) ≤ 1/2)
    (hqi : eventMass μ (fun z => E z ∧ avoiding B T z) ≤ p*avoidMass μ B T)
    (hdis : Disjoint T U) (hcost : (∑ j∈U,2*b j) ≤ 1) :
    (1-∑ j∈U,2*b j)*eventMass μ (fun z => E z ∧ avoiding B (T∪U) z)
        ≤ p*avoidMass μ B (T∪U) := by
  apply query_budget_exact (avoidMass μ B) (fun S=>eventMass μ (fun z=>E z ∧ avoiding B S z)) b p T U hb hp
  · intro V hV
    exact eventMass_mono μ hμ (fun z hz j hj => hz j (hV hj))
  · exact eventMass_mono μ hμ (fun z hz => ⟨hz.1,fun j hj => hz.2 j (mem_union_left U hj)⟩)
  · exact hqi
  · exact hdis
  · intro S i hi
    rw [avoidMass_loss_eq]
    exact finite_local_loss μ B b adj hμ hb hind hbudget S i hi
  · exact hcost

#print axioms finite_query_budget
end Svyable.Conditioning
