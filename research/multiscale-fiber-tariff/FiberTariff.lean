/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.
Generalized threshold-surplus accounting, inspired by David Avezzano's
Astra98Verify.Scales at f407e59e5f60057d67b2a003d2c538127d8e75aa.
The proof below is a new Mathlib-only abstraction, not a copy of donor code.
-/
module
public import Mathlib
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Finset
open scoped BigOperators
namespace Svyable.FiberTariff

variable {α β : Type*} [DecidableEq β]

def fiberSize (T : Finset α) (f : α → β) (t : α) : ℕ :=
  (T.filter fun x => f x = f t).card

def heavy (T : Finset α) (f : α → β) (k : ℕ) : Finset α :=
  T.filter fun t => k ≤ fiberSize T f t

def demand (S : Finset α) (f : α → β) (k : ℕ) : ℕ :=
  S.card - (k-1)*(S.image f).card

/-- Retain the actual excess instead of paying a fixed factor at each scale. -/
theorem demand_le_heavy {T S : Finset α} (f : α→β) (k : ℕ) (hS : S⊆T) :
    demand S f k ≤ (heavy T f k).card := by
  classical
  let H := heavy T f k
  let L := S \ H
  have hL : L ⊆ S := sdiff_subset
  have hsmall : ∀ t∈L, fiberSize T f t ≤ k-1 := by
    intro t ht
    have htl := Finset.mem_sdiff.mp ht
    have hnt : ¬ k ≤ fiberSize T f t := by
      intro ht'
      apply htl.2
      exact Finset.mem_filter.mpr ⟨hS htl.1,ht'⟩
    omega
  have hcard : L.card ≤ (k-1)*(L.image f).card := by
    apply Finset.card_le_mul_card_image
    intro b hb
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
    have hh : (L.filter fun x => f x = f t) ⊆ (T.filter fun x => f x=f t) := by
      exact Finset.filter_subset_filter _ (hL.trans hS)
    exact (Finset.card_le_card hh).trans (hsmall t ht)
  have himg : (L.image f).card ≤ (S.image f).card :=
    Finset.card_le_card (Finset.image_subset_image hL)
  have hpay := hcard.trans (Nat.mul_le_mul_left (k-1) himg)
  have hall : S.card ≤ L.card+H.card :=
    (Finset.card_sdiff_add_card_inter S H).ge.trans
      (Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _)
  unfold demand
  change S.card - (k-1)*(S.image f).card ≤ H.card
  omega

/-- A one-time collision-energy budget controls arbitrary overlapping scale subsets.
The tariff is any certified cumulative threshold budget, not necessarily dyadic. -/
theorem weighted_scale_surplus {T : Finset α} (f : α→β)
    (I : Finset ℕ) (S : ℕ→Finset α) (k w : ℕ→ℕ) (B : ℕ)
    (hS : ∀ i∈I,S i⊆T)
    (hbudget : ∀ D : ℕ, (∑ i∈I, if k i ≤ D then w i else 0) ≤ B*D) :
    (∑ i∈I,w i*demand (S i) f (k i)) ≤ B*∑ t∈T,fiberSize T f t := by
  classical
  have h := Finset.sum_le_sum (fun i hi => Nat.mul_le_mul_left (w i)
    (demand_le_heavy f (k i) (hS i hi)))
  apply h.trans
  have he (i : ℕ) : w i * (heavy T f (k i)).card =
      ∑ t∈T, if k i ≤ fiberSize T f t then w i else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    rfl
  simp_rw [he]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ => hbudget (fiberSize T f t)

/-- The collision energy is exactly the count of ordered equal-signature pairs. -/
theorem collision_energy_eq_pairs (T : Finset α) (f : α→β) :
    (∑ t∈T,fiberSize T f t) =
      ((T ×ˢ T).filter fun p => f p.1=f p.2).card := by
  classical
  simp only [fiberSize,Finset.card_filter,Finset.sum_product]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by simp [eq_comm]

/-- Even one scale with an excessive demand rules out a bounded fiber hypothesis. -/
theorem surplus_excludes_uniform_cap {T S : Finset α} (f : α→β) (k : ℕ)
    (hS : S⊆T) (hd : 0<demand S f k) :
    ∃ t∈T,k≤fiberSize T f t := by
  have h := demand_le_heavy f k hS
  have hp : (heavy T f k).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hd h)
  obtain ⟨t,ht⟩ := hp
  exact ⟨t,(Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2⟩

/-- Exact integral threshold tariff: distinct thresholds can charge weight 1
at every positive level, with budget B=1. -/
theorem unit_tariff (I : Finset ℕ) (hI : ∀ i∈I,0 < i) (D : ℕ) :
    (∑ i∈I, if i ≤ D then 1 else 0) ≤ D := by
  classical
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  have hs : I.filter (fun i => i ≤ D) ⊆ Icc 1 D := by
    intro i hi
    obtain ⟨hmem,hle⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_Icc.mpr ⟨hI i hmem,hle⟩
  exact (Finset.card_le_card hs).trans (by simp)

theorem all_threshold_surplus {T : Finset α} (f : α→β)
    (I : Finset ℕ) (S : ℕ→Finset α) (hI : ∀ i∈I,0 < i) (hS : ∀ i∈I,S i⊆T) :
    (∑ i∈I,demand (S i) f i) ≤ ∑ t∈T,fiberSize T f t := by
  simpa using weighted_scale_surplus f I S id (fun _=>1) 1 hS (fun D=>by simpa using unit_tariff I hI D)

/-- Sharpness control: for a constant-signature population, charging the same
population at threshold 1 twice would spend 2N yet have only N² energy when N=1.
The overlap-budget premise cannot be deleted. -/
theorem repeated_threshold_falsifier :
    let T : Finset ℕ := {0}
    let f : ℕ→ℕ := fun _=>0
    (∑ _i∈range 2,demand T f 1) > ∑ t∈T,fiberSize T f t := by
  decide

/-- If a client has a certified global fiber cap, it immediately prices
every overlapping family of scale surpluses. -/
theorem capped_weighted_surplus {T : Finset α} (f : α→β)
    (I : Finset ℕ) (S : ℕ→Finset α) (k w : ℕ→ℕ) (B C : ℕ)
    (hS : ∀ i∈I,S i⊆T)
    (hbudget : ∀ D : ℕ, (∑ i∈I, if k i ≤ D then w i else 0) ≤ B*D)
    (hcap : ∀ t∈T,fiberSize T f t ≤ C) :
    (∑ i∈I,w i*demand (S i) f (k i)) ≤ B*(C*T.card) := by
  apply (weighted_scale_surplus f I S k w B hS hbudget).trans
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ _t∈T,C := Finset.sum_le_sum hcap
    _ = _ := by simp [mul_comm]

/-- A useful sharp zero-demand screen for a client with bounded signature load. -/
theorem high_threshold_zero_demand {T S : Finset α} (f : α→β) (k C : ℕ)
    (hS : S⊆T) (hcap : ∀ t∈T,fiberSize T f t ≤ C) (hk : C<k) :
    demand S f k = 0 := by
  by_contra hne
  obtain ⟨t,ht,hheavy⟩ := surplus_excludes_uniform_cap f k hS (Nat.pos_of_ne_zero hne)
  have h := hcap t ht
  omega

/-- Unit tariff is exact at a singleton, so its constant cannot be decreased. -/
theorem unit_tariff_sharp :
    let T : Finset ℕ := {0}
    let f : ℕ→ℕ := fun _=>0
    (∑ i∈({1}:Finset ℕ),demand T f i) = ∑ t∈T,fiberSize T f t := by
  decide

end Svyable.FiberTariff

#print axioms Svyable.FiberTariff.demand_le_heavy
#print axioms Svyable.FiberTariff.weighted_scale_surplus
#print axioms Svyable.FiberTariff.collision_energy_eq_pairs
#print axioms Svyable.FiberTariff.surplus_excludes_uniform_cap
#print axioms Svyable.FiberTariff.unit_tariff
#print axioms Svyable.FiberTariff.all_threshold_surplus
#print axioms Svyable.FiberTariff.repeated_threshold_falsifier

#print axioms Svyable.FiberTariff.capped_weighted_surplus
#print axioms Svyable.FiberTariff.high_threshold_zero_demand
#print axioms Svyable.FiberTariff.unit_tariff_sharp
