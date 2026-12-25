/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleFiveTokens

namespace Erdos934Subcubic.CycleFiveWiring
open Finset
set_option maxHeartbeats 30000000
set_option maxRecDepth 10000

/-- The three matchings of the four star indices, written as
permutations. This is coordinate naming, not an automorphism of
the original graph. -/
def partner (k : Fin 3) (s : Fin 4) : Fin 4 :=
  if k=0 then (if s.val%2=0 then s+1 else s-1)
  else if k=1 then s+2 else 3-s

theorem partner_involution : ∀ k s,partner k (partner k s)=s := by decide +kernel
theorem partner_ne : ∀ k s,partner k s≠s := by decide +kernel
theorem partner_exhaustive :
    ∀ s t : Fin 4,s≠t→∃! k : Fin 3,partner k s=t := by decide +kernel

/-- The number of branch labels carried by a matching. -/
def count (m : Fin 5→Fin 3) (k : Fin 3) : ℕ :=
  (univ.filter fun i=>m i=k).card

/-- Every pair of stars is bridged. -/
def Cover (m : Fin 5→Fin 3) : Prop := ∀ k : Fin 3,0<count m k

/-- A singleton bridge must use a center port. -/
def Singleton (m : Fin 5→Fin 3) (c : Fin 4→Fin 5) : Prop :=
  ∀ i : Fin 5,count m (m i)=1 → ∀ s : Fin 4,c s=i ∨ c (partner (m i) s)=i

/-- The two bad opposite-leaf labels force a center at distance
two at their remote endpoint. -/
def BadPair (m : Fin 5→Fin 3) (c : Fin 4→Fin 5) : Prop :=
  ∀ s : Fin 4,∀ j : Fin 5,j=1 ∨ j=4 →
    c (partner (m (c s+j)) s)=c s+2 ∨
    c (partner (m (c s+j)) s)=c s+3

instance (m : Fin 5→Fin 3) : Decidable (Cover m) := by unfold Cover; infer_instance
instance (m : Fin 5→Fin 3) (c : Fin 4→Fin 5) : Decidable (Singleton m c) := by
  unfold Singleton; infer_instance
instance (m : Fin 5→Fin 3) (c : Fin 4→Fin 5) : Decidable (BadPair m c) := by
  unfold BadPair; infer_instance

/-- The actual scalar terminal obstruction, independently kernel
checked over five matching labels and four center labels. It does
not by itself establish the graph-to-star transport. -/
theorem no_four_star_wiring :
    ∀ m : Fin 5→Fin 3,∀ c : Fin 4→Fin 5,
      Cover m → Singleton m c → BadPair m c → False := by
  decide +kernel

/-- Mutation controls: singleton and bad-pair clauses are genuine
constraints, not definitions that make Cover false. -/
theorem cover_singleton_example :
    Cover (fun i : Fin 5=>if i=0 then 0 else if i=1 ∨ i=2 then 1 else 2) ∧
    Singleton (fun i : Fin 5=>if i=0 then 0 else if i=1 ∨ i=2 then 1 else 2) (fun _ : Fin 4=>0) ∧
    ¬BadPair (fun i : Fin 5=>if i=0 then 0 else if i=1 ∨ i=2 then 1 else 2) (fun _ : Fin 4=>0) := by
  decide +kernel

/-- Dropping the singleton-center clause admits an explicit scalar wiring. -/
theorem singleton_necessary :
    let m : Fin 5→Fin 3 := fun i=>if i=0 then 2 else if i=1 then 1 else 0
    let c : Fin 4→Fin 5 := fun s=>if s=0 ∨ s=3 then 0 else 2
    Cover m ∧ ¬Singleton m c ∧ BadPair m c := by decide +kernel

/-- Dropping bridge coverage admits a scalar wiring even with both
remaining conditions. -/
theorem cover_necessary :
    let m : Fin 5→Fin 3 := fun _=>0
    let c : Fin 4→Fin 5 := fun s=>if s.val%2=0 then 2 else 0
    ¬Cover m ∧ Singleton m c ∧ BadPair m c := by decide +kernel

#print axioms partner_involution
#print axioms partner_exhaustive
#print axioms no_four_star_wiring
#print axioms cover_singleton_example
#print axioms singleton_necessary
#print axioms cover_necessary
end Erdos934Subcubic.CycleFiveWiring
