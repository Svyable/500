/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleNineR1Profiles

/-! Finite enumeration of the two-singleton-parent residual masks.
This is a conditional finite table, not an assertion that an actual
graph satisfies the tariff hypothesis or that an outer completion is impossible.
-/
namespace Erdos934Subcubic.Cycle9Frame
open Finset
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def maskFiber9 (D : Finset (Fin 9)) (r : Fin 9) : Finset (Fin 9) :=
  univ.filter fun i => spokeRep9 D i = r

def maskUse9 (r a b : Fin 9) : ℕ :=
  if r = a ∨ r = b then 1 else 0

def maskLabelPrice9 (i : Fin 9) (L : Finset (Fin 9)) : ℕ :=
  (if (L ∩ {i-1,i,i+1,i+2}).Nonempty then 1 else 0) +
  (if (L ∩ {i,i+1}).Nonempty then 2 else 0)

/-- Two q=2 children have outer degree one; each residual singleton
child has outer degree two. Empty labels contribute zero. -/
def maskFrameTariff9 (D : Finset (Fin 9)) (a b c d i : Fin 9) : ℕ :=
  maskLabelPrice9 i (rawPair9 D a b) + maskLabelPrice9 i (rawPair9 D c d) +
  ∑ r ∈ spokeReps9 D, 2 * (3 - (maskFiber9 D r).card -
      maskUse9 r a b - maskUse9 r c d) * maskLabelPrice9 i (maskFiber9 D r)

def maskPairCode9 (a b : Fin 9) : ℕ := 10*(min a b).val+(max a b).val

def maskFrameCode9 (a b c d : Fin 9) : ℕ × ℕ :=
  (min (maskPairCode9 a b) (maskPairCode9 c d),
   max (maskPairCode9 a b) (maskPairCode9 c d))

def maskPays9 (D : Finset (Fin 9)) (a b c d i j : Fin 9) : Prop :=
  PairPays9 D a b i j ∨ PairPays9 D c d i j

instance (D : Finset (Fin 9)) (a b c d i j : Fin 9) :
    Decidable (maskPays9 D a b c d i j) := by
  unfold maskPays9
  infer_instance

/-- These six specific demands are already certified by R1Profiles.
There is no need to recompute the full bare-core distance table. -/
def maskKnownDemands9 (D : Finset (Fin 9)) (a b c d : Fin 9) : Prop :=
  (D = {0,1} → maskPays9 D a b c d 6 2 ∧
    maskPays9 D a b c d 7 3 ∧ maskPays9 D a b c d 2 7) ∧
  (D = {0,2} → maskPays9 D a b c d 7 3) ∧
  (D = {0,3} → maskPays9 D a b c d 5 1 ∧ maskPays9 D a b c d 1 6)

instance (D : Finset (Fin 9)) (a b c d : Fin 9) :
    Decidable (maskKnownDemands9 D a b c d) := by
  unfold maskKnownDemands9
  infer_instance

/-- Parent pairs both consist of singleton spokes; a pair cannot
use adjacent cycle labels, since that would form a five-cycle. -/
def maskFrameOK9 (D : Finset (Fin 9)) (a b c d : Fin 9) : Prop :=
  a ∈ SingletonAlphabet9 D ∧ b ∈ SingletonAlphabet9 D ∧
  c ∈ SingletonAlphabet9 D ∧ d ∈ SingletonAlphabet9 D ∧
  a ≠ b ∧ c ≠ d ∧ a+1 ≠ b ∧ b+1 ≠ a ∧ c+1 ≠ d ∧ d+1 ≠ c ∧
  maskPairCode9 a b ≠ maskPairCode9 c d ∧
  maskKnownDemands9 D a b c d ∧
  ∀ i : Fin 9, 18 ≤ maskFrameTariff9 D a b c d i

instance (D : Finset (Fin 9)) (a b c d : Fin 9) :
    Decidable (maskFrameOK9 D a b c d) := by
  unfold maskFrameOK9
  infer_instance

def maskTable9 (D : Finset (Fin 9)) : List (ℕ × ℕ) :=
  if D = {0,1} then [(26,37),(27,37),(27,38)] else
  if D = {0,2} then [(15,37),(15,38),(17,37),(17,38),
    (18,37),(18,38),(37,38),(37,57),(37,58),(38,57),(38,58)] else
  if D = {0,3} then [(15,16),(15,26),(16,18),(16,26),(16,28),(16,58),(16,68)] else []

theorem mask_table01 : ∀ a b c d : Fin 9,
    maskFrameOK9 {0,1} a b c d →
    maskFrameCode9 a b c d ∈ maskTable9 {0,1} := by decide +kernel

theorem mask_table02 : ∀ a b c d : Fin 9,
    maskFrameOK9 {0,2} a b c d →
    maskFrameCode9 a b c d ∈ maskTable9 {0,2} := by decide +kernel

theorem mask_table03 : ∀ a b c d : Fin 9,
    maskFrameOK9 {0,3} a b c d →
    maskFrameCode9 a b c d ∈ maskTable9 {0,3} := by decide +kernel

theorem mask_table_cover9 (D : Finset (Fin 9))
    (hD : D={0,1} ∨ D={0,2} ∨ D={0,3}) (a b c d : Fin 9)
    (h : maskFrameOK9 D a b c d) :
    maskFrameCode9 a b c d ∈ maskTable9 D := by
  rcases hD with rfl|rfl|rfl
  · exact mask_table01 a b c d h
  · exact mask_table02 a b c d h
  · exact mask_table03 a b c d h

/-- The table is not empty by construction, and the tariff
is load-bearing on the D={0,2} mask 13/37. -/
theorem mask_table_controls9 :
    maskFrameOK9 {0,1} 2 6 3 7 ∧
    maskFrameOK9 {0,2} 1 5 3 7 ∧
    maskFrameOK9 {0,3} 1 6 2 8 ∧
    maskKnownDemands9 {0,2} 1 3 3 7 ∧
    maskFrameTariff9 {0,2} 1 3 3 7 2 = 16 ∧
    ¬ maskFrameOK9 {0,2} 1 3 3 7 := by decide +kernel

#print axioms mask_table01
#print axioms mask_table02
#print axioms mask_table03
#print axioms mask_table_cover9
#print axioms mask_table_controls9
end Erdos934Subcubic.Cycle9Frame
