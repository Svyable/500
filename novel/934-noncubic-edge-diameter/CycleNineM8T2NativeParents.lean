/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Native ordering of actual positive vertices by canonical numeric parent list.
Held source candidate; full frame-good and exclusion remain open.
-/
import CycleNineM8T2NumericDegree
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame

theorem reps_mask_explicit8 :
    spokeReps9 ({0}:Finset (Fin 9))={0,1,2,3,5,6,7,8} := by decide +kernel

theorem count_nodup_if_mem8 {A : Type*} [DecidableEq A] (xs : List A) (a : A)
    (hn : xs.Nodup) : xs.count a = if a∈xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := List.nodup_cons.mp hn
    by_cases he : x=a
    · subst x
      simp [h.1,ih h.2]
    · simp [he,Ne.symm he,ih h.2]

theorem count_replicate_eq8 (A M : Finset (Fin 9)) (n : Nat) :
    (List.replicate n A).count M=if M=A then n else 0 := by
  by_cases h : M=A
  · subst M
    simp
  · induction n with
    | zero => simp [h]
    | succ n ih => simp [List.replicate_succ,h,Ne.symm h,ih]

theorem pairMap_nodup8 (es : List C9Loss4.Edge) (hs : es.Sublist allPairs8) :
    (es.map pairMask8).Nodup := by
  have hnodup := hs.nodup allPairs8_nodup
  induction es with
  | nil => simp
  | cons e es ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih (List.sublist_cons_self _ _ |>.trans hs) (List.nodup_cons.mp hnodup).2⟩
    intro he
    obtain ⟨f,hf,hEq⟩ := List.mem_map.mp he
    have hEF := pairMask8_injective (hs.mem (by simp)) (hs.mem (by simp [hf])) hEq.symm
    exact (List.nodup_cons.mp hnodup).1 (hEF.symm ▸ hf)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

theorem numericShared8_indicator (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (M : Finset (Fin 9)) :
    (T.numericShared8.map pairMask8).count M=if M∈T.multiMasks9 then 1 else 0 := by
  rw [count_nodup_if_mem8 _ _ (pairMap_nodup8 _ T.numericShared8_sublist)]
  have hmem : M∈T.numericShared8.map pairMask8 ↔ M∈T.multiMasks9 := by
    rw [←T.numericShared8_image F hD]
    simp
  by_cases h : M∈T.multiMasks9
  · simp only [if_pos h,if_pos (hmem.mpr h)]
  · simp only [if_neg h,if_neg (fun hm=>h (hmem.mp hm))]

def singleSlot8 (f : C9EightTwo.Frame) (u : Nat) : Nat :=
    3-(C9EightTwo.raw [u]).length-(C9Loss4.neighbours f.direct u).length-
      (C9Loss4.neighbours f.shared u).length

theorem numeric_singleSlot8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    {r : Fin 9} (hr : r∈spokeReps9 {0}) :
    singleSlot8 T.numericFrame8 r.val=(T.singletonChildren9 r).card := by
  have hr' : r∈spokeReps9 T.DoubleSet := by rw [hD]; exact hr
  rw [F.native_single_slot8 hr',hD]
  change 3-(C9EightTwo.raw [r.val]).length-(C9Loss4.neighbours T.numericDirect8 r.val).length-
    (C9Loss4.neighbours T.numericShared8 r.val).length=_
  rw [raw_single_count8,T.numericDirect8_degree F hD hr,T.numericShared8_degree F hD hr]

theorem numericParents_count8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (M : Finset (Fin 9)) :
    ((C9EightTwo.parents T.numericFrame8).map toMask9).count M=
      (if M∈T.multiMasks9 then 1 else 0)+
        ∑ r∈spokeReps9 T.DoubleSet,if M={r} then
          3-(maskFiber9 T.DoubleSet r).card-degIn G T.X9s (T.X r)-
            (T.multiMasks9.filter fun L=>r∈L).card else 0 := by
  have hlabels : (C9EightTwo.parents T.numericFrame8).map toMask9 =
      T.numericShared8.map pairMask8 ++
      C9EightTwo.reps.flatMap (fun u=>List.replicate (singleSlot8 T.numericFrame8 u)
        ({pairLabel8 u}:Finset (Fin 9))) := by
    simp [C9EightTwo.parents,numericFrame8,singleSlot8,List.map_flatMap,List.map_replicate,
      List.map_map,pairMask8,toMask9,pairLabel8]
  rw [hlabels,List.count_append,T.numericShared8_indicator F hD]
  congr 1
  have hsum : ∀ r∈spokeReps9 ({0}:Finset (Fin 9)),
      singleSlot8 T.numericFrame8 r.val=
        3-(maskFiber9 {0} r).card-degIn G T.X9s (T.X r)-
          (T.multiMasks9.filter fun L=>r∈L).card := by
    intro r hr
    rw [T.numeric_singleSlot8 F hD hr]
    have h := F.native_single_slot8 (hD.symm ▸ hr)
    rw [hD] at h
    exact h
  rw [hD]
  rw [←sum_congr rfl (fun r hr=>congrArg (fun n=>if M={r} then n else 0) (hsum r hr))]
  rw [reps_mask_explicit8]
  simp [C9EightTwo.reps,List.count_append,count_replicate_eq8,pairLabel8,-List.count_replicate]

/-- An actual ordered positive list realizes every numeric parent slot,
not merely its number of distinct masks. -/
theorem actual_numeric_parent_order8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0}) :
    ∃ xs : List V,
      xs.length+T.twoParent8.card=11 ∧ xs.Nodup ∧ xs.toFinset=T.L9s ∧
      xs.map T.childLabels9=(C9EightTwo.parents T.numericFrame8).map toMask9 :=
  F.native_positive_order8 _ (T.numericParents_count8 F hD)

#print axioms numericShared8_indicator
#print axioms numeric_singleSlot8
#print axioms numericParents_count8
#print axioms actual_numeric_parent_order8
end Cycle9Frame
end Erdos934Subcubic
