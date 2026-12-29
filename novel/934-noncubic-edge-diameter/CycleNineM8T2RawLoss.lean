/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual m8/t2 shared-child raw-label loss budget for numeric frameGood.
Held uncompiled candidate.
-/
import CycleNineM8T2NumericDegree
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame

def maskRawCount8 (M : Finset (Fin 9)) : Nat :=
    (univ.filter fun i=>spokeRep9 ({0}:Finset (Fin 9)) i∈M).card

theorem pair_raw_count8 : ∀ r s : Fin 9,
    (C9EightTwo.raw [r.val,s.val]).length=maskRawCount8 {r,s} := by decide +kernel

theorem list_sum_eq_finset8 {A : Type*} [DecidableEq A]
    (xs : List A) (hn : xs.Nodup) (f : A→Nat) :
    (xs.map f).sum=∑ x∈xs.toFinset,f x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,hn'⟩ := List.nodup_cons.mp hn
    rw [List.map_cons,List.sum_cons,ih hn',List.toFinset_cons,
      sum_insert (by simpa using ha)]

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

theorem shared_raw_loss8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0}) :
    (T.numericShared8.map fun e=>(C9EightTwo.raw [e.1,e.2]).length).sum≤4 := by
  classical
  let S := T.numericShared8.toFinset
  have hnodup : T.numericShared8.Nodup := allPairs8_nodup.filter _
  rw [list_sum_eq_finset8 _ hnodup]
  have hlocal : ∀ e∈S,(C9EightTwo.raw [e.1,e.2]).length=maskRawCount8 (pairMask8 e) := by
    intro e he
    have hg := allPairs8_guard e (T.numericShared8_sublist.mem (List.mem_toFinset.mp he))
    let a : Fin 9 := ⟨e.1,hg.1⟩
    let b : Fin 9 := ⟨e.2,hg.2.1⟩
    change (C9EightTwo.raw [a.val,b.val]).length=maskRawCount8 (pairMask8 (a.val,b.val))
    rw [pairMask8_vals,pair_raw_count8]
  change (∑ e∈S,(C9EightTwo.raw [e.1,e.2]).length)≤4
  rw [sum_congr rfl hlocal]
  have hsum : (∑ M∈S.image pairMask8,maskRawCount8 M)=
      ∑ e∈S,maskRawCount8 (pairMask8 e) := by
    rw [sum_image]
    intro e he f hf h
    exact pairMask8_injective (T.numericShared8_sublist.mem (List.mem_toFinset.mp he))
      (T.numericShared8_sublist.mem (List.mem_toFinset.mp hf)) h
  rw [←hsum]
  change (∑ M∈T.numericShared8.toFinset.image pairMask8,maskRawCount8 M)≤4
  rw [T.numericShared8_image F hD]
  have hchild : (∑ M∈T.multiMasks9,maskRawCount8 M)=
      ∑ z∈T.multiChildren9,maskRawCount8 (T.childLabels9 z) := by
    unfold multiMasks9
    rw [sum_image]
    intro z hz w hw he
    exact T.multi_label_injective9 F.cubic F.girth hz hw he
  rw [hchild]
  have hpoint : ∀ z∈T.multiChildren9,maskRawCount8 (T.childLabels9 z)=(T.qR1 z-1)*T.lR1 z := by
    intro z hz
    have hO : z∈T.O9s := (mem_filter.mp hz).1
    have hq := T.childLabels9_card_eq_q9 F.cubic F.girth z
    change (T.childLabels9 z).card=T.qR1 z at hq
    have hc : 2≤(T.childLabels9 z).card := (mem_filter.mp hz).2
    have hcap := F.qcap hO
    have hq2 : T.qR1 z=2 := by omega
    have hraw : T.directLabels9 z=univ.filter (fun i=>spokeRep9 ({0}:Finset (Fin 9)) i∈T.childLabels9 z) := by
      ext i
      rw [T.maskRaw_mem9 F.cubic F.girth z i,hD]
      simp
    rw [hq2,show (2:Nat)-1=1 by decide,one_mul]
    change (univ.filter fun i=>spokeRep9 ({0}:Finset (Fin 9)) i∈T.childLabels9 z).card=
      (T.directLabels9 z).card
    rw [hraw]
  rw [sum_congr rfl hpoint]
  have hsub : T.multiChildren9⊆T.O9s := filter_subset _ _
  have hle := sum_le_sum_of_subset_of_nonneg (f:= fun z=>(T.qR1 z-1)*T.lR1 z)
    hsub (fun _ _ _=>Nat.zero_le _)
  have hbudget := F.slack
  omega

#print axioms pair_raw_count8
#print axioms shared_raw_loss8
end Cycle9Frame
end Erdos934Subcubic
