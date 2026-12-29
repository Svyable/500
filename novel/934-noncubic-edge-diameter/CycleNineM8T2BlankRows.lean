/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Native positive-neighbor rows at blank outer vertices, including exact row size
and absence of common other neighbors at two distinct blanks.
-/
import CycleNineM8T2PPDegree
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

def nativeBlankRow8 (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (z : V) : List Nat :=
  (List.range (C9EightTwo.P T.numericFrame8)).filter fun j=>
    if hj : j<C9EightTwo.P T.numericFrame8 then decide (G.Adj z (P ⟨j,hj⟩)) else false

theorem nativeBlankRow8_mem (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (z : V)
    (j : Fin (C9EightTwo.P T.numericFrame8)) :
    j.val∈T.nativeBlankRow8 P z ↔ G.Adj z (P j) := by
  simp [nativeBlankRow8,j.isLt]

theorem nativeBlankRow8_bound (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (z : V)
    {j : Nat} (hj : j∈T.nativeBlankRow8 P z) : j<C9EightTwo.P T.numericFrame8 :=
  List.mem_range.mp (List.mem_filter.mp hj).1

theorem nativeBlankRow8_card (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (hP : univ.image P=T.L9s)
    (z : V) : (T.nativeBlankRow8 P z).length=T.dL1 z := by
  let L := T.nativeBlankRow8 P z
  let lab := fun v : Nat=>if hv : v<C9EightTwo.P T.numericFrame8 then P ⟨v,hv⟩ else T.C 0
  have hn : L.Nodup := List.nodup_range.filter _
  have hset : L.toFinset.image lab=G.neighborFinset z∩T.L9s := by
    ext y
    constructor
    · intro hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      have hv' := T.nativeBlankRow8_bound P z (List.mem_toFinset.mp hv)
      let w : Fin (C9EightTwo.P T.numericFrame8) := ⟨v,hv'⟩
      have he : lab v=P w := by simp only [lab,dite_eq_left hv']
      rw [he]
      have ha := (T.nativeBlankRow8_mem P z w).mp (List.mem_toFinset.mp hv)
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha,by rw [←hP]; exact mem_image.mpr ⟨w,mem_univ _,rfl⟩⟩
    · intro hy
      obtain ⟨ha,hL⟩ := mem_inter.mp hy
      rw [←hP] at hL
      obtain ⟨w,_,rfl⟩ := mem_image.mp hL
      refine mem_image.mpr ⟨w.val,List.mem_toFinset.mpr ((T.nativeBlankRow8_mem P z w).mpr
        ((G.mem_neighborFinset _ _).mp ha)),?_⟩
      simp only [lab,dite_eq_left w.isLt]
  have himage : (L.toFinset.image lab).card=L.toFinset.card := by
    apply card_image_iff.mpr
    intro a ha b hb he
    have ha' := T.nativeBlankRow8_bound P z (List.mem_toFinset.mp ha)
    have hb' := T.nativeBlankRow8_bound P z (List.mem_toFinset.mp hb)
    simp only [lab,dite_eq_left ha',dite_eq_left hb'] at he
    exact congrArg Fin.val (P.injective he)
  rw [List.toFinset_card_of_nodup hn,hset] at himage
  exact himage.symm

theorem nativeBlankRow8_size (F : EightSpokeTwoContext T) (P : Fin (C9EightTwo.P T.numericFrame8)↪V)
    (hP : univ.image P=T.L9s) {z : V} (hz : z∈T.Z9s) :
    (T.nativeBlankRow8 P z).length≤3 := by
  have hO := T.Z_outer_R1 hz
  have h := T.active_degree_partition9 F.cubic F.girth (mem_sdiff.mp hO).1
  rw [T.outside_no_cycle9 hO,zero_add] at h
  change T.qR1 z+T.dR1 z=3 at h
  have hsplit := T.degLZ_R1 z
  rw [T.nativeBlankRow8_card P hP]
  omega

theorem nativeBlankRow8_rem_pos (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (hP : univ.image P=T.L9s)
    (hlabels : ∀ u,T.childLabels9 (P u)=toMask9 ((C9EightTwo.parents T.numericFrame8).getD u.val []))
    {z : V} (hz : z∈T.Z9s) {u : Fin (C9EightTwo.P T.numericFrame8)}
    (hu : u.val∈T.nativeBlankRow8 P z) :
    0<3-(C9EightTwo.data T.numericFrame8).q.getD u.val 0-
      (C9Loss4.neighbours (T.numericOuterPP8 P) u.val).length := by
  have hadj := ((T.nativeBlankRow8_mem P z u).mp hu).symm
  have hdZ : 0<T.dZ1 (P u) := by
    change 0<(G.neighborFinset (P u)∩T.Z9s).card
    exact card_pos.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj,hz⟩⟩
  have h := T.actual_pp_degree8 F hD P hP hlabels u
  omega

#print axioms nativeBlankRow8_mem
#print axioms nativeBlankRow8_bound
#print axioms nativeBlankRow8_card
#print axioms nativeBlankRow8_size
#print axioms nativeBlankRow8_rem_pos
end Cycle9Frame
end Erdos934Subcubic
