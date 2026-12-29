/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Exact native PP neighbor census and residual blank-neighbor count.
-/
import CycleNineM8T2OuterPP
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

theorem native_pp_neighbours_bound8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (u v : Nat)
    (hv : v∈C9Loss4.neighbours (T.numericOuterPP8 P) u) :
    v<C9EightTwo.P T.numericFrame8 := by
  rcases (C9Loss4.mem_neighbours_iff _ _ _).mp hv with h|h
  · exact (T.numericOuterPP8_guard F hD P h).2.1
  · exact (T.numericOuterPP8_guard F hD P h).1

theorem native_pp_neighbours8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (hP : univ.image P=T.L9s)
    (u : Fin (C9EightTwo.P T.numericFrame8)) :
    (C9Loss4.neighbours (T.numericOuterPP8 P) u.val).length=T.dL1 (P u) := by
  let L:=C9Loss4.neighbours (T.numericOuterPP8 P) u.val
  let lab:=fun v : Nat=>if hv : v<C9EightTwo.P T.numericFrame8 then P ⟨v,hv⟩ else T.C 0
  have hnodup : L.Nodup := neighbours_ordered_nodup8 _ (T.numericOuterPP8_nodup F hD P)
    (fun e he=>(T.numericOuterPP8_guard F hD P he).2.2) _
  have hset : L.toFinset.image lab=G.neighborFinset (P u)∩T.L9s := by
    ext z
    constructor
    · rintro hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      have hv' := T.native_pp_neighbours_bound8 F hD P u.val v (List.mem_toFinset.mp hv)
      let w : Fin (C9EightTwo.P T.numericFrame8) := ⟨v,hv'⟩
      have he : lab v=P w := by simp only [lab,dite_eq_left hv']
      rw [he]
      have ha := (T.numericOuterPP8_adj F hD P u w).mpr
        ((C9Loss4.mem_neighbours_iff _ _ _).mp (List.mem_toFinset.mp hv))
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha,by rw [←hP]; exact mem_image.mpr ⟨w,mem_univ _,rfl⟩⟩
    · intro hz
      obtain ⟨ha,hz⟩ := mem_inter.mp hz
      rw [←hP] at hz
      obtain ⟨v,_,rfl⟩ := mem_image.mp hz
      have h := (T.numericOuterPP8_adj F hD P u v).mp ((G.mem_neighborFinset _ _).mp ha)
      refine mem_image.mpr ⟨v.val,List.mem_toFinset.mpr ((C9Loss4.mem_neighbours_iff _ _ _).mpr h),?_⟩
      simp only [lab,dite_eq_left v.isLt]
  have himage : (L.toFinset.image lab).card=L.toFinset.card := by
    apply card_image_iff.mpr
    intro a ha b hb he
    have ha' := T.native_pp_neighbours_bound8 F hD P u.val a (List.mem_toFinset.mp ha)
    have hb' := T.native_pp_neighbours_bound8 F hD P u.val b (List.mem_toFinset.mp hb)
    simp only [lab,dite_eq_left ha',dite_eq_left hb'] at he
    exact congrArg Fin.val (P.injective he)
  rw [List.toFinset_card_of_nodup hnodup, hset] at himage
  exact himage.symm

theorem actual_pp_degree8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (hP : univ.image P=T.L9s)
    (hlabels : ∀ u,T.childLabels9 (P u)=toMask9 ((C9EightTwo.parents T.numericFrame8).getD u.val []))
    (u : Fin (C9EightTwo.P T.numericFrame8)) :
    (C9EightTwo.data T.numericFrame8).q.getD u.val 0+
      (C9Loss4.neighbours (T.numericOuterPP8 P) u.val).length+
        T.dZ1 (P u)=3 := by
  have hu : P u∈T.L9s := by rw [←hP]; exact mem_image.mpr ⟨u,mem_univ _,rfl⟩
  have hO := T.L_outer_R1 hu
  have h := T.active_degree_partition9 F.cubic F.girth (mem_sdiff.mp hO).1
  rw [T.outside_no_cycle9 hO,zero_add] at h
  change T.qR1 (P u)+T.dR1 (P u)=3 at h
  have hsplit := T.degLZ_R1 (P u)
  rw [T.actual_numeric_q8 F P hlabels u,T.native_pp_neighbours8 F hD P hP u]
  omega

theorem actual_pp_degree_all8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (hP : univ.image P=T.L9s)
    (hlabels : ∀ u,T.childLabels9 (P u)=toMask9 ((C9EightTwo.parents T.numericFrame8).getD u.val [])) :
    (List.range (C9EightTwo.P T.numericFrame8)).all (fun u=>
      decide ((C9EightTwo.data T.numericFrame8).q.getD u 0+
        (C9Loss4.neighbours (T.numericOuterPP8 P) u).length≤3))=true := by
  apply List.all_eq_true.mpr
  intro n hn
  let u : Fin (C9EightTwo.P T.numericFrame8) := ⟨n,List.mem_range.mp hn⟩
  have h := T.actual_pp_degree8 F hD P hP hlabels u
  exact decide_eq_true (by omega)

#print axioms native_pp_neighbours_bound8
#print axioms native_pp_neighbours8
#print axioms actual_pp_degree8
#print axioms actual_pp_degree_all8
end Cycle9Frame
end Erdos934Subcubic
