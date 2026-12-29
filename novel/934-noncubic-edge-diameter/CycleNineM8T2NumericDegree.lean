/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Exact list-neighbor degree transport for canonical m8 pair subsets.
Held proof candidate, independent of numeric frame enumeration. -/
import CycleNineM8T2NumericMasks
import C9Loss4CoreRows
namespace Erdos934Subcubic
open Finset SimpleGraph
namespace Cycle9Frame
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false

theorem neighbours_ordered_nodup8 (es : List C9Loss4.Edge)
    (hn : es.Nodup) (ho : ∀ e∈es,e.1<e.2) (u : Nat) :
    (C9Loss4.neighbours es u).Nodup := by
  induction es with
  | nil => simp [C9Loss4.neighbours]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have hab := ho (a,b) (by simp)
    have htail : ∀ e∈es,e.1<e.2 := fun e he=>ho e (by simp [he])
    have hn' := List.nodup_cons.mp hn
    have hrest := ih hn'.2 htail
    by_cases ha : a=u
    · subst u
      have hno : b∉C9Loss4.neighbours es a := by
        intro h
        rcases (C9Loss4.mem_neighbours_iff es a b).mp h with h|h
        · exact hn'.1 h
        · have hh := htail (b,a) h
          omega
      simpa [C9Loss4.neighbours, hno] using List.nodup_cons.mpr
        ⟨hno,hrest⟩
    · by_cases hb : b=u
      · subst u
        have hno : a∉C9Loss4.neighbours es b := by
          intro h
          rcases (C9Loss4.mem_neighbours_iff es b a).mp h with h|h
          · have hh := htail (b,a) h
            omega
          · exact hn'.1 h
        simpa [C9Loss4.neighbours,ha] using List.nodup_cons.mpr ⟨hno,hrest⟩
      · simpa [C9Loss4.neighbours,ha,hb] using hrest

theorem neighbours_pair_subset8 (es : List C9Loss4.Edge)
    (hsub : es.Sublist allPairs8) (u v : Nat)
    (hv : v∈C9Loss4.neighbours es u) : v<9 ∧ pairLabel8 v∈spokeReps9 {0} := by
  rcases (C9Loss4.mem_neighbours_iff es u v).mp hv with h|h
  · have hg := allPairs8_guard (u,v) (hsub.mem h)
    exact ⟨hg.2.1,hg.2.2.2.2⟩
  · have hg := allPairs8_guard (v,u) (hsub.mem h)
    exact ⟨hg.1,hg.2.2.2.1⟩

theorem raw_single_count8 : ∀ r : Fin 9,
    (C9EightTwo.raw [r.val]).length=(maskFiber9 {0} r).card := by decide +kernel

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

theorem numericDirect8_sublist : T.numericDirect8.Sublist allPairs8 := List.filter_sublist
theorem numericShared8_sublist : T.numericShared8.Sublist allPairs8 := List.filter_sublist
theorem numericDirect8_degree (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    {r : Fin 9} (hr : r∈spokeReps9 {0}) :
    (C9Loss4.neighbours T.numericDirect8 r.val).length=degIn G T.X9s (T.X r) := by
  let es := T.numericDirect8
  let L := C9Loss4.neighbours es r.val
  have hsub := T.numericDirect8_sublist
  have hnodup : L.Nodup := neighbours_ordered_nodup8 es
    (allPairs8_nodup.filter _) (fun e he=>(allPairs8_guard e (hsub.mem he)).2.2.1) r.val
  have hset : L.toFinset.image pairLabel8 =
      ((spokeReps9 {0}).filter fun s=>G.Adj (T.X r) (T.X s)) := by
    ext s
    constructor
    · intro hs
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
      have hv' := List.mem_toFinset.mp hv
      have hbound := neighbours_pair_subset8 es hsub r.val v hv'
      let z : Fin 9 := ⟨v,hbound.1⟩
      have hz : pairLabel8 v=z := by apply Fin.ext; exact Nat.mod_eq_of_lt hbound.1
      rw [hz]
      refine mem_filter.mpr ⟨hz ▸ hbound.2,?_⟩
      apply (T.numericDirect8_adj hr (hz ▸ hbound.2)).mpr
      exact (C9Loss4.mem_neighbours_iff es r.val v).mp hv'
    · intro hs
      obtain ⟨hs,hadj⟩ := mem_filter.mp hs
      have h := (T.numericDirect8_adj hr hs).mp hadj
      exact mem_image.mpr ⟨s.val,List.mem_toFinset.mpr
        ((C9Loss4.mem_neighbours_iff es r.val s.val).mpr h),pairLabel8_val s⟩
  have himage : (L.toFinset.image pairLabel8).card=L.toFinset.card := by
    apply card_image_iff.mpr
    intro a ha b hb he
    have ha' := (neighbours_pair_subset8 es hsub r.val a (List.mem_toFinset.mp ha)).1
    have hb' := (neighbours_pair_subset8 es hsub r.val b (List.mem_toFinset.mp hb)).1
    have hv := congrArg Fin.val he
    simpa [pairLabel8,Nat.mod_eq_of_lt ha',Nat.mod_eq_of_lt hb'] using hv
  have hcard : (L.toFinset.image pairLabel8).card=L.length := by
    rw [himage,List.toFinset_card_of_nodup hnodup]
  have hr' : r∈spokeReps9 T.DoubleSet := by rw [hD]; exact hr
  have hdeg := F.direct_degree8 hr'
  rw [hD] at hdeg
  rw [hset,←hdeg] at hcard
  exact hcard.symm


theorem numericShared8_degree (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    {r : Fin 9} (_hr : r∈spokeReps9 {0}) :
    (C9Loss4.neighbours T.numericShared8 r.val).length=
      (T.multiMasks9.filter fun L=>r∈L).card := by
  let es := T.numericShared8
  let L := C9Loss4.neighbours es r.val
  let encode := fun v : Nat=>({r,pairLabel8 v}:Finset (Fin 9))
  have hsub := T.numericShared8_sublist
  have hnodup : L.Nodup := neighbours_ordered_nodup8 es
    (allPairs8_nodup.filter _) (fun e he=>(allPairs8_guard e (hsub.mem he)).2.2.1) r.val
  have hset : L.toFinset.image encode = T.multiMasks9.filter (fun M=>r∈M) := by
    ext M
    constructor
    · intro hM
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hM
      have hv' := List.mem_toFinset.mp hv
      have hbound := neighbours_pair_subset8 es hsub r.val v hv'
      let z : Fin 9 := ⟨v,hbound.1⟩
      have hz : pairLabel8 v=z := by apply Fin.ext; exact Nat.mod_eq_of_lt hbound.1
      have hmem : ({r,z}:Finset (Fin 9))∈T.multiMasks9 := by
        rcases (C9Loss4.mem_neighbours_iff es r.val v).mp hv' with h|h
        · have hm := of_decide_eq_true (List.mem_filter.mp h).2
          exact (pairMask8_vals r z) ▸ hm
        · have hm := of_decide_eq_true (List.mem_filter.mp h).2
          rw [pairMask8_vals z r] at hm
          have hs := pair_comm8 z r
          rw [hs] at hm
          exact hm
      exact mem_filter.mpr ⟨by simpa [encode,hz] using hmem,by simp [encode]⟩
    · intro hM
      obtain ⟨hm,hrM⟩ := mem_filter.mp hM
      rw [←T.numericShared8_image F hD] at hm
      obtain ⟨e,he,rfl⟩ := mem_image.mp hm
      have he' := List.mem_toFinset.mp he
      have hg := allPairs8_guard e (hsub.mem he')
      let a : Fin 9 := ⟨e.1,hg.1⟩
      let b : Fin 9 := ⟨e.2,hg.2.1⟩
      change r∈pairMask8 (a.val,b.val) at hrM
      rw [pairMask8_vals,mem_insert,mem_singleton] at hrM
      rcases hrM with h|h
      · have hev : b.val∈L := (C9Loss4.mem_neighbours_iff es r.val b.val).mpr
          (Or.inl (by simpa [h] using he'))
        refine mem_image.mpr ⟨b.val,List.mem_toFinset.mpr hev,?_⟩
        change ({r,pairLabel8 b.val}:Finset (Fin 9))=pairMask8 (a.val,b.val)
        rw [pairLabel8_val,pairMask8_vals,h]
      · have hev : a.val∈L := (C9Loss4.mem_neighbours_iff es r.val a.val).mpr
          (Or.inr (by simpa [h] using he'))
        refine mem_image.mpr ⟨a.val,List.mem_toFinset.mpr hev,?_⟩
        change ({r,pairLabel8 a.val}:Finset (Fin 9))=pairMask8 (a.val,b.val)
        rw [pairLabel8_val,pairMask8_vals,h]
        exact pair_comm8 _ _
  have himage : (L.toFinset.image encode).card=L.toFinset.card := by
    apply card_image_iff.mpr
    intro a ha b hb he
    have ha' := (neighbours_pair_subset8 es hsub r.val a (List.mem_toFinset.mp ha)).1
    have hb' := (neighbours_pair_subset8 es hsub r.val b (List.mem_toFinset.mp hb)).1
    have hEq : pairLabel8 a=pairLabel8 b := by
      have hfin : ∀ r a b : Fin 9,({r,a}:Finset (Fin 9))={r,b}→a=b := by decide +kernel
      exact hfin r _ _ he
    have hv := congrArg Fin.val hEq
    simpa [pairLabel8,Nat.mod_eq_of_lt ha',Nat.mod_eq_of_lt hb'] using hv
  rw [hset,List.toFinset_card_of_nodup hnodup] at himage
  exact himage.symm


theorem numeric_spoke_capacity8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    {r : Fin 9} (hr : r∈spokeReps9 {0}) :
    (C9Loss4.neighbours T.numericDirect8 r.val).length+
      (C9Loss4.neighbours T.numericShared8 r.val).length+
      (C9EightTwo.raw [r.val]).length≤3 := by
  rw [T.numericDirect8_degree F hD hr,T.numericShared8_degree F hD hr,raw_single_count8]
  have hr' : r∈spokeReps9 T.DoubleSet := by rw [hD]; exact hr
  have hslot := T.singleton_label_slot9 F.cubic F.girth hr'
  have hp := T.spoke_degree_partition9 F.cubic F.girth (T.X9s_mem r)
  have hfiber := T.rawFiber9_card F.cubic F.girth (T.X9s_mem r)
  rw [T.maskFiber_actual9 F.cubic F.girth hr',hD] at hfiber
  change (T.singletonChildren9 r).card+_ = degIn G T.O9s (T.X r) at hslot
  omega

theorem numeric_spoke_capacity_all8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0}) :
    C9EightTwo.reps.all (fun u=>decide ((C9Loss4.neighbours T.numericDirect8 u).length+
      (C9Loss4.neighbours T.numericShared8 u).length+(C9EightTwo.raw [u]).length≤3))=true := by
  apply List.all_eq_true.mpr
  intro u hu
  have hbound : ∀ u∈C9EightTwo.reps,u<9 := by
    intro u hu
    simp [C9EightTwo.reps] at hu
    omega
  let r : Fin 9 := ⟨u,hbound u hu⟩
  have hr : r∈spokeReps9 {0} := (rep_list8 r).mp hu
  exact decide_eq_true (T.numeric_spoke_capacity8 F hD hr)

#print axioms numeric_spoke_capacity_all8
#print axioms numericShared8_degree
#print axioms neighbours_ordered_nodup8
#print axioms neighbours_pair_subset8
#print axioms raw_single_count8
#print axioms numericDirect8_degree
end Cycle9Frame
end Erdos934Subcubic
