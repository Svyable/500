/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Held concrete numeric core-coordinate transport candidate.
-/
import CycleNineR2FrameCensus
import C9Loss4CoreRows
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
namespace Cycle9Frame

def fin9Nat (i : Nat) : Fin 9 := ⟨i%9,Nat.mod_lt _ (by decide)⟩

/-- The finite checker and native mask definitions agree on the
representatives of every cycle label in each exact residual frame. -/
theorem frame_rep_data9 (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames) :
    (C9Loss4.labels f).length=7 ∧
    ((C9Loss4.labels f).map fin9Nat).Nodup ∧
    ((C9Loss4.labels f).map fin9Nat).toFinset=spokeReps9 (frameDouble9 f) ∧
    ∀ i : Fin 9,
      C9Loss4.indexOf (C9Loss4.labels f) (C9Loss4.rep f i.val)<7 ∧
      (C9Loss4.labels f).getD (C9Loss4.indexOf (C9Loss4.labels f) (C9Loss4.rep f i.val)) 0=
        C9Loss4.rep f i.val ∧
      fin9Nat (C9Loss4.rep f i.val)=spokeRep9 (frameDouble9 f) i := by
  simp only [C9Loss4.residualFrames,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals (subst f; decide +kernel)

/-- Each listed parent uses an actual representative coordinate;
its index in the seven-spoke list decodes to that same raw label. -/
theorem frame_child_data9 (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames) :
    (C9Loss4.parents f).length=10 ∧
    (∀ u : Fin 10,((C9Loss4.parents f).getD u.val []).all (fun p=>decide (
      p<9 ∧ C9Loss4.indexOf (C9Loss4.labels f) p<7 ∧
      (C9Loss4.labels f).getD (C9Loss4.indexOf (C9Loss4.labels f) p) 0=p))=true) := by
  simp only [C9Loss4.residualFrames,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals (subst f; decide +kernel)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

/-- Total numeric coordinate labels. Only indices 0 through 31
are used by the finite core and outer completion; values outside that
range are irrelevant and deliberately not asserted injective. -/
def nativeLab (f : C9Loss4.Frame) (P : Fin 10 ↪ V) (B : Fin 6 ↪ V) (n : Nat) : V :=
  if h : n<9 then T.C ⟨n,h⟩
  else if h : n<16 then T.X (fin9Nat ((C9Loss4.labels f).getD (n-9) 0))
  else if h : n<26 then P ⟨n-16,by omega⟩
  else if h : n<32 then B ⟨n-26,by omega⟩
  else T.C 0

theorem nativeLab_cycle (f : C9Loss4.Frame) (P : Fin 10 ↪ V) (B : Fin 6 ↪ V) (i : Fin 9) :
    T.nativeLab f P B i.val=T.C i := by
  rw [nativeLab,dite_eq_left i.isLt]

theorem nativeLab_spoke (f : C9Loss4.Frame) (P : Fin 10 ↪ V) (B : Fin 6 ↪ V)
    (j : Nat) (hj : j<7) :
    T.nativeLab f P B (9+j)=T.X (fin9Nat ((C9Loss4.labels f).getD j 0)) := by
  have h1 : ¬9+j<9 := by omega
  have h2 : 9+j<16 := by omega
  rw [nativeLab,dite_eq_right h1,dite_eq_left h2]
  rw [show 9+j-9=j by omega]

theorem nativeLab_positive (f : C9Loss4.Frame) (P : Fin 10 ↪ V) (B : Fin 6 ↪ V) (i : Fin 10) :
    T.nativeLab f P B (16+i.val)=P i := by
  have h1 : ¬16+i.val<9 := by omega
  have h2 : ¬16+i.val<16 := by omega
  have h3 : 16+i.val<26 := by have h := i.isLt; omega
  rw [nativeLab,dite_eq_right h1,dite_eq_right h2,dite_eq_left h3]
  congr 1
  apply Fin.ext
  change 16+i.val-16=i.val
  omega

theorem nativeLab_blank (f : C9Loss4.Frame) (P : Fin 10 ↪ V) (B : Fin 6 ↪ V) (i : Fin 6) :
    T.nativeLab f P B (26+i.val)=B i := by
  have h1 : ¬26+i.val<9 := by omega
  have h2 : ¬26+i.val<16 := by omega
  have h3 : ¬26+i.val<26 := by omega
  have h4 : 26+i.val<32 := by have h := i.isLt; omega
  rw [nativeLab,dite_eq_right h1,dite_eq_right h2,dite_eq_right h3,dite_eq_left h4]
  congr 1
  apply Fin.ext
  change 26+i.val-26=i.val
  omega

/-- The native cycle/spoke/child coordinate map respects every
enumerated core edge rather than assuming an external graph model.
The only positive-label premise is exact parent masks at each index. -/
theorem nativeCore_adjacency9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames)
    (hD : frameDouble9 f=T.DoubleSet) (P : Fin 10 ↪ V) (B : Fin 6 ↪ V)
    (hP : ∀ i : Fin 10,T.childLabels9 (P i)=toMask9 ((C9Loss4.parents f).getD i.val [])) :
    ∀ e∈C9Loss4.coreEdges f,G.Adj (T.nativeLab f P B e.1) (T.nativeLab f P B e.2) := by
  intro e he
  unfold C9Loss4.coreEdges at he
  simp only [List.mem_append,or_assoc] at he
  rcases he with h|h|h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have hi9 := List.mem_range.mp hi
    let u : Fin 9 := ⟨i,hi9⟩
    have hn : (u+1).val=(i+1)%9 := rfl
    change G.Adj (T.nativeLab f P B u.val) (T.nativeLab f P B (u+1).val)
    rw [T.nativeLab_cycle,T.nativeLab_cycle]
    exact T.cyc_next u
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    let u : Fin 9 := ⟨i,List.mem_range.mp hi⟩
    have hr := (frame_rep_data9 f hf).2.2.2 u
    rw [T.nativeLab_cycle f P B u,T.nativeLab_spoke f P B _ hr.1,hr.2.1,hr.2.2,hD]
    rw [T.actual_spoke_rep hc hg u]
    exact T.CX u
  · obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    let i : Fin 10 := ⟨u,List.mem_range.mp hu⟩
    have hdata := List.all_eq_true.mp ((frame_child_data9 f hf).2 i) r hr
    have hdata' := of_decide_eq_true hdata
    rw [T.nativeLab_positive f P B i,T.nativeLab_spoke f P B _ hdata'.2.1,hdata'.2.2]
    have hm : fin9Nat r∈T.childLabels9 (P i) := by
      rw [hP i]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩)
    exact (mem_filter.mp hm).2.symm

/-- Native core coordinates always lie in the actual cycle-plus-spoke
set. This is enough to exclude blank-child paths from prior core rows. -/
theorem nativeLab_core_member (f : C9Loss4.Frame) (P : Fin 10 ↪ V) (B : Fin 6 ↪ V)
    {n : Nat} (hn : n<16) : T.nativeLab f P B n∈T.CX9 := by
  by_cases h : n<9
  · rw [nativeLab,dite_eq_left h]
    exact T.C_mem_CX9 _
  · rw [nativeLab,dite_eq_right h,dite_eq_left hn]
    exact T.X_mem_CX9 _

theorem nativeLab_positive_member (f : C9Loss4.Frame) (P : Fin 10 ↪ V) (B : Fin 6 ↪ V)
    (hP : univ.image P=T.L9s) {n : Nat} (hn : 16≤n) (hn' : n<26) :
    T.nativeLab f P B n∈T.L9s := by
  let i : Fin 10 := ⟨n-16,by omega⟩
  have he : n=16+i.val := by change n=16+(n-16); omega
  rw [he,T.nativeLab_positive,←hP]
  exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem nativeLab_blank_member (f : C9Loss4.Frame) (P : Fin 10 ↪ V) (B : Fin 6 ↪ V)
    (hB : univ.image B=T.Z9s) {n : Nat} (hn : 26≤n) (hn' : n<32) :
    T.nativeLab f P B n∈T.Z9s := by
  let i : Fin 6 := ⟨n-26,by omega⟩
  have he : n=26+i.val := by change n=26+(n-26); omega
  rw [he,T.nativeLab_blank,←hB]
  exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

/-- An actual ordered native child list induces the required positive
embedding with exact finite parent-mask correspondence at every index. -/
theorem R2EdgeContext.actual_positive_embedding9 (F : T.R2EdgeContext)
    (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames)
    (hD : frameDouble9 f=T.DoubleSet) (hM : frameMasks9 f=T.multiMasks9) :
    ∃ P : Fin 10 ↪ V,(univ.image P)=T.L9s ∧
      ∀ i : Fin 10,T.childLabels9 (P i)=toMask9 ((C9Loss4.parents f).getD i.val []) := by
  obtain ⟨xs,hlen,hn,himg,hm⟩ := F.actual_positive_frame9 f hf hD hM
  obtain ⟨hlen',P,hP,horder⟩ := ordered_list_embedding_fixed T.L9s xs hn himg F.cards.2
  refine ⟨P,hP,?_⟩
  intro i
  have hx : i.val<xs.length := by have h := i.isLt; omega
  have hp : i.val<(C9Loss4.parents f).length := by rw [(frame_child_data9 f hf).1]; exact i.isLt
  have hget := congrArg (fun l : List (Finset (Fin 9))=>l.getD i.val ∅) hm
  rw [horder i]
  simpa [frameParents9,List.getD_eq_getElem?_getD,hx,hp] using hget

#print axioms nativeLab_core_member
#print axioms nativeLab_positive_member
#print axioms nativeLab_blank_member
#print axioms R2EdgeContext.actual_positive_embedding9

#print axioms frame_rep_data9
#print axioms frame_child_data9
#print axioms nativeLab_cycle
#print axioms nativeLab_spoke
#print axioms nativeLab_positive
#print axioms nativeLab_blank
#print axioms nativeCore_adjacency9
end Cycle9Frame
end Erdos934Subcubic
