/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Held integration candidate: actual positive-neighbor list correspondence.
-/
import CycleNineR2Coordinates
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Native positive-neighbor lists are produced by filtering ordered
numeric coordinates, preserving exact membership, order, and multiplicity. -/
def nativeNbrPred {n : ℕ} (e : Fin n ↪ V) (z : V) (i : ℕ) : Bool :=
  if h : i<n then decide (G.Adj z (e ⟨i,h⟩)) else false

def nativeNbrList {n : ℕ} (e : Fin n ↪ V) (z : V) : List ℕ :=
  (List.range n).filter (nativeNbrPred (G:=G) e z)

theorem nativeNbrList_mem {n : ℕ} (e : Fin n ↪ V) (z : V) (i : ℕ) :
    i∈nativeNbrList (G:=G) e z ↔ ∃ hi : i<n,G.Adj z (e ⟨i,hi⟩) := by
  unfold nativeNbrList
  simp only [List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨hi,hp⟩
    exact ⟨hi,of_decide_eq_true (by simpa [nativeNbrPred,hi] using hp)⟩
  · rintro ⟨hi,hp⟩
    exact ⟨hi,by simp [nativeNbrPred,hi,hp]⟩

theorem nativeNbrList_nodup {n : ℕ} (e : Fin n ↪ V) (z : V) :
    (nativeNbrList (G:=G) e z).Nodup :=
  List.nodup_range.filter _

theorem nativeNbrList_length {n : ℕ} (e : Fin n ↪ V) (z : V) :
    (nativeNbrList (G:=G) e z).length=degIn G (univ.image e) z := by
  classical
  let S := (nativeNbrList (G:=G) e z).toFinset
  have hin : ∀ i∈S,i<n := by
    intro i hi
    exact ((nativeNbrList_mem (G:=G) e z i).mp (List.mem_toFinset.mp hi)).choose
  let f : {i // i∈S}→V := fun i=>e ⟨i.val,hin i.val i.property⟩
  have him : S.attach.image f=G.neighborFinset z∩univ.image e := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have hg := ((nativeNbrList_mem (G:=G) e z i.val).mp (List.mem_toFinset.mp i.property)).choose_spec
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hg,
        mem_image.mpr ⟨⟨i.val,hin i.val i.property⟩,mem_univ _,rfl⟩⟩
    · intro hx
      obtain ⟨he,hm⟩ := mem_inter.mp hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hm
      have hi : i.val∈S := List.mem_toFinset.mpr ((nativeNbrList_mem (G:=G) e z i.val).mpr
        ⟨i.isLt,(G.mem_neighborFinset _ _).mp he⟩)
      exact mem_image.mpr ⟨⟨i.val,hi⟩,mem_attach _ _,rfl⟩
  have hcard : (S.attach.image f).card=S.attach.card := by
    apply card_image_iff.mpr
    intro i hi j hj hh
    change e ⟨i.val,_⟩=e ⟨j.val,_⟩ at hh
    exact Subtype.ext (congrArg Fin.val (e.injective hh))
  rw [him,card_attach] at hcard
  change degIn G (univ.image e) z=S.card at hcard
  rw [hcard]
  exact (List.toFinset_card_of_nodup (nativeNbrList_nodup (G:=G) e z)).symm

/-- Any predicate that contains all chosen coordinates gives a
larger ordered list. This supports exact finite domain membership. -/
theorem filter_sublist_of_imp {α : Type*} (p q : α→Bool) (xs : List α)
    (h : ∀ x∈xs,p x=true→q x=true) :
    List.Sublist (xs.filter p) (xs.filter q) := by
  induction xs with
  | nil=>simp
  | cons x xs ih =>
    have ht := ih fun y hy=>h y (by simp [hy])
    cases hp : p x with
    | false =>
      cases hq : q x with
      | false=>simpa [hp,hq] using ht
      | true=>simpa [hp,hq] using ht.cons x
    | true =>
      have hq := h x (by simp) hp
      simpa [hp,hq] using ht.cons_cons x

theorem nativeNbrList_sublist_avail {n : ℕ} (e : Fin n ↪ V) (z : V)
    (q : Nat→Bool) (h : ∀ i : Fin n,G.Adj z (e i)→q i.val=true) :
    List.Sublist (nativeNbrList (G:=G) e z) ((List.range n).filter q) := by
  apply filter_sublist_of_imp
  intro i hi hp
  have hi' := List.mem_range.mp hi
  have ha : G.Adj z (e ⟨i,hi'⟩) := of_decide_eq_true (by simpa [nativeNbrPred,hi'] using hp)
  exact h ⟨i,hi'⟩ ha

#print axioms nativeNbrList_mem
#print axioms nativeNbrList_nodup
#print axioms nativeNbrList_length
#print axioms filter_sublist_of_imp
#print axioms nativeNbrList_sublist_avail
/-- Cross-incidence rows as finite sets: this is the actual witness
used by the Hall adapter, with explicit bounds on both coordinates. -/
def nativeCross {n m : ℕ} (P : Fin n ↪ V) (B : Fin m ↪ V) (b : Nat) : Finset Nat :=
  if h : b<m then (nativeNbrList (G:=G) P (B ⟨b,h⟩)).toFinset else ∅

theorem nativeCross_subset {n m : ℕ} (P : Fin n ↪ V) (B : Fin m ↪ V)
    {b : Nat} (hb : b<m) : nativeCross (G:=G) P B b⊆range n := by
  intro u hu
  rw [nativeCross,dite_eq_left hb] at hu
  exact mem_range.mpr ((nativeNbrList_mem (G:=G) P (B ⟨b,hb⟩) u).mp
    (List.mem_toFinset.mp hu)).choose

theorem nativeCross_row_card {n m : ℕ} (P : Fin n ↪ V) (B : Fin m ↪ V)
    {b : Nat} (hb : b<m) :
    (nativeCross (G:=G) P B b).card=degIn G (univ.image P) (B ⟨b,hb⟩) := by
  rw [nativeCross,dite_eq_left hb,List.toFinset_card_of_nodup (nativeNbrList_nodup (G:=G) P (B ⟨b,hb⟩))]
  exact nativeNbrList_length P (B ⟨b,hb⟩)

theorem nativeCross_mem {n m : ℕ} (P : Fin n ↪ V) (B : Fin m ↪ V)
    {b u : Nat} (hb : b<m) (hu : u<n) :
    u∈nativeCross (G:=G) P B b ↔ G.Adj (B ⟨b,hb⟩) (P ⟨u,hu⟩) := by
  rw [nativeCross,dite_eq_left hb,List.mem_toFinset,nativeNbrList_mem]
  exact ⟨fun h=>h.choose_spec,fun h=>⟨hu,h⟩⟩

/-- The column count is exactly the number of actual blank neighbors,
not a bound inferred from a proposed numeric completion. -/
theorem nativeCross_col_card {n m : ℕ} (P : Fin n ↪ V) (B : Fin m ↪ V)
    {u : Nat} (hu : u<n) :
    ((range m).filter fun b=>u∈nativeCross (G:=G) P B b).card =
      degIn G (univ.image B) (P ⟨u,hu⟩) := by
  have hset : ((range m).filter fun b=>u∈nativeCross (G:=G) P B b) =
      (nativeNbrList (G:=G) B (P ⟨u,hu⟩)).toFinset := by
    ext b
    constructor
    · intro hb
      obtain ⟨hb,hm⟩ := mem_filter.mp hb
      have h := mem_range.mp hb
      exact List.mem_toFinset.mpr ((nativeNbrList_mem (G:=G) B (P ⟨u,hu⟩) b).mpr
        ⟨h,((nativeCross_mem (G:=G) P B h hu).mp hm).symm⟩)
    · intro hb
      obtain ⟨h,hm⟩ := (nativeNbrList_mem (G:=G) B (P ⟨u,hu⟩) b).mp (List.mem_toFinset.mp hb)
      exact mem_filter.mpr ⟨mem_range.mpr h,(nativeCross_mem (G:=G) P B h hu).mpr hm.symm⟩
  rw [hset,List.toFinset_card_of_nodup (nativeNbrList_nodup (G:=G) B (P ⟨u,hu⟩))]
  exact nativeNbrList_length B (P ⟨u,hu⟩)

namespace Cycle9Frame
variable {T : Cycle9Frame G}
/-- The Hall row and column requirements are exactly the actual degree
identities. The PP and BB adjacency transports need only supply their
internal degrees to the finite remaining-slot formulas. -/
theorem R2EdgeContext.nativeCross_budgets (F : T.R2EdgeContext)
    (P : Fin 10 ↪ V) (B : Fin 6 ↪ V) (hP : univ.image P=T.L9s)
    (hB : univ.image B=T.Z9s) :
    (∀ b (hb : b<6),(nativeCross (G:=G) P B b).card=3-T.dZ1 (B ⟨b,hb⟩)) ∧
    (∀ u (hu : u<10),((range 6).filter fun b=>u∈nativeCross (G:=G) P B b).card =
      3-T.qR1 (P ⟨u,hu⟩)-T.dL1 (P ⟨u,hu⟩)) := by
  constructor
  · intro b hb
    rw [nativeCross_row_card (G:=G) P B hb,hP]
    have hz : B ⟨b,hb⟩∈T.Z9s := by rw [←hB]; exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
    have hdeg := F.qd3 (T.Z_outer_R1 hz)
    rw [T.Z_q0_R1 hz,zero_add] at hdeg
    have hsplit := T.degLZ_R1 (B ⟨b,hb⟩)
    change T.dL1 (B ⟨b,hb⟩)=3-T.dZ1 (B ⟨b,hb⟩)
    omega
  · intro u hu
    rw [nativeCross_col_card (G:=G) P B hu,hB]
    have hx : P ⟨u,hu⟩∈T.L9s := by rw [←hP]; exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
    have hdeg := F.qd3 (T.L_outer_R1 hx)
    have hsplit := T.degLZ_R1 (P ⟨u,hu⟩)
    change T.dZ1 (P ⟨u,hu⟩)=3-T.qR1 (P ⟨u,hu⟩)-T.dL1 (P ⟨u,hu⟩)
    omega
end Cycle9Frame
#print axioms nativeCross_subset
#print axioms nativeCross_row_card
#print axioms nativeCross_col_card
#print axioms Cycle9Frame.R2EdgeContext.nativeCross_budgets

end Erdos934Subcubic
