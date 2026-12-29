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
end Erdos934Subcubic
