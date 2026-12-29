/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Held native PP coordinate selection candidate.
-/
import CycleNineR2NativeNeighbors
import C9Loss4Semantics
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def ppPairPred (P : Fin 10 ↪ V) (e : C9Loss4.Edge) : Bool :=
  if h1 : e.1<10 then if h2 : e.2<10 then
    decide (G.Adj (P ⟨e.1,h1⟩) (P ⟨e.2,h2⟩)) else false else false

def nativePPList (P : Fin 10 ↪ V) : List C9Loss4.Edge :=
  (C9Loss4.unorderedPairs (List.range 10)).filter (ppPairPred (G:=G) P)

theorem unordered_pairs10_guard :
    ∀ e∈C9Loss4.unorderedPairs (List.range 10),e.1<10 ∧ e.2<10 ∧ e.1<e.2 := by
  intro e he
  have h : (C9Loss4.unorderedPairs (List.range 10)).all
      (fun e=>decide (e.1<10 ∧ e.2<10 ∧ e.1<e.2))=true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp h) e he)

theorem unordered_pairs10_mem :
    ∀ i j : Fin 10,(i.val,j.val)∈C9Loss4.unorderedPairs (List.range 10) ↔ i<j := by decide +kernel

theorem unordered_pairs10_nodup :
    (C9Loss4.unorderedPairs (List.range 10)).Nodup := by decide +kernel

theorem nativePPList_mem (P : Fin 10 ↪ V) (i j : Fin 10) :
    (i.val,j.val)∈nativePPList (G:=G) P ↔ i<j ∧ G.Adj (P i) (P j) := by
  unfold nativePPList
  simp only [List.mem_filter,unordered_pairs10_mem,ppPairPred,i.isLt,j.isLt,dite_eq_left,decide_eq_true_eq]

theorem nativePPList_guard (P : Fin 10 ↪ V) {e : C9Loss4.Edge}
    (he : e∈nativePPList (G:=G) P) : e.1<10 ∧ e.2<10 ∧ e.1<e.2 := by
  exact unordered_pairs10_guard e (List.mem_filter.mp he).1

theorem nativePPList_adj (P : Fin 10 ↪ V) (i j : Fin 10) :
    G.Adj (P i) (P j) ↔
      (i.val,j.val)∈nativePPList (G:=G) P ∨ (j.val,i.val)∈nativePPList (G:=G) P := by
  rw [nativePPList_mem,nativePPList_mem]
  constructor
  · intro h
    have hne : i≠j := fun he=>h.ne (congrArg P he)
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact Or.inl ⟨hlt,h⟩
    · exact Or.inr ⟨hgt,h.symm⟩
  · rintro (⟨_,h⟩|⟨_,h⟩)
    · exact h
    · exact h.symm

theorem nativePPList_nodup (P : Fin 10 ↪ V) :
    (nativePPList (G:=G) P).Nodup := unordered_pairs10_nodup.filter _

/-- The canonical ordered positive-positive edge list has exactly two
elements whenever the actual induced graph has four directed incidences. -/
theorem nativePPList_length_two (P : Fin 10 ↪ V)
    (hPP : (∑ z∈univ.image P,degIn G (univ.image P) z)=4) :
    (nativePPList (G:=G) P).length=2 := by
  classical
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,hne,hshape⟩ :=
    induced_two_edges (G:=G) (univ.image P) hPP
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  obtain ⟨k,_,rfl⟩ := mem_image.mp hc
  obtain ⟨l,_,rfl⟩ := mem_image.mp hd
  have hij : i≠j := fun he=>hab.ne (congrArg P he)
  have hkl : k≠l := fun he=>hcd.ne (congrArg P he)
  let E : C9Loss4.Edge := (min i.val j.val,max i.val j.val)
  let F : C9Loss4.Edge := (min k.val l.val,max k.val l.val)
  have hE : E∈nativePPList (G:=G) P := by
    rcases lt_or_gt_of_ne hij with h|h
    · have hv : i.val≤j.val := Nat.le_of_lt h
      simp only [E,min_eq_left hv,max_eq_right hv]
      exact (nativePPList_mem (G:=G) P i j).mpr ⟨h,hab⟩
    · have hv : j.val≤i.val := Nat.le_of_lt h
      simp only [E,min_eq_right hv,max_eq_left hv]
      exact (nativePPList_mem (G:=G) P j i).mpr ⟨h,hab.symm⟩
  have hF : F∈nativePPList (G:=G) P := by
    rcases lt_or_gt_of_ne hkl with h|h
    · have hv : k.val≤l.val := Nat.le_of_lt h
      simp only [F,min_eq_left hv,max_eq_right hv]
      exact (nativePPList_mem (G:=G) P k l).mpr ⟨h,hcd⟩
    · have hv : l.val≤k.val := Nat.le_of_lt h
      simp only [F,min_eq_right hv,max_eq_left hv]
      exact (nativePPList_mem (G:=G) P l k).mpr ⟨h,hcd.symm⟩
  have hEF : E≠F := by
    intro he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change min i.val j.val=min k.val l.val at h1
    change max i.val j.val=max k.val l.val at h2
    apply hne
    have hcases : (i.val=k.val ∧ j.val=l.val) ∨ (i.val=l.val ∧ j.val=k.val) := by omega
    rcases hcases with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl ⟨congrArg P (Fin.ext h₁),congrArg P (Fin.ext h₂)⟩
    · exact Or.inr ⟨congrArg P (Fin.ext h₁),congrArg P (Fin.ext h₂)⟩
  have hset : (nativePPList (G:=G) P).toFinset={E,F} := by
    ext e
    constructor
    · intro he
      have hm := List.mem_toFinset.mp he
      have hg := nativePPList_guard (G:=G) P hm
      let u : Fin 10 := ⟨e.1,hg.1⟩
      let v : Fin 10 := ⟨e.2,hg.2.1⟩
      have huv := (nativePPList_mem (G:=G) P u v).mp hm
      have hu : P u∈univ.image P := mem_image.mpr ⟨u,mem_univ _,rfl⟩
      have hv : P v∈univ.image P := mem_image.mpr ⟨v,mem_univ _,rfl⟩
      have hcases := (hshape (P u) hu (P v) hv).mp huv.2
      rcases hcases with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · have h₁' := congrArg Fin.val (P.injective h₁)
        have h₂' := congrArg Fin.val (P.injective h₂)
        apply mem_insert.mpr; left
        apply Prod.ext
        · change e.1=min i.val j.val; change e.1=i.val at h₁'; change e.2=j.val at h₂'; omega
        · change e.2=max i.val j.val; change e.1=i.val at h₁'; change e.2=j.val at h₂'; omega
      · have h₁' := congrArg Fin.val (P.injective h₁)
        have h₂' := congrArg Fin.val (P.injective h₂)
        apply mem_insert.mpr; left
        apply Prod.ext
        · change e.1=min i.val j.val; change e.1=j.val at h₁'; change e.2=i.val at h₂'; omega
        · change e.2=max i.val j.val; change e.1=j.val at h₁'; change e.2=i.val at h₂'; omega
      · have h₁' := congrArg Fin.val (P.injective h₁)
        have h₂' := congrArg Fin.val (P.injective h₂)
        apply mem_insert.mpr; right; apply mem_singleton.mpr
        apply Prod.ext
        · change e.1=min k.val l.val; change e.1=k.val at h₁'; change e.2=l.val at h₂'; omega
        · change e.2=max k.val l.val; change e.1=k.val at h₁'; change e.2=l.val at h₂'; omega
      · have h₁' := congrArg Fin.val (P.injective h₁)
        have h₂' := congrArg Fin.val (P.injective h₂)
        apply mem_insert.mpr; right; apply mem_singleton.mpr
        apply Prod.ext
        · change e.1=min k.val l.val; change e.1=l.val at h₁'; change e.2=k.val at h₂'; omega
        · change e.2=max k.val l.val; change e.1=l.val at h₁'; change e.2=k.val at h₂'; omega
    · intro he
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl|rfl
      · exact List.mem_toFinset.mpr hE
      · exact List.mem_toFinset.mpr hF
  have hcard := List.toFinset_card_of_nodup (nativePPList_nodup (G:=G) P)
  rw [hset,card_pair hEF] at hcard
  exact hcard.symm

/-- The actual positive edge list is one of the finite PP choices. -/
theorem nativePPList_choice (P : Fin 10 ↪ V)
    (hPP : (∑ z∈univ.image P,degIn G (univ.image P) z)=4) :
    nativePPList (G:=G) P ∈ C9Loss4.ppChoices := by
  have hlen := nativePPList_length_two P hPP
  have hsub : List.Sublist (nativePPList (G:=G) P)
      (C9Loss4.unorderedPairs (List.range 10)) := List.filter_sublist
  generalize he : nativePPList (G:=G) P = xs at *
  cases xs with
  | nil => simp at hlen
  | cons a xs =>
    cases xs with
    | nil => simp at hlen
    | cons b xs =>
      have hz : xs=[] := by
        simp at hlen
        exact List.length_eq_zero_iff.mp hlen
      subst xs
      exact C9Loss4.ppChoices_complete a b hsub

#print axioms nativePPList_mem
#print axioms nativePPList_adj
#print axioms nativePPList_length_two
#print axioms nativePPList_choice
end Erdos934Subcubic
