/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleNineR2EdgeCounts
import CycleNineDegreeSum
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V A : Type*} [DecidableEq V] [DecidableEq A]

/-- A finite label census gives an actual ordered enumeration, even
when many distinct vertices carry identical labels. No arbitrary ordering
of the repeated labels changes their required multiplicities. -/
theorem ordered_labels_of_census (S : Finset V) (label : V→A)
    (ls : List A)
    (hcount : ∀ a : A,ls.count a=(S.filter fun x=>label x=a).card) :
    ∃ xs : List V,xs.Nodup ∧ xs.toFinset=S ∧ xs.map label=ls := by
  classical
  induction ls generalizing S with
  | nil =>
    have hS : S=∅ := by
      ext x
      simp only [notMem_empty,iff_false]
      intro hx
      have hcard : 0<(S.filter fun y=>label y=label x).card :=
        card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
      have h := hcount (label x)
      change 0=(S.filter fun y=>label y=label x).card at h
      omega
    exact ⟨[],by simp,by simpa using hS.symm,rfl⟩
  | cons a as ih =>
    have h := hcount a
    have hpos : 0<(S.filter fun x=>label x=a).card := by
      simp at h
      omega
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    obtain ⟨hxS,hxa⟩ := mem_filter.mp hx
    have htail : ∀ b : A,as.count b=((S.erase x).filter fun y=>label y=b).card := by
      intro b
      have hset : (S.erase x).filter (fun y=>label y=b)=(S.filter (fun y=>label y=b)).erase x := by
        ext y
        simp only [mem_filter,mem_erase]
        tauto
      rw [hset]
      by_cases hab : a=b
      · subst b
        rw [card_erase_of_mem (mem_filter.mpr ⟨hxS,hxa⟩)]
        have hh := hcount a
        simp at hh
        omega
      · have hn : x∉S.filter (fun y=>label y=b) := by
          intro hx
          exact hab (hxa.symm.trans (mem_filter.mp hx).2)
        rw [erase_eq_of_notMem hn]
        have hh := hcount b
        simpa [List.count_cons,hab,Ne.symm hab] using hh
    obtain ⟨xs,hxs,hset,hlabels⟩ := ih (S.erase x) htail
    have hxno : x∉xs := by
      intro hm
      have hh : x∈xs.toFinset := List.mem_toFinset.mpr hm
      rw [hset] at hh
      exact (mem_erase.mp hh).1 rfl
    refine ⟨x::xs,List.nodup_cons.mpr ⟨hxno,hxs⟩,?_,?_⟩
    · rw [List.toFinset_cons,hset,insert_erase hxS]
    · simp [hxa,hlabels]

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Exact two-edge native induced graph. No third edge is hidden
in the canonical positive/blank coordinate labels. -/
theorem induced_two_edges (S : Finset V)
    (hsum : (∑ z∈S,degIn G S z)=4) :
    ∃ a∈S,∃ b∈S,∃ c∈S,∃ d∈S, G.Adj a b ∧ G.Adj c d ∧
      ¬(a=c ∧ b=d ∨ a=d ∧ b=c) ∧
      ∀ u∈S,∀ v∈S,G.Adj u v ↔
        (u=a∧v=b) ∨ (u=b∧v=a) ∨ (u=c∧v=d) ∨ (u=d∧v=c) := by
  classical
  let A : Set V := (↑S : Set V)
  let H := G.induce A
  let _ : Fintype A := Subtype.fintype (Membership.mem A)
  have hloc : ∀ v : A,H.degree v=degIn G S v := by
    intro v
    have hm := congrArg Finset.card (G.map_neighborFinset_induce (s:=A) v)
    rw [card_map,card_neighborFinset_eq_degree] at hm
    change H.degree v=(G.neighborFinset (v:V)∩S).card
    simp [A,H] at hm ⊢
    convert hm using 1
  have hbridge : (∑ v : A,degIn G S v)=∑ z∈S,degIn G S z :=
    (Finset.sum_subtype S (fun _=>Iff.rfl) (degIn G S)).symm
  have hd := H.sum_degrees_eq_twice_card_edges
  rw [sum_congr rfl (fun v _=>hloc v),hbridge,hsum] at hd
  have hcard : H.edgeFinset.card=2 := by omega
  obtain ⟨e₁,e₂,hne,he⟩ := card_eq_two.mp hcard
  induction e₁ using Sym2.inductionOn with
  | hf a b =>
    induction e₂ using Sym2.inductionOn with
    | hf c d =>
      have hab : H.Adj a b := by
        have h : s(a,b)∈H.edgeFinset := by rw [he]; simp
        exact H.mem_edgeSet.mp (H.mem_edgeFinset.mp h)
      have hcd : H.Adj c d := by
        have h : s(c,d)∈H.edgeFinset := by rw [he]; simp
        exact H.mem_edgeSet.mp (H.mem_edgeFinset.mp h)
      refine ⟨a,a.property,b,b.property,c,c.property,d,d.property,hab,hcd,?_,?_⟩
      · intro hh
        apply hne
        rw [Sym2.eq_iff]
        simpa only [Subtype.ext_iff] using hh
      · intro u hu v hv
        let u' : A := ⟨u,hu⟩
        let v' : A := ⟨v,hv⟩
        have heq : H.Adj u' v' ↔ s(u',v')∈H.edgeFinset :=
          H.mem_edgeSet.symm.trans H.mem_edgeFinset.symm
        rw [he,mem_insert,mem_singleton,Sym2.eq_iff,Sym2.eq_iff] at heq
        change G.Adj u v ↔ _ at heq
        simpa only [Subtype.ext_iff,u',v',or_assoc] using heq

/-- The only native two-edge shapes are a matching or a length-two
path (all other vertices isolated). The labels can therefore always
be normalized to the two BB alternatives used by the finite checker. -/
theorem two_edge_shapes (S : Finset V)
    (hsum : (∑ z∈S,degIn G S z)=4) :
    (∃ a∈S,∃ b∈S,∃ c∈S, a≠b ∧ a≠c ∧ b≠c ∧
      ∀ u∈S,∀ v∈S,G.Adj u v ↔
        (u=a∧v=b) ∨ (u=b∧v=a) ∨ (u=b∧v=c) ∨ (u=c∧v=b)) ∨
    (∃ a∈S,∃ b∈S,∃ c∈S,∃ d∈S,
      a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
      ∀ u∈S,∀ v∈S,G.Adj u v ↔
        (u=a∧v=b) ∨ (u=b∧v=a) ∨ (u=c∧v=d) ∨ (u=d∧v=c)) := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,hne,hshape⟩ := induced_two_edges S hsum
  have hnab := hab.ne
  have hncd := hcd.ne
  by_cases hca : c=a
  · subst c
    have hbd : b≠d := by intro hh; exact hne (Or.inl ⟨rfl,hh⟩)
    left
    refine ⟨b,hb,a,ha,d,hd,hnab.symm,hbd,hncd,?_⟩
    intro u hu v hv
    rw [hshape u hu v hv]
    tauto
  · by_cases hcb : c=b
    · subst c
      have had : a≠d := by intro hh; exact hne (Or.inr ⟨hh,rfl⟩)
      left
      exact ⟨a,ha,b,hb,d,hd,hnab,had,hncd,hshape⟩
    · by_cases hda : d=a
      · subst d
        left
        refine ⟨b,hb,a,ha,c,hc,hnab.symm,(Ne.symm hcb),(Ne.symm hca),?_⟩
        intro u hu v hv
        rw [hshape u hu v hv]
        tauto
      · by_cases hdb : d=b
        · subst d
          left
          refine ⟨a,ha,b,hb,c,hc,hnab,(Ne.symm hca),(Ne.symm hcb),?_⟩
          intro u hu v hv
          rw [hshape u hu v hv]
          tauto
        · right
          exact ⟨a,ha,b,hb,c,hc,d,hd,hnab,(Ne.symm hca),(Ne.symm hda),(Ne.symm hcb),(Ne.symm hdb),hncd,hshape⟩

/-- An injective front of an enumeration may be prescribed.
Append precisely the remaining native vertices. -/
theorem extend_ordered_prefix (S : Finset V) (front : List V)
    (hn : front.Nodup) (hsub : front.toFinset⊆S) :
    ∃ tail : List V,(front++tail).Nodup ∧ (front++tail).toFinset=S := by
  let tail := (S\front.toFinset).toList
  refine ⟨tail,?_,?_⟩
  · apply hn.append
    · exact nodup_toList _
    · intro x hx hy
      have hx' : x∈front.toFinset := List.mem_toFinset.mpr hx
      have hy' : x∈S\front.toFinset := by simpa [tail] using hy
      exact (mem_sdiff.mp hy').2 hx'
  · rw [List.toFinset_append]
    change front.toFinset ∪ (S\front.toFinset).toList.toFinset=S
    rw [Finset.toList_toFinset]
    ext x
    simp only [mem_union,mem_sdiff]
    constructor
    · rintro (h|h)
      · exact hsub h
      · exact h.1
    · intro hx
      by_cases h : x∈front.toFinset
      · exact Or.inl h
      · exact Or.inr ⟨hx,h⟩

/-- Ordered list enumeration induces an actual finite embedding
with precisely the prescribed image, retaining the list order. -/
theorem ordered_list_embedding (S : Finset V) (xs : List V)
    (hn : xs.Nodup) (he : xs.toFinset=S) :
    ∃ e : Fin xs.length ↪ V,(univ.image e)=S ∧ ∀ i,e i=xs.get i := by
  let e : Fin xs.length ↪ V := ⟨xs.get,hn.injective_get⟩
  refine ⟨e,?_,fun _=>rfl⟩
  rw [←he]
  ext x
  simp only [mem_image,mem_univ,true_and,List.mem_toFinset]
  exact List.mem_iff_get.symm

/-- Fixed-size version of ordered_list_embedding. -/
theorem ordered_list_embedding_fixed (S : Finset V) (xs : List V)
    (hn : xs.Nodup) (he : xs.toFinset=S) {n : ℕ} (hcard : S.card=n) :
    ∃ (hlen : xs.length=n) (e : Fin n ↪ V),
      (univ.image e)=S ∧ ∀ i,e i=xs.get ⟨i.val,by omega⟩ := by
  have hlen : xs.length=n := by rw [←List.toFinset_card_of_nodup hn,he,hcard]
  refine ⟨hlen,?_⟩
  cases hlen
  exact ordered_list_embedding S xs hn he

/-- Canonical actual labeling of six vertices inducing exactly two
edges: matching 01,23 or path 01,12. The unused coordinates are the
other distinct actual vertices, not placeholder graph points. -/
theorem blank_six_canonical (S : Finset V) (hcard : S.card=6)
    (hsum : (∑ z∈S,degIn G S z)=4) :
    ∃ (path : Bool) (e : Fin 6 ↪ V),(univ.image e)=S ∧
      ∀ i j : Fin 6,G.Adj (e i) (e j) ↔
        (i=0∧j=1) ∨ (i=1∧j=0) ∨
        (if path then (i=1∧j=2) ∨ (i=2∧j=1)
         else (i=2∧j=3) ∨ (i=3∧j=2)) := by
  rcases two_edge_shapes S hsum with ⟨a,ha,b,hb,c,hc,hab,hac,hbc,hshape⟩|
    ⟨a,ha,b,hb,c,hc,d,hd,hab,hac,had,hbc,hbd,hcd,hshape⟩
  · have hn : ([a,b,c]:List V).Nodup := by simp [hab,hac,hbc]
    have hs : ([a,b,c]:List V).toFinset⊆S := by intro z hz; simp only [List.toFinset_cons,List.toFinset_nil,mem_insert,notMem_empty,or_false] at hz; rcases hz with rfl|rfl|rfl <;> assumption
    obtain ⟨tail,hn',hs'⟩ := extend_ordered_prefix S [a,b,c] hn hs
    obtain ⟨hlen,e,himg,he⟩ := ordered_list_embedding_fixed S ([a,b,c]++tail) hn' hs' hcard
    refine ⟨true,e,himg,?_⟩
    have h0 : e 0=a := by simpa using he 0
    have h1 : e 1=b := by simpa using he 1
    have h2 : e 2=c := by simpa using he 2
    have hm (i : Fin 6) : e i∈S := by
      rw [←himg]
      exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    intro i j
    rw [hshape _ (hm i) _ (hm j),←h0,←h1,←h2]
    simp only [e.injective.eq_iff,ite_true]
  · have hn : ([a,b,c,d]:List V).Nodup := by simp [hab,hac,had,hbc,hbd,hcd]
    have hs : ([a,b,c,d]:List V).toFinset⊆S := by intro z hz; simp only [List.toFinset_cons,List.toFinset_nil,mem_insert,notMem_empty,or_false] at hz; rcases hz with rfl|rfl|rfl|rfl <;> assumption
    obtain ⟨tail,hn',hs'⟩ := extend_ordered_prefix S [a,b,c,d] hn hs
    obtain ⟨hlen,e,himg,he⟩ := ordered_list_embedding_fixed S ([a,b,c,d]++tail) hn' hs' hcard
    refine ⟨false,e,himg,?_⟩
    have h0 : e 0=a := by simpa using he 0
    have h1 : e 1=b := by simpa using he 1
    have h2 : e 2=c := by simpa using he 2
    have h3 : e 3=d := by simpa using he 3
    have hm (i : Fin 6) : e i∈S := by
      rw [←himg]
      exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    intro i j
    rw [hshape _ (hm i) _ (hm j),←h0,←h1,←h2,←h3]
    simp only [e.injective.eq_iff]
    tauto

#print axioms blank_six_canonical

#print axioms ordered_list_embedding

#print axioms extend_ordered_prefix

#print axioms two_edge_shapes

#print axioms induced_two_edges

#print axioms ordered_labels_of_census
namespace Cycle9Frame
variable (T : Cycle9Frame G)

/-- Actual residual blank coordinate system, consuming the PP2/BB2
classification rather than assuming the finite checker labels. -/
theorem R2EdgeContext.actual_blank_coordinates (F : T.R2EdgeContext) :
    ∃ (path : Bool) (e : Fin 6 ↪ V),(univ.image e)=T.Z9s ∧
      ∀ i j : Fin 6,G.Adj (e i) (e j) ↔
        (i=0∧j=1) ∨ (i=1∧j=0) ∨
        (if path then (i=1∧j=2) ∨ (i=2∧j=1)
         else (i=2∧j=3) ∨ (i=3∧j=2)) :=
  blank_six_canonical T.Z9s F.cards.1 F.two_PP_BB.2

/-- Once the actual parent-mask census is matched to the finite
candidate frame, it supplies the required positive child ordering.
Repeated single-parent slots remain distinct native vertices. -/
theorem R2EdgeContext.actual_positive_order (F : T.R2EdgeContext)
    (labels : List (Finset (Fin 9)))
    (hcount : ∀ L : Finset (Fin 9),
      labels.count L=(T.L9s.filter fun y=>T.childLabels9 y=L).card) :
    ∃ xs : List V,xs.length=10 ∧ xs.Nodup ∧ xs.toFinset=T.L9s ∧
      xs.map T.childLabels9=labels := by
  obtain ⟨xs,hn,he,hm⟩ := ordered_labels_of_census T.L9s T.childLabels9 labels hcount
  have hlength : xs.length=10 := by
    rw [←List.toFinset_card_of_nodup hn,he,F.cards.2]
  exact ⟨xs,hlength,hn,he,hm⟩

end Cycle9Frame
#print axioms Cycle9Frame.R2EdgeContext.actual_blank_coordinates
#print axioms Cycle9Frame.R2EdgeContext.actual_positive_order

end Erdos934Subcubic
