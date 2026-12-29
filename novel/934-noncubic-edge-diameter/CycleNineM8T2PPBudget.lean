/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Native actual PP charge transported by ordered incidence injection.
Uses the same general outerOrdered ledger as the m9 weighted charge lane.
Held uncompiled candidate.
-/
import CycleNineM8T2FrameGood
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

def ppOrdered8 (P : Fin (C9EightTwo.P T.numericFrame8)↪V) : Finset C9Loss4.Edge :=
    (T.numericOuterPP8 P).toFinset∪(T.numericOuterPP8 P).toFinset.image Prod.swap

def edgeW8 (p : V×V) : Nat := T.qR1 p.1*T.lR1 p.2
def nativeOuterOrdered8 : Finset (V×V) := (T.O9s.product T.O9s).filter fun e=>G.Adj e.1 e.2

theorem outerOrdered_cost8 :
    (∑ e∈T.nativeOuterOrdered8,T.edgeW8 e)=∑ z∈T.O9s,T.qR1 z*T.massR1 z := by
  classical
  let R := fun z : V=>(G.neighborFinset z∩T.O9s).image (Prod.mk z)
  have hset : T.nativeOuterOrdered8=T.O9s.biUnion R := by
    ext p
    rcases p with ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨hm,ha⟩ := mem_filter.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp hm
      exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr
        ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha,hy⟩,rfl⟩⟩
    · intro h
      obtain ⟨z,hz,hw⟩ := mem_biUnion.mp h
      obtain ⟨w,hw,h⟩ := mem_image.mp hw
      change (z,w)=(x,y) at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hz,(mem_inter.mp hw).2⟩,
        (G.mem_neighborFinset _ _).mp (mem_inter.mp hw).1⟩
  have hd : (T.O9s : Set V).PairwiseDisjoint R := by
    intro z _ w _ hn
    rw [Finset.disjoint_left]
    intro e he hf
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    obtain ⟨b,_,h⟩ := mem_image.mp hf
    exact hn (congrArg Prod.fst h).symm
  rw [hset,sum_biUnion hd]
  apply sum_congr rfl
  intro z hz
  rw [sum_image (fun a _ b _ h=>congrArg Prod.snd h)]
  change (∑ w∈G.neighborFinset z∩T.O9s,T.qR1 z*T.lR1 w)=_
  unfold massR1
  rw [mul_sum]

def idxEdge8 (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (e : C9Loss4.Edge) : V×V :=
  (T.nativeLab8 P (17+e.1),T.nativeLab8 P (17+e.2))

theorem ppOrdered8_props (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (e : C9Loss4.Edge) (he : e∈T.ppOrdered8 P) :
    e.1<C9EightTwo.P T.numericFrame8 ∧ e.2<C9EightTwo.P T.numericFrame8 ∧
      G.Adj (T.nativeLab8 P (17+e.1)) (T.nativeLab8 P (17+e.2)) := by
  rcases mem_union.mp he with h|h
  · have hl := List.mem_toFinset.mp h
    have hb := T.numericOuterPP8_guard F hD P hl
    let a : Fin (C9EightTwo.P T.numericFrame8) := ⟨e.1,hb.1⟩
    let b : Fin (C9EightTwo.P T.numericFrame8) := ⟨e.2,hb.2.1⟩
    refine ⟨hb.1,hb.2.1,?_⟩
    rw [T.nativeLab8_positive P a,T.nativeLab8_positive P b]
    exact (T.numericOuterPP8_mem F hD P a b).mp hl |>.2
  · obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    have hl := List.mem_toFinset.mp hf
    have hb := T.numericOuterPP8_guard F hD P hl
    let a : Fin (C9EightTwo.P T.numericFrame8) := ⟨f.1,hb.1⟩
    let b : Fin (C9EightTwo.P T.numericFrame8) := ⟨f.2,hb.2.1⟩
    refine ⟨hb.2.1,hb.1,?_⟩
    change G.Adj (T.nativeLab8 P (17+b.val)) (T.nativeLab8 P (17+a.val))
    rw [T.nativeLab8_positive P a,T.nativeLab8_positive P b]
    exact ((T.numericOuterPP8_mem F hD P a b).mp hl).2.symm

def ppEdgeCost8 (d : C9Loss4.Data) (e : C9Loss4.Edge) : Nat :=
    d.q.getD e.1 0*d.ell.getD e.2 0+d.q.getD e.2 0*d.ell.getD e.1 0

theorem ppCost_sum8 (d : C9Loss4.Data) (pp : List C9Loss4.Edge) :
    C9Loss4.ppCost d pp=(pp.map (ppEdgeCost8 d)).sum := by
  unfold C9Loss4.ppCost ppEdgeCost8
  rw [foldl_add_sum8,zero_add]

theorem ppCost_ordered8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V)
    (hlabels : ∀ u,T.childLabels9 (P u)=toMask9 ((C9EightTwo.parents T.numericFrame8).getD u.val [])) :
    C9Loss4.ppCost (C9EightTwo.data T.numericFrame8) (T.numericOuterPP8 P)=
      ∑ e∈T.ppOrdered8 P,T.edgeW8 (T.idxEdge8 P e) := by
  let A := (T.numericOuterPP8 P).toFinset
  have hdis : Disjoint A (A.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro e he hf
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hf
    have ha := T.numericOuterPP8_guard F hD P (List.mem_toFinset.mp hf)
    have hb := T.numericOuterPP8_guard F hD P (List.mem_toFinset.mp he)
    change f.2<f.1 at hb
    omega
  rw [ppCost_sum8,list_sum_eq_finset8 _ (T.numericOuterPP8_nodup F hD P)]
  change (∑ e∈A,ppEdgeCost8 (C9EightTwo.data T.numericFrame8) e)=
    ∑ e∈A∪A.image Prod.swap,T.edgeW8 (T.idxEdge8 P e)
  rw [sum_union hdis,sum_image (fun a _ b _ h=>Prod.swap_injective h),←sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have hb := T.numericOuterPP8_guard F hD P (List.mem_toFinset.mp he)
  let a : Fin (C9EightTwo.P T.numericFrame8) := ⟨e.1,hb.1⟩
  let b : Fin (C9EightTwo.P T.numericFrame8) := ⟨e.2,hb.2.1⟩
  change ppEdgeCost8 (C9EightTwo.data T.numericFrame8) (a.val,b.val)=
    T.qR1 (T.nativeLab8 P (17+a.val))*T.lR1 (T.nativeLab8 P (17+b.val))+
      T.qR1 (T.nativeLab8 P (17+b.val))*T.lR1 (T.nativeLab8 P (17+a.val))
  simp only [T.nativeLab8_positive]
  unfold ppEdgeCost8
  rw [T.actual_numeric_q8 F P hlabels a,T.actual_numeric_q8 F P hlabels b,
    T.actual_numeric_ell8 F hD P hlabels a,T.actual_numeric_ell8 F hD P hlabels b]

theorem ppCost_le_actual_ledger8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (hP : univ.image P=T.L9s)
    (hlabels : ∀ u,T.childLabels9 (P u)=toMask9 ((C9EightTwo.parents T.numericFrame8).getD u.val [])) :
    C9Loss4.ppCost (C9EightTwo.data T.numericFrame8) (T.numericOuterPP8 P)≤
      ∑ z∈T.O9s,T.qR1 z*T.massR1 z := by
  have hsub : (T.ppOrdered8 P).image (T.idxEdge8 P)⊆T.nativeOuterOrdered8 := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    obtain ⟨h1,h2,ha⟩ := T.ppOrdered8_props F hD P p hp
    let u : Fin (C9EightTwo.P T.numericFrame8) := ⟨p.1,h1⟩
    let v : Fin (C9EightTwo.P T.numericFrame8) := ⟨p.2,h2⟩
    have hm : ∀ i : Fin (C9EightTwo.P T.numericFrame8),P i∈T.O9s := by
      intro i
      apply T.L_outer_R1
      rw [←hP]
      exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,ha⟩
    · change T.nativeLab8 P (17+u.val)∈T.O9s
      rw [T.nativeLab8_positive]
      exact hm u
    · change T.nativeLab8 P (17+v.val)∈T.O9s
      rw [T.nativeLab8_positive]
      exact hm v
  have hinj : ∀ a∈T.ppOrdered8 P,∀ b∈T.ppOrdered8 P,T.idxEdge8 P a=T.idxEdge8 P b→a=b := by
    intro a ha b hb h
    obtain ⟨ha1,ha2,_⟩ := T.ppOrdered8_props F hD P a ha
    obtain ⟨hb1,hb2,_⟩ := T.ppOrdered8_props F hD P b hb
    let i : Fin (C9EightTwo.P T.numericFrame8) := ⟨a.1,ha1⟩
    let j : Fin (C9EightTwo.P T.numericFrame8) := ⟨a.2,ha2⟩
    let k : Fin (C9EightTwo.P T.numericFrame8) := ⟨b.1,hb1⟩
    let l : Fin (C9EightTwo.P T.numericFrame8) := ⟨b.2,hb2⟩
    change (T.nativeLab8 P (17+i.val),T.nativeLab8 P (17+j.val))=
      (T.nativeLab8 P (17+k.val),T.nativeLab8 P (17+l.val)) at h
    rw [T.nativeLab8_positive,T.nativeLab8_positive,T.nativeLab8_positive,T.nativeLab8_positive] at h
    exact Prod.ext (congrArg Fin.val (P.injective (congrArg Prod.fst h)))
      (congrArg Fin.val (P.injective (congrArg Prod.snd h)))
  have h := sum_le_sum_of_subset_of_nonneg (f:=T.edgeW8) hsub (fun _ _ _=>Nat.zero_le _)
  rw [sum_image hinj,←T.ppCost_ordered8 F hD P hlabels,T.outerOrdered_cost8] at h
  exact h

#print axioms outerOrdered_cost8
#print axioms ppCost_ordered8
#print axioms ppCost_le_actual_ledger8
end Cycle9Frame
end Erdos934Subcubic
