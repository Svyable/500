/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Generic native weighted PP edge budget by an injective ordered edge list.
No assumption about the number of spokes, the direct count, or a PP cap.
This deliberately avoids the earlier unverified set-image cost rewrite. -/
import CycleNineR1Ledger
import C9NineFourModel
namespace Erdos934Subcubic.C9NativePPResource
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def outerOrdered (T : Cycle9Frame G) : Finset (V×V) :=
  (T.O9s.product T.O9s).filter fun e=>G.Adj e.1 e.2

def edgeW (T : Cycle9Frame G) (p : V×V) : Nat := T.qR1 p.1*T.lR1 p.2

theorem outerOrdered_cost (T : Cycle9Frame G) :
    (∑ e∈outerOrdered T,edgeW T e)=∑ z∈T.O9s,T.qR1 z*T.massR1 z := by
  classical
  let R := fun z : V=>(G.neighborFinset z∩T.O9s).image (Prod.mk z)
  have hset : outerOrdered T=T.O9s.biUnion R := by
    ext p
    rcases p with ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨hm,ha⟩ := mem_filter.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp hm
      exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr
        ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha,hy⟩,rfl⟩⟩
    · intro h
      obtain ⟨z,hz,hR⟩ := mem_biUnion.mp h
      obtain ⟨w,hwN,heq⟩ := mem_image.mp hR
      change (z,w)=(x,y) at heq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hz,(mem_inter.mp hwN).2⟩,
        (G.mem_neighborFinset _ _).mp (mem_inter.mp hwN).1⟩
  have hd : (T.O9s : Set V).PairwiseDisjoint R := by
    intro z _ w _ hn
    change Disjoint (R z) (R w)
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

theorem ppCost_sum (d : C9Loss4.Data) (pp : List C9Loss4.Edge) :
    C9Loss4.ppCost d pp=(pp.map (C9NineFour.edgeCost d)).sum := by
  induction pp with
  | nil => rfl
  | cons e es ih =>
    rw [C9NineFour.ppCost_cons,ih]
    rfl

theorem ppCost_two_orientations (d : C9Loss4.Data) (pp : List C9Loss4.Edge)
    (w : C9Loss4.Edge→Nat)
    (hw : ∀ e∈pp,C9NineFour.edgeCost d e=w e+w e.swap) :
    C9Loss4.ppCost d pp=(pp.map w).sum+((pp.map Prod.swap).map w).sum := by
  induction pp with
  | nil => rfl
  | cons e es ih =>
    have he := hw e (by simp)
    have ht := ih (fun f hf=>hw f (List.mem_cons_of_mem _ hf))
    rw [C9NineFour.ppCost_cons,he,ht]
    simp only [List.map_cons,List.sum_cons]
    omega

/-- All directed occurrences of actual PP edges are distinct; the list of
both orientations embeds in the complete native outside-edge ledger. -/
theorem ppCost_le_mass (T : Cycle9Frame G) (d : C9Loss4.Data)
    (pp : List C9Loss4.Edge) (n : Nat) (lab : Nat→V)
    (hn : pp.Nodup)
    (horder : ∀ e∈pp,e.1<e.2 ∧ e.2<n)
    (hinj : ∀ {a b},a<n→b<n→lab a=lab b→a=b)
    (hactual : ∀ e∈pp,G.Adj (lab e.1) (lab e.2) ∧
      lab e.1∈T.O9s ∧ lab e.2∈T.O9s)
    (hq : ∀ u<n,d.q.getD u 0=T.qR1 (lab u))
    (hl : ∀ u<n,d.ell.getD u 0=T.lR1 (lab u)) :
    C9Loss4.ppCost d pp≤∑ z∈T.O9s,T.qR1 z*T.massR1 z := by
  classical
  let D : List C9Loss4.Edge := pp++pp.map Prod.swap
  let image : C9Loss4.Edge→V×V := fun e=>(lab e.1,lab e.2)
  let A : List (V×V) := D.map image
  have hDn : D.Nodup := by
    apply List.Nodup.append hn (hn.map Prod.swap_injective)
    rw [List.disjoint_left]
    intro e he hf
    obtain ⟨f,hf,heq⟩ := List.mem_map.mp hf
    have h1 := (horder e he).1
    have h2 := (horder f hf).1
    have ha := congrArg Prod.fst heq
    have hb := congrArg Prod.snd heq
    simp only [Prod.fst_swap,Prod.snd_swap] at ha hb
    omega
  have hD : ∀ e∈D,e.1<n ∧ e.2<n ∧ G.Adj (lab e.1) (lab e.2) ∧
      lab e.1∈T.O9s ∧ lab e.2∈T.O9s := by
    intro e he
    rcases List.mem_append.mp he with he|he
    · have h := horder e he
      exact ⟨lt_trans h.1 h.2,h.2,hactual e he⟩
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
      have h := horder f hf
      have hF := hactual f hf
      exact ⟨h.2,lt_trans h.1 h.2,hF.1.symm,hF.2.2,hF.2.1⟩
  have hAn : A.Nodup := by
    apply List.Nodup.map_on _ hDn
    intro a ha b hb he
    have hA := hD a ha
    have hB := hD b hb
    exact Prod.ext (hinj hA.1 hB.1 (congrArg Prod.fst he))
      (hinj hA.2.1 hB.2.1 (congrArg Prod.snd he))
  have hsub : A.toFinset⊆outerOrdered T := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    have h := hD f hf
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h.2.2.2.1,h.2.2.2.2⟩,h.2.2.1⟩
  have hsum : C9Loss4.ppCost d pp=(A.map (edgeW T)).sum := by
    rw [ppCost_two_orientations d pp (fun e=>edgeW T (image e))]
    · simp [A,D,List.map_map,List.sum_append,Function.comp_def]
    · intro e he
      have hb := horder e he
      have ha := lt_trans hb.1 hb.2
      unfold C9NineFour.edgeCost
      rw [hq _ ha,hq _ hb.2,hl _ ha,hl _ hb.2]
      rfl
  rw [hsum,←List.sum_toFinset _ hAn,←outerOrdered_cost T]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>Nat.zero_le _)

end Erdos934Subcubic.C9NativePPResource

#print axioms Erdos934Subcubic.C9NativePPResource.outerOrdered_cost
#print axioms Erdos934Subcubic.C9NativePPResource.ppCost_sum
#print axioms Erdos934Subcubic.C9NativePPResource.ppCost_two_orientations
#print axioms Erdos934Subcubic.C9NativePPResource.ppCost_le_mass
