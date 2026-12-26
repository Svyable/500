/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleFiveStarPorts
import CycleFiveWiring
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle5Frame
variable (T : Cycle5Frame G)
variable (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
variable (hm : G.edgeFinset.card=48) (hg : GirthFive G)

include hc hf hm hg in
theorem star_label_unique {c : V} (h : c∈T.Ones5) (i : Fin 5) :
    ∃! y : V,y∈T.children i ∧ y∈T.starChild5 c := by
  let S := fun j : Fin 5=>T.children j∩T.starChild5 c
  have hd : ((univ : Finset (Fin 5)):Set (Fin 5)).PairwiseDisjoint S := by
    intro j _ k _ hne
    change Disjoint (S j) (S k)
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.disjoint_left.mp (T.no_shared_children_48 hc hf hm hg hne))
      (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have hcov : (univ : Finset (Fin 5)).biUnion S=T.starChild5 c := by
    ext y
    simp only [mem_biUnion,mem_univ,true_and,S,mem_inter]
    constructor
    · rintro ⟨j,_,hy⟩
      exact hy
    · intro hy
      obtain ⟨_,_,_,hY⟩ := T.mem_starChild5.mp hy
      obtain ⟨j,hj⟩ := T.mem_Y5s.mp hY
      exact ⟨j,hj,hy⟩
  have hs : (∑ j : Fin 5,(S j).card)=5 := by
    rw [←card_biUnion hd,hcov,T.starChild5_card hc hf hm hg h]
  have hpos : ∀ j∈(univ : Finset (Fin 5)),1≤(S j).card := by
    intro j _
    obtain ⟨y,hy,hys⟩ := T.every_star_label hc hf hm hg h j
    exact card_pos.mpr ⟨y,mem_inter.mpr ⟨hy,hys⟩⟩
  have hcard : (S i).card=1 := by
    by_contra hn
    have hlt : (1:ℕ)<(S i).card := by have hh := hpos i (mem_univ i); omega
    have hh := sum_lt_sum hpos ⟨i,mem_univ i,hlt⟩
    rw [hs,sum_const,nsmul_eq_mul,mul_one] at hh
    norm_num at hh
  obtain ⟨y,hy⟩ := card_eq_one.mp hcard
  have hmem : y∈S i := by rw [hy]; simp
  refine ⟨y,mem_inter.mp hmem,?_⟩
  intro z hz
  have hzm : z∈S i := mem_inter.mpr hz
  simpa [hy] using hzm

include hg in
theorem star_port_unique {c y : V} (h : c∈T.Ones5) (hy : y∈T.starChild5 c) :
    ∃! z : V,z∈T.star5 c ∧ G.Adj z y := by
  obtain ⟨z,hz,he,hY⟩ := T.mem_starChild5.mp hy
  refine ⟨z,⟨hz,he⟩,?_⟩
  intro w hw
  by_contra hne
  exact (Finset.disjoint_left.mp (T.star_children_disjoint hg h hw.1 hz hne))
    (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hw.2,hY⟩)
    (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he,hY⟩)

def Bridge5 (i : Fin 5) (c d : V) : Prop :=
  c≠d ∧ ∃ y∈T.children i,y∈T.starChild5 c ∧ y∈T.starChild5 d

theorem bridge5_symm {i : Fin 5} {c d : V} (h : T.Bridge5 i c d) : T.Bridge5 i d c := by
  obtain ⟨hn,y,hy,hc',hd'⟩ := h
  exact ⟨hn.symm,y,hy,hd',hc'⟩

include hc hf hm hg in
theorem bridge5_unique {c : V} (h : c∈T.Ones5) (i : Fin 5) :
    ∃! d : V,d∈T.Ones5 ∧ T.Bridge5 i c d := by
  obtain ⟨y,hy,hyuniq⟩ := T.star_label_unique hc hf hm hg h i
  obtain ⟨z,hz,he,hY⟩ := T.mem_starChild5.mp hy.2
  have hcard := T.child5_slots_exact hc hf hm hg hY
  change (G.neighborFinset y∩T.O5s).card=2 at hcard
  have hzm : z∈G.neighborFinset y∩T.O5s :=
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,T.star5_outer h hz⟩
  have hrest : ((G.neighborFinset y∩T.O5s).erase z).card=1 := by
    rw [card_erase_of_mem hzm,hcard]
  obtain ⟨w,hwset⟩ := card_eq_one.mp hrest
  have hwm : w∈(G.neighborFinset y∩T.O5s).erase z := by rw [hwset]; simp
  obtain ⟨hwne,hwm⟩ := mem_erase.mp hwm
  obtain ⟨hwy,hwO⟩ := mem_inter.mp hwm
  have hwy' := (G.mem_neighborFinset _ _).mp hwy
  obtain ⟨d,hd,hduniq⟩ := T.outer_star_unique hc hf hm hg hwO
  have hdn : c≠d := by
    intro hcd
    subst d
    obtain ⟨v,hv,hvuniq⟩ := T.star_port_unique hg h hy.2
    exact hwne ((hvuniq w ⟨hd.2,hwy'.symm⟩).trans (hvuniq z ⟨hz,he⟩).symm)
  refine ⟨d,⟨hd.1,hdn,y,hy.1,hy.2,T.mem_starChild5.mpr ⟨w,hd.2,hwy'.symm,hY⟩⟩,?_⟩
  intro e hE
  obtain ⟨heOn,heNe,y',hy',hys,hyE⟩ := hE
  have hyeq := hyuniq y' ⟨hy',hys⟩
  subst y'
  obtain ⟨v,hv,hev,_⟩ := T.mem_starChild5.mp hyE
  have hvne : v≠z := by
    intro hvz
    subst v
    obtain ⟨a,_,hauniq⟩ := T.outer_star_unique hc hf hm hg (T.star5_outer h hz)
    exact heNe ((hauniq c ⟨h,hz⟩).trans (hauniq e ⟨heOn,hv⟩).symm)
  have hvm : v∈(G.neighborFinset y∩T.O5s).erase z :=
    mem_erase.mpr ⟨hvne,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hev.symm,T.star5_outer heOn hv⟩⟩
  have hveq : v=w := by simpa [hwset] using hvm
  subst v
  exact hduniq e ⟨heOn,hv⟩

/-- Actual star coordinates. This is merely indexing the four centers
and does not assume a graph automorphism. -/
noncomputable def centerCoord : Fin 4 ≃ ↥T.Ones5 :=
  Fintype.equivFinOfCardEq (α:=↥T.Ones5) (by
    rw [Fintype.card_coe]
    exact (T.actual_five_star_counts hc hf hm hg).1) |>.symm

theorem fixed_invol_matching :
    ∀ f : Fin 4→Fin 4,(∀ s,f s≠s)→(∀ s,f (f s)=s)→
      ∃ k : Fin 3,∀ s,CycleFiveWiring.partner k s=f s := by
  decide +kernel

noncomputable def sigma5 (i : Fin 5) (s : Fin 4) : Fin 4 :=
  (T.centerCoord hc hf hm hg).symm ⟨Classical.choose (ExistsUnique.exists
    (T.bridge5_unique hc hf hm hg (T.centerCoord hc hf hm hg s).property i)),
    (Classical.choose_spec (ExistsUnique.exists
    (T.bridge5_unique hc hf hm hg (T.centerCoord hc hf hm hg s).property i))).1⟩

theorem sigma5_bridge (i : Fin 5) (s : Fin 4) :
    T.Bridge5 i (T.centerCoord hc hf hm hg s : V)
      (T.centerCoord hc hf hm hg (T.sigma5 hc hf hm hg i s) : V) := by
  unfold sigma5
  rw [Equiv.apply_symm_apply]
  exact (Classical.choose_spec (ExistsUnique.exists
    (T.bridge5_unique hc hf hm hg (T.centerCoord hc hf hm hg s).property i))).2

theorem sigma5_ne (i : Fin 5) (s : Fin 4) : T.sigma5 hc hf hm hg i s≠s := by
  intro he
  have hb := T.sigma5_bridge hc hf hm hg i s
  rw [he] at hb
  exact hb.1 rfl

theorem sigma5_involution (i : Fin 5) (s : Fin 4) :
    T.sigma5 hc hf hm hg i (T.sigma5 hc hf hm hg i s)=s := by
  let v := T.sigma5 hc hf hm hg i s
  have h1 := T.bridge5_symm (T.sigma5_bridge hc hf hm hg i s)
  have h2 := T.sigma5_bridge hc hf hm hg i v
  obtain ⟨d,_,hd⟩ := T.bridge5_unique hc hf hm hg (T.centerCoord hc hf hm hg v).property i
  have he := (hd _ ⟨(T.centerCoord hc hf hm hg (T.sigma5 hc hf hm hg i v)).property,h2⟩).trans
    (hd _ ⟨(T.centerCoord hc hf hm hg s).property,h1⟩).symm
  exact (T.centerCoord hc hf hm hg).injective (Subtype.ext he)

noncomputable def match5 (i : Fin 5) : Fin 3 :=
  Classical.choose (fixed_invol_matching (T.sigma5 hc hf hm hg i)
    (T.sigma5_ne hc hf hm hg i) (T.sigma5_involution hc hf hm hg i))

theorem match5_bridge (i : Fin 5) (s t : Fin 4) :
    T.Bridge5 i (T.centerCoord hc hf hm hg s : V) (T.centerCoord hc hf hm hg t : V) ↔
      CycleFiveWiring.partner (T.match5 hc hf hm hg i) s=t := by
  have hp := Classical.choose_spec (fixed_invol_matching (T.sigma5 hc hf hm hg i)
    (T.sigma5_ne hc hf hm hg i) (T.sigma5_involution hc hf hm hg i)) s
  change CycleFiveWiring.partner (T.match5 hc hf hm hg i) s=T.sigma5 hc hf hm hg i s at hp
  rw [hp]
  constructor
  · intro hb
    obtain ⟨d,_,hd⟩ := T.bridge5_unique hc hf hm hg (T.centerCoord hc hf hm hg s).property i
    have he := (hd _ ⟨(T.centerCoord hc hf hm hg (T.sigma5 hc hf hm hg i s)).property,
      T.sigma5_bridge hc hf hm hg i s⟩).trans
      (hd _ ⟨(T.centerCoord hc hf hm hg t).property,hb⟩).symm
    exact (T.centerCoord hc hf hm hg).injective (Subtype.ext he)
  · intro h
    rw [←h]
    exact T.sigma5_bridge hc hf hm hg i s

#print axioms star_label_unique
#print axioms star_port_unique
#print axioms bridge5_unique
#print axioms centerCoord
#print axioms fixed_invol_matching
#print axioms sigma5_involution
#print axioms match5_bridge
end Cycle5Frame
end Erdos934Subcubic
