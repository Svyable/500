/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleNineR1Ledger
import CycleNineM7LabelTypes

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
variable (T : Cycle9Frame G)

structure EightSpokeThreeContext where
  cubic : CubicOnSupport G
  girth : GirthSix G
  edges : G.edgeFinset.card=48
  noFar : ¬HasFarEdges G 4
  spokes : T.X9s.card=8
  direct : (∑ x∈T.X9s,degIn G T.X9s x)=6

namespace EightSpokeThreeContext
variable {T}
variable (F : EightSpokeThreeContext T)

include F in
theorem small_slack :
    (∑ z∈T.O9s,T.qR1 z*T.massR1 z)≤2 ∧
    (∑ z∈T.O9s,(T.qR1 z-1)*T.lR1 z)=0 := by
  have h := T.outer9_full_slack F.cubic F.girth F.edges F.noFar
  rw [F.spokes,F.direct] at h
  change 390+17*6+2*(∑ z∈T.O9s,T.qR1 z*T.massR1 z)+
    8*(∑ z∈T.O9s,(T.qR1 z-1)*T.lR1 z)≤62*8 at h
  omega

include F in
theorem qcap {z : V} (hz : z∈T.O9s) : T.qR1 z≤1 := by
  have h := F.small_slack.2
  by_contra! ho
  have hlocal := T.multi_parent_loss9 z (by omega : 2≤T.qR1 z)
  change 2 ≤ (T.qR1 z-1)*T.lR1 z at hlocal
  have hle := single_le_sum (f:=fun y=> (T.qR1 y-1)*T.lR1 y)
    (fun _ _=>Nat.zero_le _) hz
  omega

include F in
theorem lcap {z : V} (hz : z∈T.O9s) : T.lR1 z≤2 := by
  have h := F.qcap hz
  by_cases h0 : T.qR1 z=0
  · have hl0 := T.raw_label_zero_of_no_spoke9 h0
    change T.lR1 z=0 at hl0
    omega
  · have h1 : T.qR1 z=1 := by omega
    have hc := T.q1_raw_weight_cases9 F.cubic F.girth h1
    change T.lR1 z=1 ∨ T.lR1 z=2 at hc
    omega

include F in
theorem totals :
    (∑ z∈T.O9s,T.lR1 z)=10 ∧ (∑ z∈T.O9s,T.qR1 z)=9 := by
  have hl := T.raw_budget_exact9 F.cubic F.girth
  have hq := T.outside_spoke_degree_total9 F.cubic F.girth
  rw [F.spokes,F.direct] at hl hq
  change (∑ z∈T.O9s,T.lR1 z)+6=2*8 at hl
  change (∑ z∈T.O9s,T.qR1 z)+6+9=3*8 at hq
  exact ⟨by omega,by omega⟩

include F in
theorem unique_high {u v : V} (hu : u∈T.O9s) (hv : v∈T.O9s)
    (hlu : 2≤T.lR1 u) (hlv : 2≤T.lR1 v) :
    u=v := by
  have hsum : (∑ z∈T.O9s,(T.lR1 z-T.qR1 z))=1 := by
    have h : (∑ z∈T.O9s,(T.qR1 z+(T.lR1 z-T.qR1 z)))=∑ z∈T.O9s,T.lR1 z :=
      sum_congr rfl (fun z (_ : z∈T.O9s)=>
        Nat.add_sub_of_le (show T.qR1 z≤T.lR1 z from T.raw_label_ge_spokes9 z))
    rw [sum_add_distrib,F.totals.2,F.totals.1] at h
    omega
  by_contra hne
  have hle : (∑ z∈({u,v}:Finset V),(T.lR1 z-T.qR1 z))≤
      ∑ z∈T.O9s,(T.lR1 z-T.qR1 z) :=
    sum_le_sum_of_subset_of_nonneg (by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact hu
      · rw [mem_singleton] at hz
        rwa [hz]) (fun _ _ _=>Nat.zero_le _)
  rw [sum_pair hne,hsum] at hle
  have hqu := F.qcap hu
  have hqv := F.qcap hv
  omega

include F in
theorem two_quiet_children :
    ∃ y∈T.O9s,∃ z∈T.O9s,y≠z ∧
      T.lR1 y=1 ∧ T.lR1 z=1 ∧ T.qR1 y=1 ∧ T.qR1 z=1 ∧
      (T.spokePathLabels9 y).card=0 ∧ (T.spokePathLabels9 z).card=0 := by
  have hex : ∃ x∈T.X9s,degIn G T.C9s x=1 ∧ degIn G T.X9s x=0 := by
    by_contra hn
    have hlocal : ∀ x∈T.X9s,2≤degIn G T.C9s x+degIn G T.X9s x := by
      intro x hx
      have hp := T.spoke_cycle_positive9 hx
      have h : ¬(degIn G T.C9s x=1 ∧ degIn G T.X9s x=0) :=
        fun h=>hn ⟨x,hx,h⟩
      omega
    have h := sum_le_sum hlocal
    rw [sum_const,nsmul_eq_mul,sum_add_distrib,T.cycle9_spoke_incidence F.cubic F.girth,
      F.spokes,F.direct] at h
    omega
  obtain ⟨x,hx,hc,hd⟩ := hex
  have hp := T.spoke_degree_partition9 F.cubic F.girth hx
  rw [hc,hd] at hp
  have hcard : (G.neighborFinset x∩T.O9s).card=2 := by
    change 1+0+(G.neighborFinset x∩T.O9s).card=3 at hp
    omega
  obtain ⟨y,z,hyz,hs⟩ := card_eq_two.mp hcard
  have hy : y∈G.neighborFinset x∩T.O9s := by rw [hs]; simp
  have hz : z∈G.neighborFinset x∩T.O9s := by rw [hs]; simp
  have facts : ∀ w∈G.neighborFinset x∩T.O9s,
      T.lR1 w=1 ∧ T.qR1 w=1 ∧ (T.spokePathLabels9 w).card=0 := by
    intro w hw
    obtain ⟨he,ho⟩ := mem_inter.mp hw
    have hxy := (G.mem_neighborFinset _ _).mp he
    have hm : x∈G.neighborFinset w∩T.X9s :=
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxy.symm,hx⟩
    have hq0 : 0<T.qR1 w := card_pos.mpr ⟨x,hm⟩
    have hq := F.qcap ho
    have h1 : T.qR1 w=1 := by omega
    have hsize : (G.neighborFinset w∩T.X9s).card=1 := h1
    have hset : G.neighborFinset w∩T.X9s={x} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) (by rw [hsize,card_singleton])).symm
    have hl := T.q1_raw_weight9 F.cubic F.girth hset
    have hp := T.q1_path_labels9 hset
    change T.lR1 w=degIn G T.C9s x at hl
    rw [hc] at hl
    rw [hp]
    exact ⟨hl,h1,T.raw_label_zero_of_no_spoke9 hd⟩
  obtain ⟨hyl,hyq,hyp⟩ := facts y hy
  obtain ⟨hzl,hzq,hzp⟩ := facts z hz
  exact ⟨y,(mem_inter.mp hy).2,z,(mem_inter.mp hz).2,hyz,hyl,hzl,hyq,hzq,hyp,hzp⟩

end EightSpokeThreeContext

namespace EightSpokeThreeContext
variable {T}
variable (F : EightSpokeThreeContext T)

include F in
theorem quiet_has_positive {u : V} (hu : u∈T.O9s)
    (hlu : T.lR1 u=1) (hqu : T.qR1 u=1)
    (hpu : (T.spokePathLabels9 u).card=0) :
    0<T.massR1 u := by
  by_contra! hn
  have hzero : T.massR1 u=0 := by omega
  have hdeg := T.active_degree_partition9 F.cubic F.girth (mem_sdiff.mp hu).1
  rw [T.outside_no_cycle9 hu,zero_add] at hdeg
  change T.qR1 u+(G.neighborFinset u∩T.O9s).card=3 at hdeg
  have hcard : (G.neighborFinset u∩T.O9s).card=2 := by omega
  obtain ⟨a,b,hab,hpair⟩ := card_eq_two.mp hcard
  have ha : a∈G.neighborFinset u∩T.O9s := by rw [hpair]; simp
  have hb : b∈G.neighborFinset u∩T.O9s := by rw [hpair]; simp
  have find_high : ∀ v∈G.neighborFinset u∩T.O9s,
      ∃ w∈G.neighborFinset v∩T.O9s,2≤T.lR1 w := by
    intro v hv
    obtain ⟨he,hvO⟩ := mem_inter.mp hv
    have huv := (G.mem_neighborFinset _ _).mp he
    have hle := single_le_sum (f:=T.lR1) (fun _ _=>Nat.zero_le _) hv
    change T.lR1 v≤T.massR1 u at hle
    have hlv : T.lR1 v=0 := by omega
    have hqv : T.qR1 v≤T.lR1 v := T.raw_label_ge_spokes9 v
    have hq0 : T.qR1 v=0 := by omega
    have hpv := T.q0_path_zero9 hq0
    change (T.spokePathLabels9 v).card=0 at hpv
    have hprice := T.outer9_edge_price F.noFar hu hvO huv
    change 5≤(T.lR1 u+T.massR1 u+(T.spokePathLabels9 u).card)+
      (T.lR1 v+T.massR1 v+(T.spokePathLabels9 v).card) at hprice
    rw [hlu,hzero,hpu,hlv,hpv] at hprice
    by_contra! H
    have hsum := sum_le_sum (fun w (hw : w∈G.neighborFinset v∩T.O9s)=>
      (by have h := H w hw; omega : T.lR1 w≤(1:ℕ)))
    rw [sum_const,nsmul_eq_mul,mul_one] at hsum
    change T.massR1 v≤degIn G T.O9s v at hsum
    have hvd := T.outside9_degree_le F.cubic hvO
    omega
  obtain ⟨h1,hh1,h1l⟩ := find_high a ha
  obtain ⟨h2,hh2,h2l⟩ := find_high b hb
  have hH := F.unique_high (mem_inter.mp hh1).2 (mem_inter.mp hh2).2 h1l h2l
  subst h2
  have hua := (G.mem_neighborFinset _ _).mp (mem_inter.mp ha).1
  have hub := (G.mem_neighborFinset _ _).mp (mem_inter.mp hb).1
  have hah := (G.mem_neighborFinset _ _).mp (mem_inter.mp hh1).1
  have hbh := (G.mem_neighborFinset _ _).mp (mem_inter.mp hh2).1
  have hne : u≠h1 := by
    intro h
    rw [←h,hlu] at h1l
    omega
  let p : G.Walk u h1 := .cons hua (.cons hah .nil)
  let q : G.Walk u h1 := .cons hub (.cons hbh .nil)
  have hp : p.IsPath := by simp [p,Walk.isPath_def,hua.ne,hah.ne,hne]
  have hq : q.IsPath := by simp [q,Walk.isPath_def,hub.ne,hbh.ne,hne]
  have hpq := short_paths_unique_g6 G F.girth hp hq (by change 2+2≤5; decide)
  have hs := congrArg Walk.support hpq
  exact hab (by simpa [p,q] using hs)

include F in
theorem contradiction : False := by
  obtain ⟨u,hu,v,hv,hne,hlu,hlv,hqu,hqv,hpu,hpv⟩ := F.two_quiet_children
  have hmu := F.quiet_has_positive hu hlu hqu hpu
  have hmv := F.quiet_has_positive hv hlv hqv hpv
  let f := fun z : V=>T.qR1 z*T.massR1 z
  have hsum : (∑ z∈T.O9s,f z)≤2 := F.small_slack.1
  have hpair : f u+f v≤2 := by
    have hh : (∑ z∈({u,v}:Finset V),f z)≤∑ z∈T.O9s,f z :=
      sum_le_sum_of_subset_of_nonneg (by
        intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact hu
        · rw [mem_singleton] at hz
          rwa [hz]) (fun _ _ _=>Nat.zero_le _)
    rw [sum_pair hne] at hh
    omega
  have hMass : T.massR1 u=1 ∧ T.massR1 v=1 := by
    change T.qR1 u*T.massR1 u+T.qR1 v*T.massR1 v≤2 at hpair
    rw [hqu,hqv,one_mul,one_mul] at hpair
    omega
  have hex : ∃ w∈G.neighborFinset u∩T.O9s,0<T.lR1 w := by
    by_contra! hh
    have h0 : T.massR1 u=0 := sum_eq_zero (fun w hw=>by have h := hh w hw; omega)
    omega
  obtain ⟨w,hw,hwl⟩ := hex
  have huw := (G.mem_neighborFinset _ _).mp (mem_inter.mp hw).1
  have hwO := (mem_inter.mp hw).2
  have hwq0 : T.qR1 w≠0 := by
    intro h
    have h0 : T.lR1 w=0 := T.raw_label_zero_of_no_spoke9 h
    omega
  have hwq : T.qR1 w=1 := by have h := F.qcap hwO; omega
  have hwm : 0<T.massR1 w := by
    have hm : u∈G.neighborFinset w∩T.O9s :=
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr huw.symm,hu⟩
    have hle := single_le_sum (f:=T.lR1) (fun _ _=>Nat.zero_le _) hm
    change T.lR1 u≤T.massR1 w at hle
    omega
  have hwv : w=v := by
    by_contra h
    have hwne : w≠u := huw.ne.symm
    have hsub : ({w,u,v}:Finset V)⊆T.O9s := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> assumption
    have hh := sum_le_sum_of_subset_of_nonneg (f:=f) hsub (fun _ _ _=>Nat.zero_le _)
    rw [sum_insert (by simp [hwne,h]),sum_pair hne] at hh
    change T.qR1 w*T.massR1 w+(T.qR1 u*T.massR1 u+T.qR1 v*T.massR1 v)≤_ at hh
    rw [hwq,hqu,hqv,one_mul,one_mul,one_mul,hMass.1,hMass.2] at hh
    omega
  subst w
  have hprice := T.outer9_edge_price F.noFar hu hv huw
  change 5≤(T.lR1 u+T.massR1 u+(T.spokePathLabels9 u).card)+
    (T.lR1 v+T.massR1 v+(T.spokePathLabels9 v).card) at hprice
  rw [hlu,hlv,hMass.1,hMass.2,hpu,hpv] at hprice
  omega

end EightSpokeThreeContext

theorem eight_spoke_no_three_direct9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) (hs : T.X9s.card=8) :
    (∑ x∈T.X9s,degIn G T.X9s x)≠6 := by
  intro hd
  exact (EightSpokeThreeContext.mk hc hg hm hf hs hd).contradiction

#print axioms EightSpokeThreeContext.small_slack
#print axioms EightSpokeThreeContext.qcap
#print axioms EightSpokeThreeContext.lcap
#print axioms EightSpokeThreeContext.totals
#print axioms EightSpokeThreeContext.unique_high
#print axioms EightSpokeThreeContext.two_quiet_children
#print axioms EightSpokeThreeContext.quiet_has_positive
#print axioms EightSpokeThreeContext.contradiction
#print axioms eight_spoke_no_three_direct9
end Cycle9Frame
end Erdos934Subcubic
