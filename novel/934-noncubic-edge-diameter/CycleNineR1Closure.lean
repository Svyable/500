/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Final seven-spoke single-shared-child incidence contradiction,
using the actual arc and neighborhood lemmas.
-/
import CycleNineR1Blank
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
variable (T : Cycle9Frame G)

theorem indicator_sum_R1 {S : Finset V} (hS : S⊆T.Z9s) (k : ℕ) :
    (∑ z∈T.Z9s,if z∈S then k else 0)=k*S.card := by
  rw [←sum_filter]
  have he : T.Z9s.filter (fun z=>z∈S)=S := by
    ext z
    exact ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨hS h,h⟩⟩
  rw [he,sum_const,nsmul_eq_mul]
  simp [Nat.mul_comm]

def LLNonmark_R1 : Finset V :=
  T.L9s.filter fun u=>u∉T.markedR1 ∧ 0<T.dL1 u

namespace R1Context9
variable {T} (F : T.R1Context9)
include F

theorem blank_lower_loc {z : V} (hz : z∈T.Z9s) :
    4≤T.massR1 z+T.dZ1 z+(if z∈T.lowA_R1 then 1 else 0)+
      (if z∈T.lowB_R1 then 1 else 0) := by
  have hd := F.blank_degree hz
  have hcap := F.blank_degree_le_two hz
  have hM := T.mass_ge_dL_R1 z
  by_cases h0 : T.dZ1 z=0
  · by_cases h3 : T.massR1 z=3
    · have hA : z∈T.lowA_R1 := mem_filter.mpr ⟨hz,h0,h3⟩
      rw [ite_eq_left hA]
      omega
    · omega
  · by_cases h1 : T.dZ1 z=1
    · by_cases h2 : T.massR1 z=2
      · have hB : z∈T.lowB_R1 := mem_filter.mpr ⟨hz,h1,h2⟩
        rw [ite_eq_left hB]
        omega
      · omega
    · have h2 : T.dZ1 z=2 := by omega
      have hM2 := (F.degree2_blank_high hz h2).1
      omega

theorem blank_strong_loc {z : V} (_hz : z∈T.Z9s) :
    (if z∈T.lowA_R1 then 1 else 0)+(if z∈T.lowB_R1 then 2 else 0)
      ≤degIn G T.strongR1 z := by
  by_cases ha : z∈T.lowA_R1
  · have hb : z∉T.lowB_R1 := by
      intro hb
      have h0 := (mem_filter.mp ha).2.1
      have h1 := (mem_filter.mp hb).2.1
      omega
    rw [ite_eq_left ha,ite_eq_right hb,add_zero]
    exact F.lowA_strong ha
  · rw [ite_eq_right ha,zero_add]
    by_cases hb : z∈T.lowB_R1
    · rw [ite_eq_left hb]
      exact F.lowB_strong hb
    · rw [ite_eq_right hb]
      exact Nat.zero_le _

theorem lowB_zero_H :
    T.lowB_R1.card=0 ∧ T.H_R1=T.lowA_R1.card := by
  classical
  have hA : T.lowA_R1⊆T.Z9s := filter_subset _ _
  have hB : T.lowB_R1⊆T.Z9s := filter_subset _ _
  have h1 := sum_le_sum (fun z hz=>F.blank_lower_loc hz)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at h1
  rw [F.card_counts.2.2,T.indicator_sum_R1 hA 1,T.indicator_sum_R1 hB 1] at h1
  simp only [one_mul] at h1
  change 5*4≤(∑ z∈T.Z9s,T.massR1 z)+T.ZZ_R1+T.lowA_R1.card+T.lowB_R1.card at h1
  have h2 := sum_le_sum (fun z hz=>F.blank_strong_loc hz)
  rw [sum_add_distrib,T.indicator_sum_R1 hA 1,T.indicator_sum_R1 hB 2,one_mul] at h2
  have h3 := F.strong_budget
  have hmass := F.blank_mass_balance
  have hE := F.E_ZZ_relation
  omega

theorem blank_baseline_eq {z : V} (hz : z∈T.Z9s) :
    T.massR1 z+T.dZ1 z+(if z∈T.lowA_R1 then 1 else 0)=4 := by
  classical
  have hB0 := F.lowB_zero_H.1
  have hB : T.lowB_R1=∅ := card_eq_zero.mp hB0
  have hH := F.lowB_zero_H.2
  have hA : T.lowA_R1⊆T.Z9s := filter_subset _ _
  let f := fun z : V=>T.massR1 z+T.dZ1 z+(if z∈T.lowA_R1 then 1 else 0)
  have hloc : ∀ z∈T.Z9s,4≤f z := by
    intro z hz
    have h := F.blank_lower_loc hz
    rw [hB] at h
    simpa [f] using h
  have hsum : (∑ z∈T.Z9s,f z)=20 := by
    change (∑ z∈T.Z9s,(T.massR1 z+T.dZ1 z+(if z∈T.lowA_R1 then 1 else 0)))=20
    rw [sum_add_distrib,sum_add_distrib,T.indicator_sum_R1 hA 1,one_mul]
    change (∑ z∈T.Z9s,T.massR1 z)+T.ZZ_R1+T.lowA_R1.card=20
    have hmass := F.blank_mass_balance
    have hE := F.E_ZZ_relation
    omega
  have hge := hloc z hz
  change f z=4
  by_contra h
  have hlt : 4<f z := by omega
  have hs := sum_lt_sum hloc ⟨z,hz,hlt⟩
  rw [sum_const,nsmul_eq_mul,F.card_counts.2.2,hsum] at hs
  omega

theorem blank_classes {z : V} (hz : z∈T.Z9s) :
    (z∈T.lowA_R1 ∧ z∉T.ordC_R1 ∧ z∉T.deg1Z_R1 ∧ z∉T.deg2Z_R1) ∨
    (z∉T.lowA_R1 ∧ z∈T.ordC_R1 ∧ z∉T.deg1Z_R1 ∧ z∉T.deg2Z_R1) ∨
    (z∉T.lowA_R1 ∧ z∉T.ordC_R1 ∧ z∈T.deg1Z_R1 ∧ z∉T.deg2Z_R1) ∨
    (z∉T.lowA_R1 ∧ z∉T.ordC_R1 ∧ z∉T.deg1Z_R1 ∧ z∈T.deg2Z_R1) := by
  have h := F.blank_baseline_eq hz
  have hcap := F.blank_degree_le_two hz
  by_cases h0 : T.dZ1 z=0
  · have hn1 : z∉T.deg1Z_R1 := fun he=>by have h' := (mem_filter.mp he).2; omega
    have hn2 : z∉T.deg2Z_R1 := fun he=>by have h' := (mem_filter.mp he).2; omega
    by_cases hA : z∈T.lowA_R1
    · have hM := (mem_filter.mp hA).2.2
      have hC : z∉T.ordC_R1 := fun he=>by have h' := (mem_filter.mp he).2.2; omega
      exact Or.inl ⟨hA,hC,hn1,hn2⟩
    · rw [ite_eq_right hA] at h
      have hM : T.massR1 z=4 := by omega
      exact Or.inr (Or.inl ⟨hA,mem_filter.mpr ⟨hz,h0,hM⟩,hn1,hn2⟩)
  · have hA : z∉T.lowA_R1 := fun he=>h0 (mem_filter.mp he).2.1
    have hC : z∉T.ordC_R1 := fun he=>h0 (mem_filter.mp he).2.1
    by_cases h1 : T.dZ1 z=1
    · have hn2 : z∉T.deg2Z_R1 := fun he=>by have h' := (mem_filter.mp he).2; omega
      exact Or.inr (Or.inr (Or.inl ⟨hA,hC,mem_filter.mpr ⟨hz,h1⟩,hn2⟩))
    · have h2 : T.dZ1 z=2 := by omega
      exact Or.inr (Or.inr (Or.inr ⟨hA,hC,fun he=>h1 (mem_filter.mp he).2,
        mem_filter.mpr ⟨hz,h2⟩⟩))

theorem deg1_mass_three {z : V} (hz : z∈T.deg1Z_R1) : T.massR1 z=3 := by
  have h1 := (mem_filter.mp hz).2
  have hA : z∉T.lowA_R1 := fun h=>by have h0 := (mem_filter.mp h).2.1; omega
  have he := F.blank_baseline_eq (mem_filter.mp hz).1
  rw [ite_eq_right hA,h1] at he
  omega

theorem class_counts :
    T.lowA_R1.card+T.ordC_R1.card+T.deg1Z_R1.card+T.deg2Z_R1.card=5 ∧
    T.ZZ_R1=T.deg1Z_R1.card+2*T.deg2Z_R1.card := by
  classical
  have hA : T.lowA_R1⊆T.Z9s := filter_subset _ _
  have hC : T.ordC_R1⊆T.Z9s := filter_subset _ _
  have h1 : T.deg1Z_R1⊆T.Z9s := filter_subset _ _
  have h2 : T.deg2Z_R1⊆T.Z9s := filter_subset _ _
  have hloc : ∀ z∈T.Z9s,
      (if z∈T.lowA_R1 then 1 else 0)+(if z∈T.ordC_R1 then 1 else 0)+
      (if z∈T.deg1Z_R1 then 1 else 0)+(if z∈T.deg2Z_R1 then 1 else 0)=1 := by
    intro z hz
    rcases F.blank_classes hz with ⟨ha,hc,h1,h2⟩|⟨ha,hc,h1,h2⟩|⟨ha,hc,h1,h2⟩|⟨ha,hc,h1,h2⟩
    · simp [ha,hc,h1,h2]
    · simp [ha,hc,h1,h2]
    · simp [ha,hc,h1,h2]
    · simp [ha,hc,h1,h2]
  have hs := sum_congr rfl hloc
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hs
  rw [T.indicator_sum_R1 hA 1,T.indicator_sum_R1 hC 1,T.indicator_sum_R1 h1 1,T.indicator_sum_R1 h2 1,
    F.card_counts.2.2] at hs
  simp only [one_mul] at hs
  have hdloc : ∀ z∈T.Z9s,T.dZ1 z=
      (if z∈T.deg1Z_R1 then 1 else 0)+(if z∈T.deg2Z_R1 then 2 else 0) := by
    intro z hz
    rcases F.blank_classes hz with ⟨ha,hc,h1,h2⟩|⟨ha,hc,h1,h2⟩|⟨ha,hc,h1,h2⟩|⟨ha,hc,h1,h2⟩
    · rw [(mem_filter.mp ha).2.1,ite_eq_right h1,ite_eq_right h2]
    · rw [(mem_filter.mp hc).2.1,ite_eq_right h1,ite_eq_right h2]
    · rw [(mem_filter.mp h1).2,ite_eq_left h1,ite_eq_right h2]
    · rw [(mem_filter.mp h2).2,ite_eq_right h1,ite_eq_left h2]
  have hd := sum_congr rfl hdloc
  rw [sum_add_distrib,T.indicator_sum_R1 h1 1,T.indicator_sum_R1 h2 2,one_mul] at hd
  exact ⟨hs,hd⟩

theorem marked_demand_global :
    3*T.lowA_R1.card+T.ordC_R1.card+T.deg1Z_R1.card≤
      ∑ z∈T.Z9s,degIn G T.markedR1 z := by
  classical
  have hA : T.lowA_R1⊆T.Z9s := filter_subset _ _
  have hC : T.ordC_R1⊆T.Z9s := filter_subset _ _
  have h1 : T.deg1Z_R1⊆T.Z9s := filter_subset _ _
  have hloc : ∀ z∈T.Z9s,
      (if z∈T.lowA_R1 then 3 else 0)+(if z∈T.ordC_R1 then 1 else 0)+
      (if z∈T.deg1Z_R1 then 1 else 0)≤degIn G T.markedR1 z := by
    intro z hz
    rcases F.blank_classes hz with ⟨ha,hc,h1,h2⟩|⟨ha,hc,h1,h2⟩|⟨ha,hc,h1,h2⟩|⟨ha,hc,h1,h2⟩
    · simpa [ha,hc,h1] using F.lowA_marked ha
    · have hp := F.ordC_marked hc
      have hp' : 1≤degIn G T.markedR1 z := by omega
      simpa [ha,hc,h1] using hp'
    · have hp := F.deg1_baseline_marked hz (mem_filter.mp h1).2 (F.deg1_mass_three h1)
      have hp' : 1≤degIn G T.markedR1 z := by omega
      simpa [ha,hc,h1] using hp'
    · simp [ha,hc,h1]
  have hs := sum_le_sum hloc
  rw [sum_add_distrib,sum_add_distrib,T.indicator_sum_R1 hA 3,T.indicator_sum_R1 hC 1,
    T.indicator_sum_R1 h1 1,one_mul,one_mul] at hs
  exact hs

theorem r1_scalar_cut :
    T.lowA_R1.card=0 ∧ T.H_R1=0 ∧ T.deg2Z_R1.card=0 ∧ T.ordC_R1.card≤1 := by
  have h0 := F.lowB_zero_H
  have hclass := F.class_counts
  have hd := F.marked_demand_global
  have hb := F.marked_budget
  have he := F.E_ZZ_relation
  have hh2 := F.h2_budget
  omega

end R1Context9

/-- An odd set of five vertices cannot have a fixed-point-free
involution. The graph proof below derives such a map, rather
than assuming arbitrary parity of an outside-degree sum. -/
theorem no_involution5_R1 :
    ∀ f : Fin 5→Fin 5,(∀ i,f i≠i)→(∀ i,f (f i)=i)→False := by decide +kernel

namespace R1Context9
variable {T} (F : T.R1Context9)
include F

theorem not_all_deg1_blank : T.deg1Z_R1.card≠5 := by
  classical
  intro h5
  have hsub : T.deg1Z_R1⊆T.Z9s := filter_subset _ _
  have he : T.deg1Z_R1=T.Z9s := Finset.eq_of_subset_of_card_le hsub (by rw [h5,F.card_counts.2.2])
  let e : Fin 5 ≃ ↥T.Z9s := (Finset.equivFinOfCardEq F.card_counts.2.2).symm
  have hcard : ∀ i : Fin 5,(T.nZ_R1 (e i : V)).card=1 := by
    intro i
    have hm : (e i : V)∈T.deg1Z_R1 := by rw [he]; exact (e i).property
    exact (mem_filter.mp hm).2
  have hex : ∀ i : Fin 5,∃ w : V,w∈T.nZ_R1 (e i : V) := by
    intro i
    exact card_pos.mp (by rw [hcard i]; decide : 0<(T.nZ_R1 (e i : V)).card)
  choose w hw using hex
  let f := fun i : Fin 5=>e.symm ⟨w i,(mem_inter.mp (hw i)).2⟩
  have hF : ∀ i : Fin 5,(e (f i) : V)=w i := by intro i; simp [f]
  have hne : ∀ i : Fin 5,f i≠i := by
    intro i h
    have hadj := (G.mem_neighborFinset _ _).mp (mem_inter.mp (hw i)).1
    exact hadj.ne ((hF i).symm.trans (congrArg (fun s : Fin 5=>(e s : V)) h)).symm
  have hinv : ∀ i : Fin 5,f (f i)=i := by
    intro i
    obtain ⟨x,hx⟩ := card_eq_one.mp (hcard (f i))
    have h1 := hw (f i)
    have hp := (G.mem_neighborFinset _ _).mp (mem_inter.mp (hw i)).1
    have h2 : (e i : V)∈T.nZ_R1 (e (f i) : V) := by
      rw [hF i]
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hp.symm,(e i).property⟩
    rw [hx,mem_singleton] at h1 h2
    have h3 : (e (f (f i)) : V)=(e i : V) := (hF (f i)).trans (h1.trans h2.symm)
    exact e.injective (Subtype.ext h3)
  exact no_involution5_R1 f hne hinv

theorem final_counts :
    T.ordC_R1.card=1 ∧ T.deg1Z_R1.card=4 ∧ T.E_R1=10 ∧ T.H_R1=0 ∧ T.markedR1.card=5 := by
  obtain ⟨hA,hH,h2,hC⟩ := F.r1_scalar_cut
  have hclass := F.class_counts
  have hn := F.not_all_deg1_blank
  have he := F.E_ZZ_relation
  have hd := F.marked_demand_global
  have hb := F.marked_budget
  have hmark := degIn_symm G T.Z9s T.markedR1
  rw [sum_congr rfl (fun x hx=>F.marked_dZ hx),sum_const,nsmul_eq_mul,mul_one] at hmark
  have hmark' : (∑ z∈T.Z9s,degIn G T.markedR1 z)=T.markedR1.card := hmark
  rw [hmark'] at hd hb
  omega

theorem every_nonmark_LL_neighbor {u : V} (hu : u∈T.L9s) (hn : u∉T.markedR1) :
    G.neighborFinset u∩T.L9s⊆T.markedR1 := by
  classical
  have hloc : ∀ z∈T.L9s,
      (if z∈T.markedR1 then T.dL1 z else 0)+degIn G T.markedR1 z≤T.dL1 z := by
    intro z hz
    by_cases hm : z∈T.markedR1
    · have he : G.neighborFinset z∩T.markedR1=∅ := by
        ext w
        simp only [mem_inter,G.mem_neighborFinset]
        constructor
        · rintro ⟨h,hw⟩
          exact (F.no_marked_edge hm hw h).elim
        · intro h; simp at h
      have h0 : degIn G T.markedR1 z=0 := by unfold degIn; rw [he]; rfl
      rw [ite_eq_left hm,h0,add_zero]
    · rw [ite_eq_right hm,zero_add]
      exact degIn_le G _ _ _ T.marked_subset_R1
  have hsum : (∑ z∈T.L9s,((if z∈T.markedR1 then T.dL1 z else 0)+degIn G T.markedR1 z))=T.E_R1 := by
    rw [sum_add_distrib,←sum_filter]
    have hset : T.L9s.filter (fun z=>z∈T.markedR1)=T.markedR1 := by
      ext z
      exact ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨T.marked_subset_R1 h,h⟩⟩
    rw [hset,sum_congr rfl (fun z hz=>F.marked_dL hz),sum_const,nsmul_eq_mul,mul_one]
    have he := degIn_symm G T.L9s T.markedR1
    rw [sum_congr rfl (fun z hz=>F.marked_dL hz),sum_const,nsmul_eq_mul,mul_one] at he
    rw [he,F.final_counts.2.2.2.2,F.final_counts.2.2.1]
    norm_num
  have heq : (if u∈T.markedR1 then T.dL1 u else 0)+degIn G T.markedR1 u=T.dL1 u := by
    have hle := hloc u hu
    by_contra he
    have hlt : (if u∈T.markedR1 then T.dL1 u else 0)+degIn G T.markedR1 u<T.dL1 u := by omega
    have hs := sum_lt_sum hloc ⟨u,hu,hlt⟩
    rw [hsum] at hs
    exact (lt_irrefl _ hs)
  rw [ite_eq_right hn,zero_add] at heq
  have hsub : G.neighborFinset u∩T.markedR1⊆G.neighborFinset u∩T.L9s := by
    intro w hw
    exact mem_inter.mpr ⟨(mem_inter.mp hw).1,T.marked_subset_R1 (mem_inter.mp hw).2⟩
  have hcard : (G.neighborFinset u∩T.L9s).card≤(G.neighborFinset u∩T.markedR1).card := by
    change T.dL1 u≤degIn G T.markedR1 u
    omega
  have he := Finset.eq_of_subset_of_card_le hsub hcard
  intro y hy
  rw [←he] at hy
  exact (mem_inter.mp hy).2

theorem nonmark_active_dL {u : V} (hu : u∈LLNonmark_R1 T) : T.dL1 u=2 := by
  obtain ⟨huL,huN,huP⟩ := mem_filter.mp hu
  have hcap := F.lcap (T.L_outer_R1 huL)
  have hpos := T.L_lpos_R1 huL
  have hl : T.lR1 u=1 := by
    by_contra hn
    have h2 : T.lR1 u=2 := by omega
    have huH : u∈T.highR1 := mem_filter.mpr ⟨huL,h2⟩
    have hle := single_le_sum (f:=fun u=>T.dL1 u) (fun _ _=>Nat.zero_le _) huH
    change T.dL1 u≤T.H_R1 at hle
    rw [F.final_counts.2.2.2.1] at hle
    omega
  have hd := F.single_d2 huL hl
  have hp := T.degLZ_R1 u
  by_contra! h
  have hdL : T.dL1 u=1 := by omega
  have hdZ : 0<T.dZ1 u := by omega
  exact huN (F.marked_of_neighbors huL hl huP hdZ)

theorem marked_even_contradiction : False := by
  classical
  let A := LLNonmark_R1 T
  have hmark : ∀ u∈T.markedR1,degIn G A u=1 := by
    intro u hu
    have he : G.neighborFinset u∩A=G.neighborFinset u∩T.L9s := by
      ext v
      simp only [mem_inter]
      constructor
      · intro h
        exact ⟨h.1,(mem_filter.mp h.2).1⟩
      · intro h
        have hp := (G.mem_neighborFinset _ _).mp h.1
        have hn : v∉T.markedR1 := fun hv=>F.no_marked_edge hu hv hp
        have hvP : 0<T.dL1 v := card_pos.mpr ⟨u,mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr hp.symm,T.marked_subset_R1 hu⟩⟩
        exact ⟨h.1,mem_filter.mpr ⟨h.2,hn,hvP⟩⟩
    unfold degIn
    rw [he]
    exact F.marked_dL hu
  have hA : ∀ u∈A,degIn G T.markedR1 u=2 := by
    intro u hu
    obtain ⟨huL,huN,_⟩ := mem_filter.mp hu
    have hm := F.every_nonmark_LL_neighbor huL huN
    have he : G.neighborFinset u∩T.markedR1=G.neighborFinset u∩T.L9s := by
      ext v
      simp only [mem_inter]
      exact ⟨fun h=>⟨h.1,T.marked_subset_R1 h.2⟩,fun h=>⟨h.1,hm (mem_inter.mpr h)⟩⟩
    unfold degIn
    rw [he]
    exact F.nonmark_active_dL hu
  have hs := degIn_symm G T.markedR1 A
  rw [sum_congr rfl hmark,sum_congr rfl hA,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,
    F.final_counts.2.2.2.2] at hs
  omega

/-- Actual canonical r1 configuration is impossible. -/
theorem no_r1_canonical9 : False := F.marked_even_contradiction

end R1Context9

theorem cycle_image_permute_R1 (f : Fin 9→V) (σ : Fin 9→Fin 9)
    (hs : Function.Surjective σ) :
    (univ : Finset (Fin 9)).image (fun i=>f (σ i))=univ.image f := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨σ i,mem_univ _,rfl⟩
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj⟩ := hs i
    exact mem_image.mpr ⟨j,mem_univ _,congrArg f hj⟩

theorem rotate_sets_R1 (r : Fin 9) :
    (T.rotate9 r).C9s=T.C9s ∧ (T.rotate9 r).X9s=T.X9s := by
  have hs : Function.Surjective (fun i : Fin 9=>i+r) := by
    intro i
    exact ⟨i-r,(by decide : ∀ i r : Fin 9,i-r+r=i) i r⟩
  exact ⟨cycle_image_permute_R1 T.C (fun i=>i+r) hs,
    cycle_image_permute_R1 T.X (fun i=>i+r) hs⟩

theorem reflect_sets_R1 (r : Fin 9) :
    (T.reflect9 r).C9s=T.C9s ∧ (T.reflect9 r).X9s=T.X9s := by
  have hs : Function.Surjective (fun i : Fin 9=>r-i) := by
    intro i
    exact ⟨r-i,(by decide : ∀ i r : Fin 9,r-(r-i)=i) i r⟩
  exact ⟨cycle_image_permute_R1 T.C (fun i=>r-i) hs,
    cycle_image_permute_R1 T.X (fun i=>r-i) hs⟩

theorem canonical_sets_R1 (hc : CubicOnSupport G) (hg : GirthSix G) :
    ∃ T' : Cycle9Frame G,mask9 T'.DoubleSet∈reps9 ∧ T'.C9s=T.C9s ∧ T'.X9s=T.X9s := by
  obtain ⟨r,b,h⟩ := dihedral9_canonical T.DoubleSet (T.doubleSet_sparse hc hg)
  cases b
  · refine ⟨T.rotate9 (-r),?_,T.rotate_sets_R1 (-r)⟩
    rw [T.rotate9_double,(by decide : ∀ r : Fin 9,-(-r)=r) r]
    exact h
  · refine ⟨T.reflect9 (r+4),?_,T.reflect_sets_R1 (r+4)⟩
    rw [T.reflect9_double,(by decide : ∀ r : Fin 9,r+4-4=r) r]
    exact h

/-- Actual r1 exclusion, without a canonical-coordinate premise.
Only a rotation or reflection of the indexing of the same
cycle and spoke vertex sets is used. -/
theorem no_r1_48_9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) (hs : T.X9s.card=7)
    (hzero : (∑ x∈T.X9s,degIn G T.X9s x)=0)
    (hq2 : (T.O9s.filter fun z=>T.qR1 z=2).card=1) : False := by
  obtain ⟨T',hcanon,hC,hX⟩ := T.canonical_sets_R1 hc hg
  have hCX : T'.CX9=T.CX9 := by
    change T'.C9s∪T'.X9s=T.C9s∪T.X9s
    rw [hC,hX]
  have hO : T'.O9s=T.O9s := by unfold O9s; rw [hCX]
  have F : T'.R1Context9 := by
    refine ⟨hc,hg,hm,hf,?_,?_,?_,hcanon⟩
    · rw [hX]; exact hs
    · rw [hX]; exact hzero
    · change (T'.O9s.filter fun z=>degIn G T'.X9s z=2).card=1
      rw [hO,hX]
      exact hq2
  exact F.no_r1_canonical9

#print axioms no_r1_48_9
#print axioms R1Context9.lowB_zero_H
#print axioms R1Context9.blank_baseline_eq
#print axioms R1Context9.class_counts
#print axioms R1Context9.marked_demand_global
#print axioms R1Context9.r1_scalar_cut
#print axioms R1Context9.not_all_deg1_blank
#print axioms R1Context9.final_counts
#print axioms R1Context9.every_nonmark_LL_neighbor
#print axioms R1Context9.nonmark_active_dL
#print axioms R1Context9.no_r1_canonical9
end Cycle9Frame
end Erdos934Subcubic
