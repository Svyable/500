/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual full vertex chart and optimistic-row far-pair certificate.
The optimistic PB edges are all allowed cross-row memberships; actual
edges are included, not asserted equal to the optimistic graph. -/
import CycleNineM9T3EdgeCounts
import C9Loss4NativeFarWitness
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false

theorem row_addEdges_length934 (g : C9Loss4.Graph) (es : List C9Loss4.Edge) :
    (C9Loss4.addEdges g es).length=g.length := by
  induction es generalizing g with
  | nil => rfl
  | cons e es ih =>
    change (C9Loss4.addEdges (C9Loss4.addEdge g e.1 e.2) es).length=g.length
    rw [ih]
    simp [C9Loss4.addEdge]

namespace Cycle9Frame
namespace NineSpokeThreeContext
namespace NativeCoreContext
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} {F : NineSpokeThreeContext T}
variable (K : NativeCoreContext F)
include K

noncomputable abbrev off := 18+C9NineThree.P K.localFrame

theorem off_eq : K.off=K.n := by
  change 18+F.nativeParents.length=18+K.xs.length
  rw [K.len_parents]

theorem off_plus_Z : K.off+C9NineThree.Z K.localFrame=32 := by
  change 18+F.nativeParents.length+(14-F.nativeParents.length)=32
  have h := K.len_parents
  have hlen := K.lengthEq
  omega

noncomputable def fullLab (K : NativeCoreContext F) (a : Nat) : V :=
  if a<K.off then K.lab a else blankLab T (a-K.off)

theorem fullLab_active {a : Nat} (ha : a<K.n) : K.fullLab a=K.lab a := by
  have ha' : a<K.off := by rw [K.off_eq];exact ha
  simp [fullLab,ha']

theorem fullLab_blank (b : Nat) : K.fullLab (K.off+b)=blankLab T b := by
  have hn : ¬K.off+b<K.off := by omega
  have h : K.off+b-K.off=b := by omega
  simp [fullLab,hn,h]

theorem fullLab_inj {a b : Nat} (ha : a<32) (hb : b<32)
    (h : K.fullLab a=K.fullLab b) : a=b := by
  have he := K.off_eq
  have hz := K.off_plus_Z
  by_cases ha' : a<K.off <;> by_cases hb' : b<K.off
  · rw [K.fullLab_active (by omega),K.fullLab_active (a:=b) (by omega)] at h
    exact K.lab_inj (by omega) (by omega) h
  · have hbe : b=K.off+(b-K.off) := by omega
    have hzb : b-K.off<C9NineThree.Z K.localFrame := by omega
    rw [K.fullLab_active (by omega),hbe,K.fullLab_blank] at h
    exact (K.active_not_blank (by omega) (K.blankLab_mem hzb) h).elim
  · have hae : a=K.off+(a-K.off) := by omega
    have hza : a-K.off<C9NineThree.Z K.localFrame := by omega
    rw [hae,K.fullLab_blank,K.fullLab_active (by omega)] at h
    exact (K.active_not_blank (by omega) (K.blankLab_mem hza) h.symm).elim
  · have hae : a=K.off+(a-K.off) := by omega
    have hbe : b=K.off+(b-K.off) := by omega
    have hza : a-K.off<C9NineThree.Z K.localFrame := by omega
    have hzb : b-K.off<C9NineThree.Z K.localFrame := by omega
    rw [hae,K.fullLab_blank,hbe,K.fullLab_blank] at h
    have hh := K.blankLab_inj hza hzb h
    omega

theorem fullLab_cover {z : V} (hz : z∈active G) : ∃ a<32,K.fullLab a=z := by
  have hOff := K.off_plus_Z
  have he := K.off_eq
  by_cases hc : z∈T.CX9
  · obtain ⟨a,ha,h⟩ := K.coord_core hc
    have hn := K.core_lt_n ha
    exact ⟨a,by omega,(K.fullLab_active hn).trans h⟩
  · have ho : z∈T.O9s := mem_sdiff.mpr ⟨hz,hc⟩
    have hpart : z∈T.L9s∪T.Z9s := by rw [T.outer_partition_R1];exact ho
    rcases mem_union.mp hpart with hL|hZ
    · obtain ⟨u,hu,h⟩ := K.positive_index_exists hL
      have hn := K.positive_lt_n hu
      exact ⟨18+u,by omega,(K.fullLab_active hn).trans h⟩
    · obtain ⟨b,hb,h⟩ := K.blank_index hZ
      exact ⟨K.off+b,by omega,(K.fullLab_blank b).trans h⟩

noncomputable def bbPlaced (K : NativeCoreContext F) : List C9Loss4.Edge :=
  K.bbList.map (fun e=>(K.off+e.1,K.off+e.2))

noncomputable def mandatoryEdges (K : NativeCoreContext F) : List C9Loss4.Edge :=
  K.ppFullEdges++K.bbPlaced

noncomputable abbrev staticDomains := C9NineThree.domains K.localFrame K.d K.localPPData K.bbList

noncomputable def upperCrossEdges (K : NativeCoreContext F) : List C9Loss4.Edge :=
  (List.range (C9NineThree.Z K.localFrame)).flatMap fun b=>
    ((List.range (C9NineThree.P K.localFrame)).filter
      (fun u=>C9NineThree.support K.staticDomains b u)).map fun u=>(18+u,K.off+b)

noncomputable def upperGraph (K : NativeCoreContext F) : C9Loss4.Graph :=
  C9Loss4.addEdges (List.replicate 32 0) (K.mandatoryEdges++K.upperCrossEdges)

theorem upperGraph_eq : K.upperGraph=C9NineThree.optimistic K.localFrame K.ppGraph K.bbList K.staticDomains := by
  simp [upperGraph,mandatoryEdges,bbPlaced,upperCrossEdges,C9NineThree.optimistic,
    ppFullEdges,ppGraph,C9Loss4.addEdges,List.foldl_append]

theorem actual_adj_ppFull {a b : Nat} (ha : a<K.n) (hb : b<K.n)
    (had : G.Adj (K.lab a) (K.lab b)) :
    ∃ e∈K.ppFullEdges,(a,b)=e∨(a,b)=e.swap := by
  by_cases ha' : a<18
  · obtain ⟨e,he,h⟩ := (K.row_iff a b).mp (K.row_from_core ha' hb had)
    exact ⟨e,List.mem_append.mpr (Or.inl he),h⟩
  · by_cases hb' : b<18
    · obtain ⟨e,he,h|h⟩ := (K.row_iff b a).mp (K.row_from_core hb' ha had.symm)
      · exact ⟨e,List.mem_append.mpr (Or.inl he),Or.inr (by simpa using congrArg Prod.swap h)⟩
      · exact ⟨e,List.mem_append.mpr (Or.inl he),Or.inl (by simpa using congrArg Prod.swap h)⟩
    · let u := a-18
      let v := b-18
      have heA : a=18+u := by dsimp [u];omega
      have heB : b=18+v := by dsimp [v];omega
      have hu : u<K.xs.length := by change a<18+K.xs.length at ha;omega
      have hv : v<K.xs.length := by change b<18+K.xs.length at hb;omega
      have hp := K.len_parents
      have hne : u≠v := by intro h;apply had.ne; rw [heA,heB,h]
      rcases lt_or_gt_of_ne hne with h|h
      · have hf : (u,v)∈K.ppList := (K.ppList_mem _).mpr ⟨h,by omega,by simpa only [←heA,←heB] using had⟩
        exact ⟨(18+u,18+v),List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,hf,rfl⟩)),
          Or.inl (Prod.ext heA heB)⟩
      · have hf : (v,u)∈K.ppList := (K.ppList_mem _).mpr ⟨h,by omega,by simpa only [←heA,←heB] using had.symm⟩
        exact ⟨(18+v,18+u),List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,hf,rfl⟩)),
          Or.inr (Prod.ext heA heB)⟩

theorem actual_cross_supported {a b : Nat} (ha : a<K.n)
    (hb : b<C9NineThree.Z K.localFrame) (had : G.Adj (K.lab a) (blankLab T b)) :
    (a,K.off+b)∈K.upperCrossEdges := by
  have hblank := K.blankLab_mem hb
  have ha' : 18≤a := by
    by_contra! h
    have hn : blankLab T b∉T.CX9 := (mem_sdiff.mp (T.Z_outer_R1 hblank)).2
    exact (mem_sdiff.mp hblank).2 (K.outer_neighbour_positive h hn had)
  let u := a-18
  have he : a=18+u := by dsimp [u];omega
  have hu : u<K.xs.length := by change a<18+K.xs.length at ha;omega
  have hp := K.len_parents
  have hrow : u∈K.blankRow (blankLab T b) :=
    (K.blankRow_mem _ _).mpr ⟨hu,by rw [←he];exact had.symm⟩
  have hs := K.crossSelection_support hb (List.mem_toFinset.mpr hrow)
  rw [he]
  exact List.mem_flatMap.mpr ⟨b,List.mem_range.mpr hb,List.mem_map.mpr
    ⟨u,List.mem_filter.mpr ⟨List.mem_range.mpr (by change u<F.nativeParents.length;omega),hs⟩,rfl⟩⟩

theorem upperEdges_bound :
    ∀ e∈K.mandatoryEdges++K.upperCrossEdges,e.1<32 ∧ e.2<32 ∧ e.1≠e.2 := by
  have hp := K.off_plus_Z
  have hh := K.off_eq
  intro e he
  rcases List.mem_append.mp he with he|he
  · rcases List.mem_append.mp he with he|he
    · have h := K.ppFull_bounds e he
      omega
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
      have h := (K.bbList_mem f).mp hf
      exact ⟨by omega,by omega,by omega⟩
  · obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    have h1 := List.mem_range.mp (List.mem_filter.mp hu).1
    have h2 := List.mem_range.mp hb
    change u<F.nativeParents.length at h1
    change 18+u<32 ∧ K.off+b<32 ∧ 18+u≠K.off+b
    change 18+F.nativeParents.length+C9NineThree.Z K.localFrame=32 at hp
    omega

theorem upperGraph_length : K.upperGraph.length=32 := by
  rw [upperGraph,row_addEdges_length934]
  simp

theorem upperGraph_actual_row {a b : Nat} (ha : a<32) (hb : b<32)
    (had : G.Adj (K.fullLab a) (K.fullLab b)) :
    (K.upperGraph.getD a 0).testBit b=true := by
  have ho := K.off_plus_Z
  have he := K.off_eq
  apply (C9NineFourKey.addEdges_zero_row_iff _ K.upperEdges_bound _ _).mpr
  by_cases hA : a<K.off <;> by_cases hB : b<K.off
  · rw [K.fullLab_active (by omega),K.fullLab_active (by omega)] at had
    obtain ⟨e,he,h⟩ := K.actual_adj_ppFull (by omega) (by omega) had
    exact ⟨e,List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl he))),h⟩
  · have hbEq : b=K.off+(b-K.off) := by omega
    have hzb : b-K.off<C9NineThree.Z K.localFrame := by omega
    rw [K.fullLab_active (by omega),hbEq,K.fullLab_blank] at had
    have hm := K.actual_cross_supported (by omega) hzb had
    exact ⟨(a,b),List.mem_append.mpr (Or.inr (hbEq.symm ▸ hm)),Or.inl rfl⟩
  · have haEq : a=K.off+(a-K.off) := by omega
    have hza : a-K.off<C9NineThree.Z K.localFrame := by omega
    rw [haEq,K.fullLab_blank,K.fullLab_active (by omega)] at had
    have hm := K.actual_cross_supported (by omega) hza had.symm
    exact ⟨(b,a),List.mem_append.mpr (Or.inr (haEq.symm ▸ hm)),Or.inr rfl⟩
  · let u:=a-K.off
    let v:=b-K.off
    have haEq : a=K.off+u := by dsimp [u];omega
    have hbEq : b=K.off+v := by dsimp [v];omega
    have hu : u<C9NineThree.Z K.localFrame := by dsimp [u];omega
    have hv : v<C9NineThree.Z K.localFrame := by dsimp [v];omega
    rw [haEq,hbEq,K.fullLab_blank,K.fullLab_blank] at had
    have hne : u≠v := fun h=>had.ne (congrArg (blankLab T) h)
    rcases lt_or_gt_of_ne hne with h|h
    · have hm := (K.bbList_mem (u,v)).mpr ⟨h,hv,had⟩
      exact ⟨(K.off+u,K.off+v),List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
        (List.mem_map.mpr ⟨_,hm,rfl⟩)))),Or.inl (Prod.ext haEq hbEq)⟩
    · have hm := (K.bbList_mem (v,u)).mpr ⟨h,hu,had.symm⟩
      exact ⟨(K.off+v,K.off+u),List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
        (List.mem_map.mpr ⟨_,hm,rfl⟩)))),Or.inr (Prod.ext haEq hbEq)⟩

theorem mandatory_actual (e : C9Loss4.Edge) (he : e∈K.mandatoryEdges) :
    G.Adj (K.fullLab e.1) (K.fullLab e.2) := by
  rcases List.mem_append.mp he with he|he
  · have h := K.ppFull_bounds e he
    rw [K.fullLab_active h.1,K.fullLab_active h.2.1]
    rcases List.mem_append.mp he with he|he
    · exact F.native_core_actual K.xs K.masks e he
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
      exact ((K.ppList_mem f).mp hf).2.2
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    rw [K.fullLab_blank,K.fullLab_blank]
    exact ((K.bbList_mem f).mp hf).2.2

theorem actual_optimistic_far (e f : C9Loss4.Edge)
    (he : e∈K.mandatoryEdges) (hf : f∈K.mandatoryEdges)
    (h1 : C9Loss4.near K.upperGraph e.1 f.1 3=false)
    (h2 : C9Loss4.near K.upperGraph e.1 f.2 3=false)
    (h3 : C9Loss4.near K.upperGraph e.2 f.1 3=false)
    (h4 : C9Loss4.near K.upperGraph e.2 f.2 3=false) : False := by
  let lab : Fin K.upperGraph.length↪V :=
    ⟨fun i=>K.fullLab i.val,fun a b h=>Fin.ext (K.fullLab_inj
      (by rw [←K.upperGraph_length];exact a.isLt)
      (by rw [←K.upperGraph_length];exact b.isLt) h)⟩
  have hrow : ∀ i j,G.Adj (lab i) (lab j)→(K.upperGraph.getD i.val 0).testBit j.val=true := by
    intro i j h
    exact K.upperGraph_actual_row (by rw [←K.upperGraph_length];exact i.isLt)
      (by rw [←K.upperGraph_length];exact j.isLt) h
  have hcover : ∀ a b,G.Adj a b→∃ j,lab j=b := by
    intro a b h
    obtain ⟨j,hj,heq⟩ := K.fullLab_cover (adj_active G h)
    exact ⟨⟨j,by rw [K.upperGraph_length];exact hj⟩,heq⟩
  have hb := K.upperEdges_bound e (List.mem_append.mpr (Or.inl he))
  have hc := K.upperEdges_bound f (List.mem_append.mpr (Or.inl hf))
  exact F.noFar (actual_far_edges_of_optimistic_certificate G K.upperGraph lab hrow hcover
    ⟨e.1,by rw [K.upperGraph_length];exact hb.1⟩
    ⟨e.2,by rw [K.upperGraph_length];exact hb.2.1⟩
    ⟨f.1,by rw [K.upperGraph_length];exact hc.1⟩
    ⟨f.2,by rw [K.upperGraph_length];exact hc.2.1⟩
    (K.mandatory_actual e he) (K.mandatory_actual f hf) h1 h2 h3 h4)

end NativeCoreContext
end NineSpokeThreeContext
end Cycle9Frame
end Erdos934Subcubic
#print axioms Erdos934Subcubic.row_addEdges_length934
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.off_eq
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.off_plus_Z
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.fullLab_active
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.fullLab_blank
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.fullLab_inj
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.fullLab_cover
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.upperGraph_eq
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.actual_adj_ppFull
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.actual_cross_supported
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.upperEdges_bound
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.upperGraph_length
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.upperGraph_actual_row
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.mandatory_actual
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.actual_optimistic_far
