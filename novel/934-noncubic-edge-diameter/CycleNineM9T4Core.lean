/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Nine-spoke actual direct core; no outer completion claim.
-/
import CycleNineM9T4
import CycleNineCore
import C9Loss4NativePrefix
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
variable {T : Cycle9Frame G}
namespace NineSpokeFourContext
variable (F : NineSpokeFourContext T)
include F

theorem double_empty : T.DoubleSet=∅ := by
  have h := T.actual_spoke_count F.cubic F.girth
  change T.X9s.card+T.DoubleSet.card=9 at h
  rw [F.spokes] at h
  exact Finset.card_eq_zero.mp (by omega)

theorem reps_all : spokeReps9 T.DoubleSet=univ := by
  rw [F.double_empty]
  decide +kernel

theorem X_injective : Function.Injective T.X := by
  intro i j h
  exact T.actual_spoke_reps_inj F.cubic F.girth (by simp [F.reps_all]) (by simp [F.reps_all]) h

theorem direct_mem {p : Fin 9 × Fin 9} :
    p∈T.Direct9 ↔ p.1<p.2 ∧ G.Adj (T.X p.1) (T.X p.2) := by
  simp [Direct9,F.reps_all]

theorem directNbr_card (i : Fin 9) : (T.directNbr9 i).card=degIn G T.X9s (T.X i) := by
  have h : (T.directNbr9 i).image T.X=G.neighborFinset (T.X i)∩T.X9s := by
    ext z
    constructor
    · intro hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp hj).2,T.X9s_mem j⟩
    · intro hz
      obtain ⟨he,hx⟩ := mem_inter.mp hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨by simp [F.reps_all],(G.mem_neighborFinset _ _).mp he⟩,rfl⟩
  have hc := card_image_of_injective (T.directNbr9 i) F.X_injective
  rw [h] at hc
  exact hc.symm

theorem direct_degree_bound (i : Fin 9) : (T.directNbr9 i).card≤2 := by
  rw [F.directNbr_card]
  have hd := T.spoke_degree_partition9 F.cubic F.girth (T.X9s_mem i)
  have hp := T.spoke_cycle_positive9 (T.X9s_mem i)
  omega

theorem ordered_direct_count :
    (univ.filter (fun p : Fin 9 × Fin 9=>G.Adj (T.X p.1) (T.X p.2))).card=8 := by
  classical
  let R := fun i : Fin 9 => (T.directNbr9 i).image (Prod.mk i)
  let P := univ.filter (fun p : Fin 9 × Fin 9=>G.Adj (T.X p.1) (T.X p.2))
  have he : P=(univ : Finset (Fin 9)).biUnion R := by
    ext p
    rcases p with ⟨i,j⟩
    constructor
    · intro hp
      have he := (mem_filter.mp hp).2
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
        ⟨j,mem_filter.mpr ⟨by simp [F.reps_all],he⟩,rfl⟩⟩
    · intro hp
      obtain ⟨r,_,hr⟩ := mem_biUnion.mp hp
      obtain ⟨s,hs,hpair⟩ := mem_image.mp hr
      change (r,s)=(i,j) at hpair
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpair
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩
  have hd : ((univ : Finset (Fin 9)) : Set (Fin 9)).PairwiseDisjoint R := by
    intro i _ j _ hn
    change Disjoint (R i) (R j)
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    obtain ⟨b,_,h⟩ := mem_image.mp hq
    exact hn (congrArg Prod.fst h).symm
  have hcard : P.card=∑ i : Fin 9, (T.directNbr9 i).card := by
    rw [he,card_biUnion hd]
    apply sum_congr rfl
    intro i _
    apply card_image_of_injective
    intro a b h
    exact congrArg Prod.snd h
  rw [hcard]
  simp_rw [F.directNbr_card]
  have heq : (∑ i : Fin 9,degIn G T.X9s (T.X i))=∑ x∈T.X9s,degIn G T.X9s x := by
    change (∑ i : Fin 9,degIn G T.X9s (T.X i))=
      ∑ x∈(univ.image T.X),degIn G T.X9s x
    rw [sum_image]
    intro a _ b _ h
    exact F.X_injective h
  rw [heq,F.direct]

theorem direct_card : T.Direct9.card=4 := by
  classical
  let P := univ.filter (fun p : Fin 9 × Fin 9=>G.Adj (T.X p.1) (T.X p.2))
  have he : P=T.Direct9∪T.Direct9.image Prod.swap := by
    ext p
    constructor
    · intro hp
      have ha := (mem_filter.mp hp).2
      have hn : p.1≠p.2 := fun h=>ha.ne (congrArg T.X h)
      rcases lt_or_gt_of_ne hn with h|h
      · exact mem_union.mpr (Or.inl (F.direct_mem.mpr ⟨h,ha⟩))
      · exact mem_union.mpr (Or.inr (mem_image.mpr
          ⟨p.swap,F.direct_mem.mpr ⟨h,ha.symm⟩,by simp⟩))
    · intro hp
      rcases mem_union.mp hp with hp|hp
      · exact mem_filter.mpr ⟨mem_univ _,(F.direct_mem.mp hp).2⟩
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
        exact mem_filter.mpr ⟨mem_univ _,(F.direct_mem.mp hq).2.symm⟩
  have hd : Disjoint T.Direct9 (T.Direct9.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨q,hq',rfl⟩ := mem_image.mp hq
    exact (lt_asymm (F.direct_mem.mp hq').1 (F.direct_mem.mp hp).1)
  have hc : P.card=8 := F.ordered_direct_count
  rw [he,card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective] at hc
  omega

omit F in
/-- One entry per actual unordered direct edge, oriented by its Fin9 labels. -/
noncomputable def directList : List (Fin 9 × Fin 9) := T.Direct9.toList
omit F in
theorem directList_mem (p : Fin 9 × Fin 9) : p∈directList (T:=T) ↔ p∈T.Direct9 := by
  simp [directList]
omit F in
theorem directList_nodup : (directList (T:=T)).Nodup := by
  change T.Direct9.val.toList.Nodup
  rw [← Multiset.coe_nodup,Multiset.coe_toList]
  exact T.Direct9.2
theorem directList_length : (directList (T:=T)).length=4 := by
  simpa [directList] using F.direct_card

theorem directList_edge (p : Fin 9 × Fin 9) (hp : p∈directList (T:=T)) :
    p.1<p.2 ∧ G.Adj (T.X p.1) (T.X p.2) ∧ 3≤cyclicDist9 p.1 p.2 := by
  obtain ⟨hlt,hadj⟩ := F.direct_mem.mp ((directList_mem p).mp hp)
  exact ⟨hlt,hadj,T.direct_spoke_distance F.cubic F.girth hadj⟩

omit F in
/-- Actual core labels: nine cycle vertices followed by nine distinct spokes. -/
def coreLab (T : Cycle9Frame G) (u : Nat) : V :=
  if hu : u<9 then T.C ⟨u,hu⟩
  else if hv : u<18 then T.X ⟨u-9,by omega⟩ else T.C 0

theorem coreLab_injective : Set.InjOn (coreLab T) {u : Nat | u<18} := by
  intro u hu v hv h
  change u<18 at hu
  change v<18 at hv
  by_cases huc : u<9 <;> by_cases hvc : v<9
  · simp only [coreLab,dite_eq_left huc,dite_eq_left hvc] at h
    exact congrArg Fin.val (T.C.injective h)
  · simp only [coreLab,dite_eq_left huc,dite_eq_right hvc,dite_eq_left hv] at h
    exact (T.spoke9_off_cycle F.cubic F.girth _ _ h.symm).elim
  · simp only [coreLab,dite_eq_right huc,dite_eq_left hu,dite_eq_left hvc] at h
    exact (T.spoke9_off_cycle F.cubic F.girth _ _ h).elim
  · simp only [coreLab,dite_eq_right huc,dite_eq_right hvc,dite_eq_left hu,dite_eq_left hv] at h
    have he := congrArg Fin.val (F.X_injective h)
    change u-9=v-9 at he
    omega

omit F in
def baseEdges : List C9Loss4.Edge :=
  (List.range 9).map (fun i => (i,(i+1)%9)) ++ (List.range 9).map (fun i => (i,9+i))

omit F in
noncomputable def directCoords : List C9Loss4.Edge :=
  (directList (T:=T)).map (fun p => (9+p.1.val,9+p.2.val))

omit F in
noncomputable def coreEdges : List C9Loss4.Edge :=
  baseEdges ++ directCoords (T:=T)

omit F in
theorem baseGuard :
    baseEdges.all (fun e => decide (e.1<18 ∧ e.2<18 ∧ e.1≠e.2 ∧ (e.1<9 ∨ e.2<9))) = true := by
  decide +kernel
omit F in
theorem baseNodup : baseEdges.Nodup := by decide +kernel
omit F in
theorem baseNoSwap :
    baseEdges.all (fun e => baseEdges.all (fun f => decide (e≠f.swap))) = true := by
  decide +kernel

omit F in
theorem baseShape (e : C9Loss4.Edge) (he : e∈baseEdges) :
    e.1<18 ∧ e.2<18 ∧ e.1≠e.2 ∧ (e.1<9 ∨ e.2<9) :=
  of_decide_eq_true ((List.all_eq_true.mp baseGuard) e he)

omit F in
theorem directCoords_shape (e : C9Loss4.Edge) (he : e∈directCoords (T:=T)) :
    9≤e.1 ∧ 9≤e.2 ∧ e.1<18 ∧ e.2<18 := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  change 9≤9+p.1.val ∧ 9≤9+p.2.val ∧ 9+p.1.val<18 ∧ 9+p.2.val<18
  omega

theorem directCoords_order (e : C9Loss4.Edge) (he : e∈directCoords (T:=T)) : e.1<e.2 := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  have h := (F.directList_edge p hp).1
  change p.1.val<p.2.val at h
  change 9+p.1.val<9+p.2.val
  omega

omit F in
theorem directCoords_nodup : (directCoords (T:=T)).Nodup := by
  apply List.Nodup.map _ directList_nodup
  intro a b h
  apply Prod.ext <;> apply Fin.ext
  · have he := congrArg Prod.fst h
    change 9+a.1.val=9+b.1.val at he
    omega
  · have he := congrArg Prod.snd h
    change 9+a.2.val=9+b.2.val at he
    omega

omit F in
theorem coreEdges_nodup : (coreEdges (T:=T)).Nodup := by
  apply List.Nodup.append baseNodup directCoords_nodup
  rw [List.disjoint_left]
  intro e he hde
  have h := baseShape e he
  have hd := directCoords_shape e hde
  omega

theorem coreEdges_noSwap (e f : C9Loss4.Edge) (he : e∈coreEdges (T:=T))
    (hf : f∈coreEdges (T:=T)) : e≠f.swap := by
  intro h
  rcases List.mem_append.mp he with he|he <;> rcases List.mem_append.mp hf with hf|hf
  · exact of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp baseNoSwap) e he)) f hf) h
  · have hb := baseShape e he
    have hd := directCoords_shape f hf
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_swap,Prod.snd_swap] at h1 h2
    omega
  · have hb := baseShape f hf
    have hd := directCoords_shape e he
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_swap,Prod.snd_swap] at h1 h2
    omega
  · have h₁ := F.directCoords_order e he
    have h₂ := F.directCoords_order f hf
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_swap,Prod.snd_swap] at h1 h2
    omega

theorem coreEdges_bounds (e : C9Loss4.Edge) (he : e∈coreEdges (T:=T)) :
    e.1<18 ∧ e.2<18 ∧ e.1≠e.2 := by
  rcases List.mem_append.mp he with he|he
  · obtain ⟨h1,h2,h3,_⟩ := baseShape e he
    exact ⟨h1,h2,h3⟩
  · have h := directCoords_shape e he
    exact ⟨h.2.2.1,h.2.2.2,(F.directCoords_order e he).ne⟩

theorem coreEdges_actual (e : C9Loss4.Edge) (he : e∈coreEdges (T:=T)) :
    G.Adj ((coreLab T) e.1) ((coreLab T) e.2) := by
  rcases List.mem_append.mp he with he|he
  · rcases List.mem_append.mp he with he|he
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      have hi' : i<9 := List.mem_range.mp hi
      have hj : (i+1)%9<9 := Nat.mod_lt _ (by decide)
      have hh : (⟨(i+1)%9,hj⟩ : Fin 9)=(⟨i,hi'⟩ : Fin 9)+1 := by
        apply Fin.ext
        rfl
      simpa only [coreLab,dite_eq_left hi',dite_eq_left hj,hh] using T.adj ⟨i,hi'⟩
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      have hi' : i<9 := List.mem_range.mp hi
      have hn : ¬9+i<9 := by omega
      have hv : 9+i<18 := by omega
      simpa [coreLab,hi',hn,hv] using T.CX ⟨i,hi'⟩
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    have hn₁ : ¬9+p.1.val<9 := by omega
    have hn₂ : ¬9+p.2.val<9 := by omega
    have hv₁ : 9+p.1.val<18 := by omega
    have hv₂ : 9+p.2.val<18 := by omega
    simpa [coreLab,hn₁,hn₂,hv₁,hv₂] using (F.directList_edge p hp).2.1

theorem coreEdges_actual_nodup :
    ((coreEdges (T:=T)).map (C9Loss4Native.edgeImage (coreLab T))).Nodup := by
  apply List.Nodup.map_on _ coreEdges_nodup
  intro e he f hf h
  have heB := F.coreEdges_bounds e he
  have hfB := F.coreEdges_bounds f hf
  change s((coreLab T) e.1,(coreLab T) e.2)=s((coreLab T) f.1,(coreLab T) f.2) at h
  have h' := Sym2.eq_iff.mp h
  rcases h' with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Prod.ext (F.coreLab_injective heB.1 hfB.1 h1) (F.coreLab_injective heB.2.1 hfB.2.1 h2)
  · exfalso
    exact F.coreEdges_noSwap e f he hf
      (Prod.ext (F.coreLab_injective heB.1 hfB.2.1 h1) (F.coreLab_injective heB.2.1 hfB.1 h2))

/-- All 22 real core edges are accepted by the exact incremental girth checker,
in this explicit list order, before any outer edge is added. -/
theorem coreEdges_safe :
    C9Loss4.safeEdges (List.replicate 32 0) (coreEdges (T:=T)) =
      some (C9Loss4.addEdges (List.replicate 32 0) (coreEdges (T:=T))) := by
  apply C9Loss4Native.safeEdges_native G (coreLab T) _ F.girth
  · intro e he
    have hb := F.coreEdges_bounds e he
    exact ⟨by simpa using (lt_trans hb.1 (by decide : 18<32)),
      by simpa using (lt_trans hb.2.1 (by decide : 18<32)),hb.2.2,F.coreEdges_actual e he⟩
  · exact F.coreEdges_actual_nodup
  · intro a b h
    have hz : ∀ n k : Nat, (List.replicate n (0:Nat)).getD k 0=0 := by
      intro n
      induction n with
      | zero => intro k; rfl
      | succ n ih =>
        intro k
        cases k with
        | zero => rfl
        | succ k => rw [List.replicate_succ,List.getD_cons_succ]; exact ih k
    rw [hz 32 a] at h
    simp at h

end NineSpokeFourContext
end Cycle9Frame
end Erdos934Subcubic
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.double_empty
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.reps_all
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.X_injective
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.direct_mem
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.directNbr_card
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.direct_degree_bound
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.ordered_direct_count
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.direct_card
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.directList_mem
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.directList_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.directList_length
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.directList_edge
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.coreLab_injective
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.baseGuard
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.baseNodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.baseNoSwap
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.baseShape
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.directCoords_shape
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.directCoords_order
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.directCoords_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.coreEdges_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.coreEdges_noSwap
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.coreEdges_bounds
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.coreEdges_actual
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.coreEdges_actual_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.coreEdges_safe
