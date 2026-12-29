/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual dynamic positive coordinates and the exact edge-row interface.
-/
import CycleNineM9T4Parents
namespace C9NineFourKey
open C9Loss4 Finset

def positiveEdges (es ss : List Edge) : List Edge :=
  (List.range (parents es ss).length).flatMap fun u=>
    ((parents es ss).getD u []).map fun v=>(18+u,9+v)

theorem getD_at {A : Type*} (xs : List A) (i : Nat) (d : A) (hi : i<xs.length) :
    xs.getD i d=xs.get ⟨i,hi⟩ := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

theorem toMask_mem (ls : List Nat) (h : ∀ v∈ls,v<9) (i : Fin 9) :
    i∈toMask ls ↔ i.val∈ls := by
  simp only [toMask,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨u,hu,he⟩
    have hv := congrArg Fin.val he
    change u%9=i.val at hv
    rw [Nat.mod_eq_of_lt (h u hu)] at hv
    exact hv ▸ hu
  · intro hi
    exact ⟨i.val,hi,label9_val i⟩

theorem parents_row_guard (es ss : List Edge)
    (hs : ∀ e∈ss,e.1<e.2 ∧ e.2<9)
    (ls : List Nat) (hl : ls∈parents es ss) :
    ls.Nodup ∧ (∀ v∈ls,v<9) ∧ (ls.length=1 ∨ ls.length=2) := by
  rcases List.mem_append.mp hl with h|h
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    have hh := hs e he
    refine ⟨by simp [hh.1.ne],?_,by simp⟩
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl <;> omega
  · obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp h
    have he := List.eq_of_mem_replicate h
    subst ls
    exact ⟨by simp,by simpa using List.mem_range.mp hu,by simp⟩

theorem positiveEdges_mem (es ss : List Edge) (u v : Nat) :
    (18+u,9+v)∈positiveEdges es ss ↔
      u<(parents es ss).length ∧ v∈(parents es ss).getD u [] := by
  constructor
  · intro h
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,he⟩ := List.mem_map.mp h
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change 18+a=18+u at h1
    change 9+b=9+v at h2
    have h3 : a=u := by omega
    have h4 : b=v := by omega
    exact ⟨h3 ▸ List.mem_range.mp ha,h3 ▸ h4 ▸ hb⟩
  · rintro ⟨hu,hv⟩
    exact List.mem_flatMap.mpr ⟨u,List.mem_range.mpr hu,List.mem_map.mpr ⟨v,hv,rfl⟩⟩

theorem positiveEdges_shape (es ss : List Edge)
    (hs : ∀ e∈ss,e.1<e.2 ∧ e.2<9)
    (e : Edge) (he : e∈positiveEdges es ss) :
    18≤e.1 ∧ e.1<18+(parents es ss).length ∧ 9≤e.2 ∧ e.2<18 := by
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  have hu' := List.mem_range.mp hu
  have hg := parents_row_guard es ss hs ((parents es ss).getD u []) (by rw [getD_at _ _ _ hu']; exact List.get_mem _ _)
  have hv' := hg.2.1 v hv
  change 18≤18+u ∧ 18+u<18+(parents es ss).length ∧ 9≤9+v ∧ 9+v<18
  omega

theorem positiveEdges_nodup (es ss : List Edge) (hs : ∀ e∈ss,e.1<e.2 ∧ e.2<9) :
    (positiveEdges es ss).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro u hu
    have hu' := List.mem_range.mp hu
    have hg := parents_row_guard es ss hs ((parents es ss).getD u []) (by rw [getD_at _ _ _ hu']; exact List.get_mem _ _)
    apply List.Nodup.map _ hg.1
    intro v w he
    have h := congrArg Prod.snd he
    change 9+v=9+w at h
    omega
  · apply List.nodup_range.imp
    intro u v h e hu hv
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨b,_,he⟩ := List.mem_map.mp hv
    have hh := congrArg Prod.fst he
    change 18+v=18+u at hh
    exact h (by omega)

theorem addEdges_row_inserted (g : Graph) (es : List Edge)
    (hv : ∀ e∈es,e.1<g.length ∧ e.2<g.length ∧ e.1≠e.2)
    (a b : Nat) (h : (g.getD a 0).testBit b=true ∨ ∃ e∈es,(a,b)=e ∨ (a,b)=e.swap) :
    ((addEdges g es).getD a 0).testBit b=true := by
  induction es generalizing g with
  | nil =>
    rcases h with h|⟨e,he,_⟩
    · exact h
    · simp at he
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    have hc := hv (u,v) (by simp)
    have ht : ∀ e∈es,e.1<(addEdge g u v).length ∧ e.2<(addEdge g u v).length ∧ e.1≠e.2 := by
      intro e he
      simpa [addEdge] using hv e (List.mem_cons_of_mem _ he)
    change ((addEdges (addEdge g u v) es).getD a 0).testBit b=true
    apply ih (addEdge g u v) ht
    rcases h with h|⟨e,he,hr⟩
    · exact Or.inl ((row_addEdge_iff g u v a b hc.1 hc.2.1 hc.2.2).mpr (Or.inl h))
    · rcases List.mem_cons.mp he with rfl|he
      · apply Or.inl
        apply (row_addEdge_iff g u v a b hc.1 hc.2.1 hc.2.2).mpr
        rcases hr with h|h
        · exact Or.inr (Or.inl (Prod.mk.inj h))
        · exact Or.inr (Or.inr (Prod.mk.inj h))
      · exact Or.inr ⟨e,he,hr⟩

theorem addEdges_zero_row_iff (es : List Edge)
    (hv : ∀ e∈es,e.1<32 ∧ e.2<32 ∧ e.1≠e.2) (a b : Nat) :
    ((addEdges (List.replicate 32 0) es).getD a 0).testBit b=true ↔
      ∃ e∈es,(a,b)=e ∨ (a,b)=e.swap := by
  have hv' : ∀ e∈es,e.1<(List.replicate 32 (0:Nat)).length ∧
      e.2<(List.replicate 32 (0:Nat)).length ∧ e.1≠e.2 := by simpa using hv
  constructor
  · intro h
    rcases addEdges_row_origin _ _ hv' a b h with h|h
    · have hz : ∀ n k : Nat,(List.replicate n (0:Nat)).getD k 0=0 := by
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
    · exact h
  · intro h
    exact addEdges_row_inserted _ _ hv' a b (Or.inr h)

end C9NineFourKey

namespace Erdos934Subcubic
open SimpleGraph Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
namespace NineSpokeFourContext
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} (F : NineSpokeFourContext T)

noncomputable def nativeLab (T : Cycle9Frame G) (xs : List V) (a : Nat) : V :=
  if a<18 then coreLab T a else
    if h:a-18<xs.length then xs.get ⟨a-18,h⟩ else T.C 0

theorem nativeLab_core (xs : List V) {a : Nat} (ha : a<18) :
    nativeLab T xs a=coreLab T a := by simp [nativeLab,ha]

theorem nativeLab_positive (xs : List V) {u : Nat} (hu : u<xs.length) :
    nativeLab T xs (18+u)=xs.get ⟨u,hu⟩ := by
  have hn : ¬18+u<18 := by omega
  have he : 18+u-18=u := by omega
  simp [nativeLab,hn,he,hu]

include F
theorem nativeLab_injective (xs : List V) (hn : xs.Nodup) (he : xs.toFinset=T.L9s)
    {a b : Nat} (ha : a<18+xs.length) (hb : b<18+xs.length)
    (h : nativeLab T xs a=nativeLab T xs b) : a=b := by
  by_cases ha' : a<18 <;> by_cases hb' : b<18
  · rw [nativeLab_core _ ha',nativeLab_core _ hb'] at h
    exact F.coreLab_injective ha' hb' h
  · have hbu : b-18<xs.length := by omega
    have hbe : b=18+(b-18) := by omega
    rw [nativeLab_core _ ha',hbe,nativeLab_positive _ hbu] at h
    have hm : xs.get ⟨b-18,hbu⟩∈T.L9s := by rw [←he,List.mem_toFinset]; exact List.get_mem _ _
    exact ((mem_sdiff.mp (T.L_outer_R1 hm)).2 (h ▸ coreLab_mem_CX9 ha')).elim
  · have hau : a-18<xs.length := by omega
    have hae : a=18+(a-18) := by omega
    rw [hae,nativeLab_positive _ hau,nativeLab_core _ hb'] at h
    have hm : xs.get ⟨a-18,hau⟩∈T.L9s := by rw [←he,List.mem_toFinset]; exact List.get_mem _ _
    exact ((mem_sdiff.mp (T.L_outer_R1 hm)).2 (h.symm ▸ coreLab_mem_CX9 hb')).elim
  · have hau : a-18<xs.length := by omega
    have hbu : b-18<xs.length := by omega
    have hae : a=18+(a-18) := by omega
    have hbe : b=18+(b-18) := by omega
    rw [hae,nativeLab_positive _ hau,hbe,nativeLab_positive _ hbu] at h
    have heq := congrArg Fin.val (hn.injective_get h)
    change a-18=b-18 at heq
    omega

noncomputable def nativeParents (F : NineSpokeFourContext T) :=
  C9NineFourKey.parents (sortedNumericList T) F.sortedShared
noncomputable def nativePositiveEdges (F : NineSpokeFourContext T) :=
  C9NineFourKey.positiveEdges (sortedNumericList T) F.sortedShared
noncomputable def nativeFullCoreEdges (F : NineSpokeFourContext T) :=
  baseEdges++sortedCoords T++F.nativePositiveEdges

theorem native_shared_guard (e : C9Loss4.Edge) (he : e∈F.sortedShared) :
    e.1<e.2 ∧ e.2<9 := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp (F.shared_sorted_perm.mem_iff.mp he)
  exact ⟨(F.sharedPair_spec z).1,(F.sharedPair z).2.isLt⟩

theorem native_parent_length (xs : List V) (hm : xs.map T.childLabels9=F.nativeParents.map C9NineFourKey.toMask) :
    xs.length=F.nativeParents.length := by
  have h := congrArg List.length hm
  simpa using h

theorem native_parent_at (xs : List V) (hm : xs.map T.childLabels9=F.nativeParents.map C9NineFourKey.toMask)
    {u : Nat} (hu : u<xs.length) :
    T.childLabels9 (xs.get ⟨u,hu⟩)=C9NineFourKey.toMask (F.nativeParents.getD u []) := by
  have hp : u<F.nativeParents.length := by rw [← F.native_parent_length xs hm]; exact hu
  have h := congrArg (fun ls : List (Finset (Fin 9))=>ls.getD u ∅) hm
  rw [C9NineFourKey.getD_at _ _ _ hp]
  simpa [C9NineFourKey.getD_at,hu,hp] using h

theorem native_positive_adj_iff (xs : List V)
    (hm : xs.map T.childLabels9=F.nativeParents.map C9NineFourKey.toMask)
    {u : Nat} (hu : u<xs.length) (r : Fin 9) :
    G.Adj (nativeLab T xs (18+u)) (nativeLab T xs (9+r.val)) ↔
      r.val∈F.nativeParents.getD u [] := by
  have hp : u<F.nativeParents.length := by rw [← F.native_parent_length xs hm]; exact hu
  have hguard := C9NineFourKey.parents_row_guard _ _ F.native_shared_guard (F.nativeParents.getD u [])
    (by rw [C9NineFourKey.getD_at _ _ _ hp]; exact List.get_mem _ _)
  have hsmall : 9+r.val<18 := by omega
  rw [nativeLab_positive _ hu,nativeLab_core _ hsmall,coreLab_spoke]
  rw [← C9NineFourKey.toMask_mem _ hguard.2.1 r,← F.native_parent_at xs hm hu,F.childLabels_raw9]
  exact ⟨fun h=>T.mem_directLabels9.mpr h.symm,fun h=>(T.mem_directLabels9.mp h).symm⟩

theorem native_core_bounds (e : C9Loss4.Edge) (he : e∈F.nativeFullCoreEdges) :
    e.1<18+F.nativeParents.length ∧ e.2<18+F.nativeParents.length ∧ e.1≠e.2 := by
  rcases List.mem_append.mp he with he|he
  · have hp : (baseEdges++sortedCoords T).Perm (coreEdges (T:=T)) := F.sortedCoords_perm.append_left baseEdges
    have h := F.coreEdges_bounds e (hp.mem_iff.mp he)
    omega
  · have h := C9NineFourKey.positiveEdges_shape _ _ F.native_shared_guard e he
    change 18≤e.1 ∧ e.1<18+F.nativeParents.length ∧ 9≤e.2 ∧ e.2<18 at h
    omega

theorem native_core_actual (xs : List V)
    (hm : xs.map T.childLabels9=F.nativeParents.map C9NineFourKey.toMask)
    (e : C9Loss4.Edge) (he : e∈F.nativeFullCoreEdges) :
    G.Adj (nativeLab T xs e.1) (nativeLab T xs e.2) := by
  rcases List.mem_append.mp he with he|he
  · have hp : (baseEdges++sortedCoords T).Perm (coreEdges (T:=T)) := F.sortedCoords_perm.append_left baseEdges
    have hh := F.coreEdges_bounds e (hp.mem_iff.mp he)
    rw [nativeLab_core _ hh.1,nativeLab_core _ hh.2.1]
    exact F.coreEdges_actual e (hp.mem_iff.mp he)
  · obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    have hu' : u<F.nativeParents.length := List.mem_range.mp hu
    have hguard := C9NineFourKey.parents_row_guard _ _ F.native_shared_guard (F.nativeParents.getD u [])
      (by rw [C9NineFourKey.getD_at _ _ _ hu']; exact List.get_mem _ _)
    have hv' := hguard.2.1 v hv
    have hxu : u<xs.length := by rw [F.native_parent_length xs hm]; exact hu'
    exact (F.native_positive_adj_iff xs hm hxu ⟨v,hv'⟩).mpr hv

theorem native_core_nodup : F.nativeFullCoreEdges.Nodup := by
  have hp : (baseEdges++sortedCoords T).Perm (coreEdges (T:=T)) := F.sortedCoords_perm.append_left baseEdges
  apply List.Nodup.append (hp.nodup_iff.mpr coreEdges_nodup)
    (C9NineFourKey.positiveEdges_nodup _ _ F.native_shared_guard)
  rw [List.disjoint_left]
  intro e he hf
  have ha := F.coreEdges_bounds e (hp.mem_iff.mp he)
  have hb := C9NineFourKey.positiveEdges_shape _ _ F.native_shared_guard e hf
  omega

theorem native_core_noSwap (e f : C9Loss4.Edge) (he : e∈F.nativeFullCoreEdges)
    (hf : f∈F.nativeFullCoreEdges) : e≠f.swap := by
  have hp : (baseEdges++sortedCoords T).Perm (coreEdges (T:=T)) := F.sortedCoords_perm.append_left baseEdges
  intro hh
  have h1 := congrArg Prod.fst hh
  have h2 := congrArg Prod.snd hh
  simp only [Prod.fst_swap,Prod.snd_swap] at h1 h2
  rcases List.mem_append.mp he with he|he <;> rcases List.mem_append.mp hf with hf|hf
  · exact F.coreEdges_noSwap e f (hp.mem_iff.mp he) (hp.mem_iff.mp hf) hh
  · have ha := F.coreEdges_bounds e (hp.mem_iff.mp he)
    have hb := C9NineFourKey.positiveEdges_shape _ _ F.native_shared_guard f hf
    omega
  · have ha := C9NineFourKey.positiveEdges_shape _ _ F.native_shared_guard e he
    have hb := F.coreEdges_bounds f (hp.mem_iff.mp hf)
    omega
  · have ha := C9NineFourKey.positiveEdges_shape _ _ F.native_shared_guard e he
    have hb := C9NineFourKey.positiveEdges_shape _ _ F.native_shared_guard f hf
    omega

theorem native_full_safe (xs : List V) (hn : xs.Nodup) (he : xs.toFinset=T.L9s)
    (hm : xs.map T.childLabels9=F.nativeParents.map C9NineFourKey.toMask)
    (hlen : xs.length+T.twoParent8.card=10) :
    C9Loss4.safeEdges (List.replicate 32 0) F.nativeFullCoreEdges=
      some (C9Loss4.addEdges (List.replicate 32 0) F.nativeFullCoreEdges) := by
  have hplen := F.native_parent_length xs hm
  apply C9Loss4Native.safeEdges_native G (nativeLab T xs) _ F.girth
  · intro e h
    have hb := F.native_core_bounds e h
    refine ⟨?_,?_,hb.2.2,F.native_core_actual xs hm e h⟩ <;> simp <;> omega
  · apply List.Nodup.map_on _ F.native_core_nodup
    intro e he' f hf h
    have hb := F.native_core_bounds e he'
    have hc := F.native_core_bounds f hf
    rw [←hplen] at hb hc
    change s(nativeLab T xs e.1,nativeLab T xs e.2)=s(nativeLab T xs f.1,nativeLab T xs f.2) at h
    rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Prod.ext (F.nativeLab_injective xs hn he hb.1 hc.1 h1)
        (F.nativeLab_injective xs hn he hb.2.1 hc.2.1 h2)
    · exact False.elim (F.native_core_noSwap e f he' hf
        (Prod.ext (F.nativeLab_injective xs hn he hb.1 hc.2.1 h1)
          (F.nativeLab_injective xs hn he hb.2.1 hc.1 h2)))
  · intro a b h
    have hz : ∀ n k : Nat,(List.replicate n (0:Nat)).getD k 0=0 := by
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

theorem native_positive_row_iff (xs : List V)
    (hm : xs.map T.childLabels9=F.nativeParents.map C9NineFourKey.toMask)
    (hlen : xs.length+T.twoParent8.card=10)
    {u : Nat} (hu : u<xs.length) (r : Fin 9) :
    ((C9Loss4.addEdges (List.replicate 32 0) F.nativeFullCoreEdges).getD (18+u) 0).testBit (9+r.val)=true ↔
      G.Adj (nativeLab T xs (18+u)) (nativeLab T xs (9+r.val)) := by
  have hplen := F.native_parent_length xs hm
  have hv : ∀ e∈F.nativeFullCoreEdges,e.1<32 ∧ e.2<32 ∧ e.1≠e.2 := by
    intro e he
    have h := F.native_core_bounds e he
    omega
  rw [C9NineFourKey.addEdges_zero_row_iff _ hv, F.native_positive_adj_iff xs hm hu r]
  constructor
  · rintro ⟨e,he,hh|hh⟩
    · rw [←hh] at he
      rcases List.mem_append.mp he with he|he
      · have hp : (baseEdges++sortedCoords T).Perm (coreEdges (T:=T)) := F.sortedCoords_perm.append_left baseEdges
        have h := F.coreEdges_bounds _ (hp.mem_iff.mp he)
        omega
      · exact ((C9NineFourKey.positiveEdges_mem _ _ _ _).mp he).2
    · have heq : e=(9+r.val,18+u) := by simpa using (congrArg Prod.swap hh).symm
      rw [heq] at he
      rcases List.mem_append.mp he with he|he
      · have hp : (baseEdges++sortedCoords T).Perm (coreEdges (T:=T)) := F.sortedCoords_perm.append_left baseEdges
        have h := F.coreEdges_bounds _ (hp.mem_iff.mp he)
        omega
      · have h := C9NineFourKey.positiveEdges_shape _ _ F.native_shared_guard _ he
        omega
  · intro hr
    exact ⟨(18+u,9+r.val),List.mem_append.mpr (Or.inr
      ((C9NineFourKey.positiveEdges_mem _ _ _ _).mpr ⟨by change u<F.nativeParents.length; omega,hr⟩)),Or.inl rfl⟩

end NineSpokeFourContext
end Cycle9Frame
end Erdos934Subcubic

#print axioms C9NineFourKey.getD_at
#print axioms C9NineFourKey.toMask_mem
#print axioms C9NineFourKey.parents_row_guard
#print axioms C9NineFourKey.positiveEdges_mem
#print axioms C9NineFourKey.positiveEdges_shape
#print axioms C9NineFourKey.positiveEdges_nodup
#print axioms C9NineFourKey.addEdges_row_inserted
#print axioms C9NineFourKey.addEdges_zero_row_iff
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.nativeLab_core
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.nativeLab_positive
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.nativeLab_injective
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.native_shared_guard
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.native_parent_length
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.native_parent_at
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.native_positive_adj_iff
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.native_core_bounds
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.native_core_actual
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.native_core_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.native_core_noSwap
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.native_full_safe
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.native_positive_row_iff
