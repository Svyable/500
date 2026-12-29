/-
Copyright (c) 2026 Sven Hardy Benson.
Released under Apache 2.0 license.
Native order transport for the exact nine-spoke, four-direct census.
The five key definitions and the finite allowed-edge specification mirror
C9NineFourCensus.lean at f9b84fcb.
-/
import CycleNineM9T4Symmetry
namespace C9NineFourKey
open C9Loss4
def directAllowed : List Edge :=
  (unorderedPairs (List.range 9)).filter fun e=>
    decide (3≤e.2-e.1 ∧ e.2-e.1≤6)

theorem directAllowed_nodup : directAllowed.Nodup := by decide +kernel

theorem canonical_perm {es fs : List Edge} (h : es.Perm fs) :
    canonicalDirect es=true → canonicalDirect fs=true := by
  intro he
  apply List.all_eq_true.mpr
  intro s hs
  have h0 := (List.all_eq_true.mp he) s hs
  apply decide_eq_true
  have hh : directKey fs=directKey es := directKey_perm h.symm
  have hm := directKey_perm (h.map fun e=>(dihedral s e.1,dihedral s e.2))
  rw [hh,← hm]
  exact of_decide_eq_true h0

theorem safe_append_suffix (g : Graph) (es fs : List Edge) (g' : Graph)
    (h : safeEdges g (es++fs)=some g') :
    safeEdges (addEdges g es) fs=some g' := by
  induction es generalizing g with
  | nil => exact h
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    change (if near g u v 4 then none else safeEdges (addEdge g u v) (es++fs))=some g' at h
    by_cases hn : near g u v 4=true
    · simp [hn] at h
    · have hnext : safeEdges (addEdge g u v) (es++fs)=some g' := by simpa [hn] using h
      exact ih (addEdge g u v) hnext

theorem mem_neighbours (es : List Edge) (u v : Nat) :
    v∈neighbours es u ↔ (u,v)∈es ∨ (v,u)∈es := by
  induction es with
  | nil => simp [neighbours]
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    change v∈((if a==u then [b] else if b==u then [a] else [])++neighbours es u) ↔
      (u,v)∈((a,b)::es) ∨ (v,u)∈((a,b)::es)
    by_cases h1 : a=u
    · subst a
      by_cases h2 : b=u
      · subst b
        simp [ih,Prod.mk.injEq] <;> tauto
      · have h2' : u≠b := Ne.symm h2
        simp [h2,h2',ih,Prod.mk.injEq] <;> tauto
    · have h1' : u≠a := Ne.symm h1
      by_cases h2 : b=u
      · subst b
        simp [h1,h1',ih,Prod.mk.injEq] <;> tauto
      · have h2' : u≠b := Ne.symm h2
        simp [h1,h1',h2,h2',ih,Prod.mk.injEq] <;> tauto

theorem neighbours_nodup (es : List Edge) (u : Nat) (hn : es.Nodup)
    (ho : ∀ p∈es,p.1<p.2) : (neighbours es u).Nodup := by
  induction es with
  | nil => simp [neighbours]
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    obtain ⟨hne,hnt⟩ := List.nodup_cons.mp hn
    have hab : a<b := ho (a,b) (by simp)
    have ht : ∀ p∈es,p.1<p.2 := fun p hp=>ho p (List.mem_cons_of_mem _ hp)
    have hi := ih hnt ht
    change ((if a==u then [b] else if b==u then [a] else [])++neighbours es u).Nodup
    by_cases h1 : a=u
    · subst u
      have hh : b∉neighbours es a := by
        intro hb
        rcases (mem_neighbours es a b).mp hb with h|h
        · exact hne h
        · exact lt_asymm hab (ht (b,a) h)
      simpa [hh] using hi
    · by_cases h2 : b=u
      · subst u
        have hh : a∉neighbours es b := by
          intro ha
          rcases (mem_neighbours es b a).mp ha with h|h
          · exact lt_asymm hab (ht (b,a) h)
          · exact hne h
        simpa [h1,hh] using hi
      · simpa [h1,h2] using hi

end C9NineFourKey

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
namespace NineSpokeFourContext
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} (F : NineSpokeFourContext T)

theorem pairNat_injective : Function.Injective pairNat := by
  intro a b h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem pairNat_allowed : ∀ p : Fin 9×Fin 9,
    pairNat p∈C9NineFourKey.directAllowed ↔ p.1<p.2 ∧ 3≤cyclicDist9 p.1 p.2 := by
  decide +kernel

theorem numericList_nodup : (numericList T).Nodup :=
  List.Nodup.map pairNat_injective directList_nodup

include F in
theorem numericList_allowed (e : C9Loss4.Edge) (he : e∈numericList T) :
    e∈C9NineFourKey.directAllowed := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  have h := F.directList_edge p hp
  exact (pairNat_allowed p).mpr ⟨h.1,h.2.2⟩

noncomputable def sortedNumericList (T : Cycle9Frame G) : List C9Loss4.Edge :=
  C9NineFourKey.directAllowed.filter (fun e=>decide (e∈numericList T))

theorem sorted_sublist : (sortedNumericList T).Sublist C9NineFourKey.directAllowed :=
  List.filter_sublist

include F in
theorem sorted_perm : (sortedNumericList T).Perm (numericList T) := by
  apply (List.perm_ext_iff_of_nodup (C9NineFourKey.directAllowed_nodup.filter _) numericList_nodup).mpr
  intro e
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h=>h.2,fun h=>⟨F.numericList_allowed e h,h⟩⟩

include F in
theorem sorted_length : (sortedNumericList T).length=4 := by
  rw [F.sorted_perm.length_eq]
  simpa [numericList] using F.directList_length

include F in
theorem sorted_canonical (h : C9NineFourKey.canonicalDirect (numericList T)=true) :
    C9NineFourKey.canonicalDirect (sortedNumericList T)=true :=
  C9NineFourKey.canonical_perm F.sorted_perm.symm h

noncomputable def sortedCoords (T : Cycle9Frame G) : List C9Loss4.Edge :=
  (sortedNumericList T).map fun e=>(9+e.1,9+e.2)

include F in
theorem sortedCoords_perm : (sortedCoords T).Perm (directCoords (T:=T)) := by
  have h := F.sorted_perm.map (fun e=>(9+e.1,9+e.2))
  rw [numericList,List.map_map] at h
  exact h

include F in
theorem sorted_safe :
    (C9Loss4.safeEdges (C9Loss4.addEdges (List.replicate 32 0) baseEdges)
      (sortedCoords T)).isSome=true := by
  have hp : (baseEdges++sortedCoords T).Perm (coreEdges (T:=T)) :=
    F.sortedCoords_perm.append_left baseEdges
  have hsafe : C9Loss4.safeEdges (List.replicate 32 0) (baseEdges++sortedCoords T)=
      some (C9Loss4.addEdges (List.replicate 32 0) (baseEdges++sortedCoords T)) := by
    apply C9Loss4Native.safeEdges_native G (coreLab T) _ F.girth
    · intro e he
      have he' := hp.mem_iff.mp he
      have hb := F.coreEdges_bounds e he'
      exact ⟨by simpa using (lt_trans hb.1 (by decide : 18<32)),
        by simpa using (lt_trans hb.2.1 (by decide : 18<32)),hb.2.2,F.coreEdges_actual e he'⟩
    · exact (hp.map _).nodup_iff.mpr F.coreEdges_actual_nodup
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
  rw [C9NineFourKey.safe_append_suffix _ _ _ _ hsafe]
  rfl


include F in
theorem sorted_neighbours_mem (u : Fin 9) (v : Nat) :
    v∈C9Loss4.neighbours (sortedNumericList T) u.val ↔
      v∈(T.directNbr9 u).image Fin.val := by
  rw [C9NineFourKey.mem_neighbours]
  constructor
  · intro h
    rcases h with h|h
    · obtain ⟨p,hp,he⟩ := List.mem_map.mp (F.sorted_perm.mem_iff.mp h)
      have hu : p.1=u := Fin.ext (congrArg Prod.fst he)
      have ha := (F.directList_edge p hp).2.1
      rw [hu] at ha
      exact mem_image.mpr ⟨p.2,mem_filter.mpr ⟨by simp [F.reps_all],ha⟩,congrArg Prod.snd he⟩
    · obtain ⟨p,hp,he⟩ := List.mem_map.mp (F.sorted_perm.mem_iff.mp h)
      have hu : p.2=u := Fin.ext (congrArg Prod.snd he)
      have ha := (F.directList_edge p hp).2.1
      rw [hu] at ha
      exact mem_image.mpr ⟨p.1,mem_filter.mpr ⟨by simp [F.reps_all],ha.symm⟩,congrArg Prod.fst he⟩
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have ha := (mem_filter.mp hj).2
    have hm : orientFin u j∈directList (T:=T) :=
      (directList_mem _).mpr (F.orient_mem_direct ha)
    have hv : pairNat (orientFin u j)∈numericList T := List.mem_map.mpr ⟨_,hm,rfl⟩
    rcases orient_cases u j with h|h
    · exact Or.inl (F.sorted_perm.mem_iff.mpr (by simpa only [h,pairNat] using hv))
    · exact Or.inr (F.sorted_perm.mem_iff.mpr (by simpa only [h,pairNat] using hv))

include F in
theorem sorted_neighbours_nodup (u : Nat) :
    (C9Loss4.neighbours (sortedNumericList T) u).Nodup := by
  apply C9NineFourKey.neighbours_nodup _ _
  · exact F.sorted_perm.nodup_iff.mpr numericList_nodup
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (F.sorted_perm.mem_iff.mp hp)
    exact (F.directList_edge q hq).1

include F in
theorem sorted_degree (u : Fin 9) :
    (C9Loss4.neighbours (sortedNumericList T) u.val).length≤2 := by
  have he : (C9Loss4.neighbours (sortedNumericList T) u.val).toFinset=
      (T.directNbr9 u).image Fin.val := by
    ext v
    rw [List.mem_toFinset,F.sorted_neighbours_mem]
  have hc := congrArg Finset.card he
  rw [List.toFinset_card_of_nodup (F.sorted_neighbours_nodup _),
    card_image_of_injective _ Fin.val_injective] at hc
  rw [hc]
  exact F.direct_degree_bound u

include F in
/-- The canonical native direct list satisfies every finite directGood clause
independently of the remaining parent-slot/frame mapping. -/
theorem sorted_direct_contract (hc : C9NineFourKey.canonicalDirect (numericList T)=true) :
    (sortedNumericList T).Sublist C9NineFourKey.directAllowed ∧
    (sortedNumericList T).length=4 ∧
    ((List.range 9).all fun u=>decide ((C9Loss4.neighbours (sortedNumericList T) u).length≤2))=true ∧
    C9NineFourKey.canonicalDirect (sortedNumericList T)=true ∧
    (C9Loss4.safeEdges (C9Loss4.addEdges (List.replicate 32 0) baseEdges)
      (sortedCoords T)).isSome=true := by
  refine ⟨sorted_sublist,F.sorted_length,?_,F.sorted_canonical hc,F.sorted_safe⟩
  apply List.all_eq_true.mpr
  intro u hu
  exact decide_eq_true (F.sorted_degree ⟨u,List.mem_range.mp hu⟩)

end NineSpokeFourContext
end Cycle9Frame
end Erdos934Subcubic

#print axioms C9NineFourKey.directAllowed_nodup
#print axioms C9NineFourKey.canonical_perm
#print axioms C9NineFourKey.safe_append_suffix
#print axioms C9NineFourKey.mem_neighbours
#print axioms C9NineFourKey.neighbours_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.pairNat_injective
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.pairNat_allowed
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.numericList_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.numericList_allowed
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.sorted_sublist
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.sorted_perm
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.sorted_length
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.sorted_canonical
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.sortedCoords_perm
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.sorted_safe
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.sorted_neighbours_mem
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.sorted_neighbours_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.sorted_degree
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.sorted_direct_contract
