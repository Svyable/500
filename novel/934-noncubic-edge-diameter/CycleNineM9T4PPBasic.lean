/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Budget-free native positive-positive edge list, exact degree and safe insertion.
-/
import CycleNineM9T4Tariff
namespace C9NineFourKey
open C9Loss4 Finset
theorem unorderedPairs_proj {A : Type} (xs : List A) (e : A×A) (he : e∈unorderedPairs xs) :
    e.1∈xs ∧ e.2∈xs := by
  induction xs with
  | nil => simp [unorderedPairs] at he
  | cons x xs ih =>
    rcases List.mem_append.mp he with h|h
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact ⟨by simp,List.mem_cons_of_mem _ hy⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,List.mem_cons_of_mem _ (ih h).2⟩

theorem unorderedPairs_sorted_mem (xs : List Nat) (hs : xs.Pairwise (·<·)) (a b : Nat) :
    (a,b)∈unorderedPairs xs ↔ a∈xs ∧ b∈xs ∧ a<b := by
  induction xs with
  | nil => simp [unorderedPairs]
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.pairwise_cons.mp hs
    constructor
    · intro h
      rcases List.mem_append.mp h with h|h
      · obtain ⟨y,hy,he⟩ := List.mem_map.mp h
        obtain ⟨h1,h2⟩ := Prod.mk.inj he
        subst a
        subst b
        exact ⟨by simp,List.mem_cons_of_mem _ hy,hx _ hy⟩
      · obtain ⟨ha,hb,hab⟩ := (ih hxs).mp h
        exact ⟨List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb,hab⟩
    · rintro ⟨ha,hb,hab⟩
      rcases List.mem_cons.mp ha with rfl|haTail
      · have hb' : b∈xs := by
          rcases List.mem_cons.mp hb with h|h
          · omega
          · exact h
        exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨b,hb',rfl⟩))
      · have hb' : b∈xs := by
          rcases List.mem_cons.mp hb with rfl|h
          · have hh := hx _ haTail
            omega
          · exact h
        exact List.mem_append.mpr (Or.inr ((ih hxs).mpr ⟨haTail,hb',hab⟩))

theorem unorderedPairs_nodup_of_nodup {A : Type} (xs : List A) (h : xs.Nodup) :
    (unorderedPairs xs).Nodup := by
  induction xs with
  | nil => simp [unorderedPairs]
  | cons x xs ih =>
    have h' := List.nodup_cons.mp h
    change ((xs.map (Prod.mk x))++unorderedPairs xs).Nodup
    apply List.Nodup.append
    · exact h'.2.map (fun _ _ h=>congrArg Prod.snd h)
    · exact ih h'.2
    · rw [List.disjoint_left]
      intro p hp he
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
      exact h'.1 (unorderedPairs_proj xs (x,y) he).1

theorem pairs_range_small : ∀ n : Fin 11, ∀ a b : Fin 10,
    (a.val,b.val)∈unorderedPairs (List.range n.val) ↔ a.val<b.val ∧ b.val<n.val := by
  intro n a b
  rw [unorderedPairs_sorted_mem _ List.pairwise_lt_range]
  simp only [List.mem_range]
  omega
theorem pairs_range_nodup_small : ∀ n : Fin 11,(unorderedPairs (List.range n.val)).Nodup := by
  intro n
  exact unorderedPairs_nodup_of_nodup _ List.nodup_range

theorem pairs_range_mem {n : Nat} (hn : n≤10) (e : Edge) :
    e∈unorderedPairs (List.range n) ↔ e.1<e.2 ∧ e.2<n := by
  constructor
  · intro he
    have hp := unorderedPairs_proj _ _ he
    have ha := List.mem_range.mp hp.1
    have hb := List.mem_range.mp hp.2
    exact (pairs_range_small ⟨n,by omega⟩ ⟨e.1,by omega⟩ ⟨e.2,by omega⟩).mp he
  · intro he
    exact (pairs_range_small ⟨n,by omega⟩ ⟨e.1,by omega⟩ ⟨e.2,by omega⟩).mpr he


theorem filter_sublist_of_imp {A : Type*} (xs : List A) (p q : A→Bool)
    (h : ∀ e∈xs,p e=true→q e=true) :
    (xs.filter p).Sublist (xs.filter q) := by
  induction xs with
  | nil => exact List.Sublist.slnil
  | cons x xs ih =>
    have hh := ih (fun e he=>h e (List.mem_cons_of_mem _ he))
    cases hp : p x <;> cases hq : q x
    · simpa [List.filter_cons,hp,hq] using hh
    · simpa [List.filter_cons,hp,hq] using hh.cons x
    · have he := h x (by simp) hp
      rw [hq] at he
      simp at he
    · simpa [List.filter_cons,hp,hq] using hh.cons_cons x


end C9NineFourKey

namespace Erdos934Subcubic
open SimpleGraph Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
namespace NineSpokeFourContext
namespace NativeCoreContext
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} {F : NineSpokeFourContext T}
variable (K : NativeCoreContext F)
include K
noncomputable def ppList (K : NativeCoreContext F) : List C9Loss4.Edge :=
  (C9Loss4.unorderedPairs (List.range F.nativeParents.length)).filter fun e=>
    decide (G.Adj (K.lab (18+e.1)) (K.lab (18+e.2)))


theorem parent_count_le10 : F.nativeParents.length≤10 := by
  have h := K.len_parents
  have hc := K.lengthEq
  omega

theorem ppList_mem (e : C9Loss4.Edge) :
    e∈K.ppList ↔ e.1<e.2 ∧ e.2<F.nativeParents.length ∧
      G.Adj (K.lab (18+e.1)) (K.lab (18+e.2)) := by
  change e∈(C9Loss4.unorderedPairs (List.range F.nativeParents.length)).filter _ ↔ _
  rw [List.mem_filter,C9NineFourKey.pairs_range_mem K.parent_count_le10]
  simp only [decide_eq_true_eq,and_assoc]

theorem ppList_nodup : K.ppList.Nodup := by
  unfold ppList
  exact (C9NineFourKey.pairs_range_nodup_small ⟨F.nativeParents.length,by have h:=K.parent_count_le10; omega⟩).filter _

theorem ppList_bounds (e : C9Loss4.Edge) (he : e∈K.ppList) :
    e.1<K.xs.length ∧ e.2<K.xs.length ∧ e.1<e.2 := by
  have h := (K.ppList_mem e).mp he
  have hlen := K.len_parents
  omega

theorem data_q_native {u : Nat} (hu : u<K.xs.length) :
    K.d.q.getD u 0=T.qR1 (K.lab (18+u)) := (K.data_q_at hu).trans (K.parent_card hu)
theorem data_ell_native {u : Nat} (hu : u<K.xs.length) :
    K.d.ell.getD u 0=T.lR1 (K.lab (18+u)) := by
  change K.d.q.getD u 0=T.lR1 (K.lab (18+u))
  rw [K.data_q_native hu,F.raw_eq_q (T.L_outer_R1 (K.positive_vertex_mem hu))]


theorem pp_unweighted_sublist :
    K.ppList.Sublist (C9Loss4.unorderedPairs (List.range F.nativeParents.length)) :=
  List.filter_sublist _

theorem ppNbr_mem (u v : Nat) :
    v∈C9Loss4.neighbours K.ppList u ↔
      u<K.xs.length ∧ v<K.xs.length ∧ G.Adj (K.lab (18+u)) (K.lab (18+v)) := by
  rw [C9NineFourKey.mem_neighbours]
  constructor
  · rintro (h|h)
    · have hb := K.ppList_bounds (u,v) h
      exact ⟨hb.1,hb.2.1,((K.ppList_mem (u,v)).mp h).2.2⟩
    · have hb := K.ppList_bounds (v,u) h
      exact ⟨hb.2.1,hb.1,((K.ppList_mem (v,u)).mp h).2.2.symm⟩
  · rintro ⟨hu,hv,ha⟩
    have hne : u≠v := by intro h; subst v; exact G.loopless _ ha
    have hl := K.len_parents
    rcases lt_or_gt_of_ne hne with h|h
    · exact Or.inl ((K.ppList_mem (u,v)).mpr ⟨h,by omega,ha⟩)
    · exact Or.inr ((K.ppList_mem (v,u)).mpr ⟨h,by omega,ha.symm⟩)

theorem ppNbr_nodup (u : Nat) : (C9Loss4.neighbours K.ppList u).Nodup :=
  C9NineFourKey.neighbours_nodup _ _ K.ppList_nodup
    (fun e he=>(K.ppList_bounds e he).2.2)

theorem positive_index_exists {v : V} (hv : v∈T.L9s) :
    ∃ u, u<K.xs.length ∧ K.lab (18+u)=v := by
  have hm : v∈K.xs := List.mem_toFinset.mp (K.image.symm ▸ hv)
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
  exact ⟨i.val,i.isLt,(K.lab_positive i.isLt).trans hi⟩

theorem ppNbr_image {u : Nat} (hu : u<K.xs.length) :
    ((C9Loss4.neighbours K.ppList u).toFinset.image (fun v=>K.lab (18+v)))=
      G.neighborFinset (K.lab (18+u))∩T.L9s := by
  ext v
  rw [Finset.mem_image,mem_inter,G.mem_neighborFinset]
  constructor
  · rintro ⟨w,hw,rfl⟩
    have h := (K.ppNbr_mem u w).mp (List.mem_toFinset.mp hw)
    exact ⟨h.2.2,K.positive_vertex_mem h.2.1⟩
  · rintro ⟨ha,hL⟩
    obtain ⟨w,hw,rfl⟩ := K.positive_index_exists hL
    exact ⟨w,List.mem_toFinset.mpr ((K.ppNbr_mem u w).mpr ⟨hu,hw,ha⟩),rfl⟩

theorem ppNbr_card {u : Nat} (hu : u<K.xs.length) :
    (C9Loss4.neighbours K.ppList u).length=T.dL1 (K.lab (18+u)) := by
  have h := congrArg Finset.card (K.ppNbr_image hu)
  rw [Finset.card_image_of_injOn (by
    intro a ha b hb he
    have ha' := ((K.ppNbr_mem u a).mp (List.mem_toFinset.mp ha)).2.1
    have hb' := ((K.ppNbr_mem u b).mp (List.mem_toFinset.mp hb)).2.1
    have hc := K.lab_inj (K.positive_lt_n ha') (K.positive_lt_n hb') he
    omega),List.toFinset_card_of_nodup (K.ppNbr_nodup u)] at h
  exact h

theorem actual_pp_degree (u : Nat) :
    K.d.q.getD u 0+(C9Loss4.neighbours K.ppList u).length≤3 := by
  by_cases hu : u<K.xs.length
  · rw [K.data_q_native hu,K.ppNbr_card hu]
    have h := F.qd3 (T.L_outer_R1 (K.positive_vertex_mem hu))
    have h2 := T.degLZ_R1 (K.lab (18+u))
    omega
  · have hz : (C9Loss4.neighbours K.ppList u)=[] := by
      cases h : C9Loss4.neighbours K.ppList u with
      | nil => rfl
      | cons v vs =>
        have hv : v∈C9Loss4.neighbours K.ppList u := by simp [h]
        exact False.elim (hu ((K.ppNbr_mem u v).mp hv).1)
    have hd : K.d.q.getD u 0=0 := by
      have hl := K.len_parents
      change (F.nativeParents.map List.length).getD u 0=0
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simpa using (show F.nativeParents.length≤u by omega))]
    simp [hz,hd]

theorem actual_rem_eq {u : Nat} (hu : u<K.xs.length) :
    3-K.d.q.getD u 0-(C9Loss4.neighbours K.ppList u).length=
      T.dZ1 (K.lab (18+u)) := by
  rw [K.data_q_native hu,K.ppNbr_card hu]
  have hh := F.qd3 (T.L_outer_R1 (K.positive_vertex_mem hu))
  have h := T.degLZ_R1 (K.lab (18+u))
  omega

theorem actual_rem_le2 {u : Nat} (hu : u<K.xs.length) :
    T.dZ1 (K.lab (18+u))≤2 := by
  have hq := T.L_qpos_R1 (K.positive_vertex_mem hu)
  have hh := F.qd3 (T.L_outer_R1 (K.positive_vertex_mem hu))
  have h := T.degLZ_R1 (K.lab (18+u))
  omega

noncomputable def ppPlaced (K : NativeCoreContext F) : List C9Loss4.Edge :=
  K.ppList.map (fun e=>(18+e.1,18+e.2))

theorem ppPlaced_bounds (e : C9Loss4.Edge) (he : e∈K.ppPlaced) :
    18≤e.1 ∧ e.1<e.2 ∧ e.2<K.n ∧ G.Adj (K.lab e.1) (K.lab e.2) := by
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  have h := K.ppList_bounds f hf
  refine ⟨by omega,by omega,K.positive_lt_n h.2.1,((K.ppList_mem f).mp hf).2.2⟩

theorem ppPlaced_nodup : K.ppPlaced.Nodup := by
  apply K.ppList_nodup.map
  intro e f h
  apply Prod.ext
  · have h1 := congrArg Prod.fst h
    change 18+e.1=18+f.1 at h1
    omega
  · have h2 := congrArg Prod.snd h
    change 18+e.2=18+f.2 at h2
    omega

theorem core_one_lt18 (e : C9Loss4.Edge) (he : e∈F.nativeFullCoreEdges) :
    e.1<18 ∨ e.2<18 := by
  rcases List.mem_append.mp he with h|h
  · have hp : (baseEdges++sortedCoords T).Perm (coreEdges (T:=T)) :=
      F.sortedCoords_perm.append_left baseEdges
    exact Or.inl (F.coreEdges_bounds e (hp.mem_iff.mp h)).1
  · exact Or.inr (C9NineFourKey.positiveEdges_shape _ _ F.native_shared_guard e h).2.2.2

noncomputable def ppFullEdges (K : NativeCoreContext F) : List C9Loss4.Edge :=
  F.nativeFullCoreEdges++K.ppPlaced

theorem ppFull_bounds (e : C9Loss4.Edge) (he : e∈K.ppFullEdges) :
    e.1<K.n ∧ e.2<K.n ∧ e.1≠e.2 ∧ G.Adj (K.lab e.1) (K.lab e.2) := by
  rcases List.mem_append.mp he with h|h
  · have hb := F.native_core_bounds e h
    rw [←K.len_parents] at hb
    exact ⟨hb.1,hb.2.1,hb.2.2,F.native_core_actual K.xs K.masks e h⟩
  · have hb := K.ppPlaced_bounds e h
    exact ⟨lt_trans hb.2.1 hb.2.2.1,hb.2.2.1,hb.2.1.ne,hb.2.2.2⟩

theorem ppFull_nodup : K.ppFullEdges.Nodup := by
  apply List.Nodup.append F.native_core_nodup K.ppPlaced_nodup
  rw [List.disjoint_left]
  intro e he hp
  have h := K.core_one_lt18 e he
  have ht := K.ppPlaced_bounds e hp
  omega

theorem ppFull_noSwap (e f : C9Loss4.Edge) (he : e∈K.ppFullEdges)
    (hf : f∈K.ppFullEdges) : e≠f.swap := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_swap,Prod.snd_swap] at h1 h2
  rcases List.mem_append.mp he with he|he <;> rcases List.mem_append.mp hf with hf|hf
  · exact F.native_core_noSwap e f he hf h
  · have hc := K.core_one_lt18 e he
    have hp := K.ppPlaced_bounds f hf
    omega
  · have hc := K.core_one_lt18 f hf
    have hp := K.ppPlaced_bounds e he
    omega
  · have hp := K.ppPlaced_bounds e he
    have hq := K.ppPlaced_bounds f hf
    omega

theorem ppFull_safe :
    C9Loss4.safeEdges (List.replicate 32 0) K.ppFullEdges=
      some (C9Loss4.addEdges (List.replicate 32 0) K.ppFullEdges) := by
  apply C9Loss4Native.safeEdges_native G K.lab _ F.girth
  · intro e he
    have hb := K.ppFull_bounds e he
    have hl := K.lengthEq
    change e.1<18+K.xs.length ∧ e.2<18+K.xs.length ∧ _ at hb
    refine ⟨?_,?_,hb.2.2.1,hb.2.2.2⟩ <;> simp <;> omega
  · apply List.Nodup.map_on _ K.ppFull_nodup
    intro e he f hf h
    have hb := K.ppFull_bounds e he
    have hc := K.ppFull_bounds f hf
    change s(K.lab e.1,K.lab e.2)=s(K.lab f.1,K.lab f.2) at h
    rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Prod.ext (K.lab_inj hb.1 hc.1 h1) (K.lab_inj hb.2.1 hc.2.1 h2)
    · exact False.elim (K.ppFull_noSwap e f he hf
        (Prod.ext (K.lab_inj hb.1 hc.2.1 h1) (K.lab_inj hb.2.1 hc.1 h2)))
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

theorem ppPlaced_safe :
    C9Loss4.safeEdges K.g K.ppPlaced=some (C9Loss4.addEdges K.g K.ppPlaced) := by
  have h := C9NineFourKey.safe_append_suffix (List.replicate 32 0)
    F.nativeFullCoreEdges K.ppPlaced _ K.ppFull_safe
  simpa [ppFullEdges,C9Loss4.addEdges,List.foldl_append] using h

theorem placed_partial_row (pp : List C9Loss4.Edge) (hs : pp.Sublist K.ppList)
    (a b : Nat) (h : ((C9Loss4.addEdges K.g (pp.map fun e=>(18+e.1,18+e.2))).getD a 0).testBit b=true) :
    a<K.n ∧ b<K.n ∧ G.Adj (K.lab a) (K.lab b) := by
  have h' : ((C9Loss4.addEdges (List.replicate 32 0)
      (F.nativeFullCoreEdges++pp.map fun e=>(18+e.1,18+e.2))).getD a 0).testBit b=true := by
    simpa [C9Loss4.addEdges,List.foldl_append] using h
  have hb : ∀ e∈F.nativeFullCoreEdges++pp.map (fun e=>(18+e.1,18+e.2)),
      e.1<32 ∧ e.2<32 ∧ e.1≠e.2 := by
    intro e he
    have hh := K.ppFull_bounds e (List.mem_append.mpr (by
      rcases List.mem_append.mp he with h|h
      · exact Or.inl h
      · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
        exact Or.inr (List.mem_map.mpr ⟨f,hs.subset hf,rfl⟩)))
    have hl := K.lengthEq
    change e.1<18+K.xs.length ∧ e.2<18+K.xs.length ∧ _ at hh
    omega
  obtain ⟨e,he,hh⟩ := (C9NineFourKey.addEdges_zero_row_iff _ hb a b).mp h'
  have hh' := K.ppFull_bounds e (List.mem_append.mpr (by
    rcases List.mem_append.mp he with h|h
    · exact Or.inl h
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
      exact Or.inr (List.mem_map.mpr ⟨f,hs.subset hf,rfl⟩)))
  rcases hh with h|h
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change a=e.1 at h1
    change b=e.2 at h2
    rw [h1,h2]
    exact ⟨hh'.1,hh'.2.1,hh'.2.2.2⟩
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_swap,Prod.snd_swap] at h1 h2
    rw [h1,h2]
    exact ⟨hh'.2.1,hh'.1,hh'.2.2.2.symm⟩

end NativeCoreContext
end NineSpokeFourContext
end Cycle9Frame
end Erdos934Subcubic

#print axioms C9NineFourKey.unorderedPairs_proj
#print axioms C9NineFourKey.unorderedPairs_sorted_mem
#print axioms C9NineFourKey.unorderedPairs_nodup_of_nodup
#print axioms C9NineFourKey.pairs_range_small
#print axioms C9NineFourKey.pairs_range_nodup_small
#print axioms C9NineFourKey.pairs_range_mem
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.parent_count_le10
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppList_mem
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppList_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppList_bounds
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.data_q_native
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.data_ell_native
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.pp_unweighted_sublist
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppNbr_mem
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppNbr_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.positive_index_exists
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppNbr_image
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppNbr_card
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.actual_pp_degree
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.actual_rem_eq
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.actual_rem_le2
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppPlaced_bounds
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppPlaced_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.core_one_lt18
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppFull_bounds
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppFull_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppFull_noSwap
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppFull_safe
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppPlaced_safe
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.placed_partial_row

#print axioms C9NineFourKey.filter_sublist_of_imp
