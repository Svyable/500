/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual t3 PP selection, unweighted arbitrary sublist and degree/girth
constraints. No monetary gate. -/
import CycleNineM9T3FrameFacts
import CycleNineM9T4PPBasic
namespace Erdos934Subcubic
open SimpleGraph Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
namespace NineSpokeThreeContext
open NineSpokeFourContext
namespace NativeCoreContext
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} {F : NineSpokeThreeContext T}
variable (K : NativeCoreContext F)
include K
noncomputable def ppList (K : NativeCoreContext F) : List C9Loss4.Edge :=
  (C9Loss4.unorderedPairs (List.range F.nativeParents.length)).filter fun e=>
    decide (G.Adj (K.lab (18+e.1)) (K.lab (18+e.2)))


theorem parent_count_le12 : F.nativeParents.length≤12 := by
  have h := K.len_parents
  have hc := K.lengthEq
  omega

theorem ppList_mem (e : C9Loss4.Edge) :
    e∈K.ppList ↔ e.1<e.2 ∧ e.2<F.nativeParents.length ∧
      G.Adj (K.lab (18+e.1)) (K.lab (18+e.2)) := by
  change e∈(C9Loss4.unorderedPairs (List.range F.nativeParents.length)).filter _ ↔ _
  have h : e∈C9Loss4.unorderedPairs (List.range F.nativeParents.length) ↔
      e.1<e.2 ∧ e.2<F.nativeParents.length := by
    rcases e with ⟨a,b⟩
    rw [C9NineFourKey.unorderedPairs_sorted_mem _ List.pairwise_lt_range]
    simp only [List.mem_range,Prod.fst,Prod.snd]
    omega
  rw [List.mem_filter,h]
  simp only [decide_eq_true_eq,and_assoc]

theorem ppList_nodup : K.ppList.Nodup := by
  unfold ppList
  exact (C9NineFourKey.unorderedPairs_nodup_of_nodup _ List.nodup_range).filter _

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
  List.filter_sublist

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
    have hne : u≠v := by intro h; subst v; exact ha.ne rfl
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
    rw [hd,hz]
    simp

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
      F.directContext.sortedCoords_perm.append_left baseEdges
    exact Or.inl (F.directContext.coreEdges_bounds e (hp.mem_iff.mp h)).1
  · exact Or.inr (C9NineThreeNativeKey.positiveEdges_shape _ _ F.native_shared_guard e h).2.2.2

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
end NineSpokeThreeContext
end Cycle9Frame
end Erdos934Subcubic

#print axioms C9NineFourKey.unorderedPairs_proj
#print axioms C9NineFourKey.unorderedPairs_sorted_mem
#print axioms C9NineFourKey.unorderedPairs_nodup_of_nodup
#print axioms C9NineFourKey.pairs_range_small
#print axioms C9NineFourKey.pairs_range_nodup_small
#print axioms C9NineFourKey.pairs_range_mem
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.parent_count_le12
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.ppList_mem
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.ppList_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.ppList_bounds
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.data_q_native
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.data_ell_native
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.pp_unweighted_sublist
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.ppNbr_mem
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.ppNbr_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.positive_index_exists
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.ppNbr_image
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.ppNbr_card
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.actual_pp_degree
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.actual_rem_eq
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.actual_rem_le2
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.ppPlaced_bounds
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.ppPlaced_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.core_one_lt18
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.ppFull_bounds
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.ppFull_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.ppFull_noSwap
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.ppFull_safe
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.ppPlaced_safe
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.placed_partial_row

#print axioms C9NineFourKey.filter_sublist_of_imp
