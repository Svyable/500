/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Native PP selection, exact weighted budget and demand-clause witness.
-/
import CycleNineM9T4Tariff
namespace C9NineFourKey
open C9Loss4 Finset

def edgeCost (d : Data) (e : Edge) : Nat :=
  d.q.getD e.1 0*d.ell.getD e.2 0+d.q.getD e.2 0*d.ell.getD e.1 0

def ppAllowed (ps : List (List Nat)) (d : Data) (budget : Nat) : List Edge :=
  (unorderedPairs (List.range ps.length)).filter fun e=>
    decide (ppCost d [e]≤budget) && !near d.g (18+e.1) (18+e.2) 4

def parentTouches (ps : List (List Nat)) (u : Nat) (a : Edge) : Bool :=
  (ps.getD u []).any fun v=>9+v==a.1 || 9+v==a.2
def crossesDemand (ps : List (List Nat)) (a b e : Edge) : Bool :=
  (parentTouches ps e.1 a && parentTouches ps e.2 b) ||
  (parentTouches ps e.2 a && parentTouches ps e.1 b)
def coreFar (g : Graph) (a b : Edge) : Bool :=
  !near g a.1 b.1 3 && !near g a.1 b.2 3 &&
  !near g a.2 b.1 3 && !near g a.2 b.2 3
def demandValid (bs : List Edge) (g : Graph) (r : (Edge×Edge)×Nat) : Bool :=
  bs.contains r.1.1 && bs.contains r.1.2 && coreFar g r.1.1 r.1.2
def demandClause (ps : List (List Nat)) (d : Data) (budget : Nat) (r : (Edge×Edge)×Nat) :
    List Edge×Nat :=
  ((ppAllowed ps d budget).filter (crossesDemand ps r.1.1 r.1.2),r.2)
def clauseMet (pp : List Edge) (c : List Edge×Nat) : Bool :=
  pp.any fun e=>c.1.contains e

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

theorem bool_not_true_false (b : Bool) (h : (!b)=true) : b=false := by cases b <;> simp_all

theorem ppCost_sum (d : Data) (pp : List Edge) :
    ppCost d pp=(pp.map (edgeCost d)).sum := by
  unfold ppCost edgeCost
  rw [foldAdd_sum,Nat.zero_add]


theorem ordered_pairs_disjoint (A : Finset Edge) (h : ∀ e∈A,e.1<e.2) :
    Disjoint A (A.image Prod.swap) := by
  rw [Finset.disjoint_left]
  intro e he hImg
  obtain ⟨f,hf,heq⟩ := mem_image.mp hImg
  have h1 := h e he
  have h2 := h f hf
  rw [←heq] at h1
  exact lt_asymm h2 h1

theorem ordered_pairs_sum (A : Finset Edge) (h : ∀ e∈A,e.1<e.2) (w : Edge→Nat) :
    (∑ e∈A,w e+w e.swap)=∑ e∈A∪A.image Prod.swap,w e := by
  rw [sum_union (ordered_pairs_disjoint A h),sum_image (fun a _ b _ he=>Prod.swap_injective he),sum_add_distrib]

end C9NineFourKey
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 15000000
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

noncomputable def nativeBudget (_K : NativeCoreContext F) : Nat := 16-8*F.sortedShared.length
noncomputable def nativeBaseEdges (_K : NativeCoreContext F) : List C9Loss4.Edge := baseEdges++sortedCoords T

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

noncomputable def ppOrdered (K : NativeCoreContext F) : Finset C9Loss4.Edge :=
  K.ppList.toFinset ∪ K.ppList.toFinset.image Prod.swap

def edgeW (T : Cycle9Frame G) (p : V×V) : Nat := T.qR1 p.1*T.lR1 p.2
noncomputable def idxEdge (K : NativeCoreContext F) (e : C9Loss4.Edge) : V×V :=
  (K.lab (18+e.1),K.lab (18+e.2))

theorem ppOrdered_props (e : C9Loss4.Edge) (he : e∈K.ppOrdered) :
    e.1<K.xs.length ∧ e.2<K.xs.length ∧
      G.Adj (K.lab (18+e.1)) (K.lab (18+e.2)) := by
  rcases mem_union.mp he with h|h
  · have hl := List.mem_toFinset.mp h
    have hb := K.ppList_bounds e hl
    exact ⟨hb.1,hb.2.1,((K.ppList_mem e).mp hl).2.2⟩
  · obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    have hl := List.mem_toFinset.mp hf
    have hb := K.ppList_bounds f hl
    exact ⟨hb.2.1,hb.1,((K.ppList_mem f).mp hl).2.2.symm⟩

theorem ppCost_ordered :
    C9Loss4.ppCost K.d K.ppList=∑ e∈K.ppOrdered,edgeW T (K.idxEdge e) := by
  rw [C9NineFourKey.ppCost_sum,←List.sum_toFinset _ K.ppList_nodup]
  calc
    _ = ∑ e∈K.ppList.toFinset,(edgeW T (K.idxEdge e)+edgeW T (K.idxEdge e.swap)) := by
      apply sum_congr rfl
      intro e he
      rw [List.mem_toFinset] at he
      have h := K.ppList_bounds e he
      unfold C9NineFourKey.edgeCost
      rw [K.data_q_native h.1,K.data_q_native h.2.1,K.data_ell_native h.1,K.data_ell_native h.2.1]
      rfl
    _ = _ := C9NineFourKey.ordered_pairs_sum K.ppList.toFinset (fun e he=>by
      rw [List.mem_toFinset] at he
      exact ((K.ppList_mem e).mp he).1) (fun e=>edgeW T (K.idxEdge e))

omit K in
def outerOrdered (T : Cycle9Frame G) : Finset (V×V) :=
  (T.O9s.product T.O9s).filter fun e=>G.Adj e.1 e.2

theorem ppOrdered_native_subset :
    K.ppOrdered.image K.idxEdge⊆outerOrdered T := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  have hh := K.ppOrdered_props p hp
  exact mem_filter.mpr ⟨mem_product.mpr
    ⟨T.L_outer_R1 (K.positive_vertex_mem hh.1),T.L_outer_R1 (K.positive_vertex_mem hh.2.1)⟩,hh.2.2⟩

theorem ppOrdered_native_inj :
    ∀ a∈K.ppOrdered,∀ b∈K.ppOrdered,K.idxEdge a=K.idxEdge b→a=b := by
  intro a ha b hb h
  have hA := K.ppOrdered_props a ha
  have hB := K.ppOrdered_props b hb
  have h1 : 18+a.1=18+b.1 := K.lab_inj (K.positive_lt_n hA.1) (K.positive_lt_n hB.1) (congrArg Prod.fst h)
  have h2 : 18+a.2=18+b.2 := K.lab_inj (K.positive_lt_n hA.2.1) (K.positive_lt_n hB.2.1) (congrArg Prod.snd h)
  exact Prod.ext (by omega) (by omega)

omit K in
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

theorem ppCost_le_budget : C9Loss4.ppCost K.d K.ppList≤K.nativeBudget := by
  have hle := sum_le_sum_of_subset_of_nonneg (f:=edgeW T) K.ppOrdered_native_subset
    (fun _ _ _=>Nat.zero_le _)
  rw [sum_image K.ppOrdered_native_inj,←K.ppCost_ordered,outerOrdered_cost] at hle
  have h := F.cost_and_count.2
  unfold nativeBudget
  rw [F.shared_sorted_length]
  omega

theorem ppCost_single_le {e : C9Loss4.Edge} (he : e∈K.ppList) :
    C9Loss4.ppCost K.d [e]≤K.nativeBudget := by
  have hle := single_le_sum (f:=C9NineFourKey.edgeCost K.d) (fun _ _=>Nat.zero_le _) (List.mem_toFinset.mpr he)
  rw [List.sum_toFinset _ K.ppList_nodup,←C9NineFourKey.ppCost_sum] at hle
  exact le_trans (show C9Loss4.ppCost K.d [e]≤C9Loss4.ppCost K.d K.ppList from by
    simpa [C9NineFourKey.ppCost_sum] using hle) K.ppCost_le_budget

theorem row_actual_bounds {a b : Nat} (hr : (K.g.getD a 0).testBit b=true) :
    G.Adj (K.lab a) (K.lab b) ∧ a<K.n ∧ b<K.n ∧ (a<18 ∨ b<18) := by
  obtain ⟨e,he,hh|hh⟩ := (K.row_iff _ _).mp hr
  · have hb := F.native_core_bounds e he
    have ha := F.native_core_actual K.xs K.masks e he
    rw [←hh] at hb ha he
    have hlen := K.len_parents
    have hinc : a<18 ∨ b<18 := by
      rcases List.mem_append.mp he with he|he
      · have hp : (baseEdges++sortedCoords T).Perm (coreEdges (T:=T)) := F.sortedCoords_perm.append_left baseEdges
        exact Or.inl (F.coreEdges_bounds _ (hp.mem_iff.mp he)).1
      · exact Or.inr (C9NineFourKey.positiveEdges_shape _ _ F.native_shared_guard _ he).2.2.2
    exact ⟨ha,by change a<18+K.xs.length; omega,by change b<18+K.xs.length; omega,hinc⟩
  · have heq : e=(b,a) := by simpa using (congrArg Prod.swap hh).symm
    rw [heq] at he
    have hb := F.native_core_bounds _ he
    have ha := F.native_core_actual K.xs K.masks _ he
    have hlen := K.len_parents
    have hinc : a<18 ∨ b<18 := by
      rcases List.mem_append.mp he with he|he
      · have hp : (baseEdges++sortedCoords T).Perm (coreEdges (T:=T)) := F.sortedCoords_perm.append_left baseEdges
        exact Or.inl (F.coreEdges_bounds _ (hp.mem_iff.mp he)).2.1
      · exact Or.inl (C9NineFourKey.positiveEdges_shape _ _ F.native_shared_guard _ he).2.2.2
    exact ⟨ha.symm,by change a<18+K.xs.length; omega,by change b<18+K.xs.length; omega,hinc⟩

theorem ppList_near_false (e : C9Loss4.Edge) (he : e∈K.ppList) :
    C9Loss4.near K.g (18+e.1) (18+e.2) 4=false := by
  have hb := K.ppList_bounds e he
  have ha := ((K.ppList_mem e).mp he).2.2
  by_contra hn
  have ht : C9Loss4.near K.g (18+e.1) (18+e.2) 4=true := by
    cases h : C9Loss4.near K.g (18+e.1) (18+e.2) 4 <;> simp_all
  have hw := C9Loss4.near_sound _ _ _ _ ht
  apply C9Loss4Native.rowWithin_excluded_edge G K.lab K.g F.girth ha _ hw
  intro a b hr
  obtain ⟨hadj,hA,hB,hinc⟩ := K.row_actual_bounds hr
  refine ⟨hadj,?_⟩
  intro hEq
  change s(K.lab a,K.lab b)=s(K.lab (18+e.1),K.lab (18+e.2)) at hEq
  rcases Sym2.eq_iff.mp hEq with ⟨h1,h2⟩|⟨h1,h2⟩
  · have ha' := K.lab_inj hA (K.positive_lt_n hb.1) h1
    have hb' := K.lab_inj hB (K.positive_lt_n hb.2.1) h2
    omega
  · have ha' := K.lab_inj hA (K.positive_lt_n hb.2.1) h1
    have hb' := K.lab_inj hB (K.positive_lt_n hb.1) h2
    omega

theorem ppList_sublist : K.ppList.Sublist
    (C9NineFourKey.ppAllowed F.nativeParents K.d K.nativeBudget) := by
  unfold ppList C9NineFourKey.ppAllowed
  apply C9NineFourKey.filter_sublist_of_imp
  intro e he h
  have hm : e∈K.ppList := List.mem_filter.mpr ⟨he,h⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨K.ppCost_single_le hm,congrArg Bool.not (K.ppList_near_false e hm)⟩


theorem nativeBase_bounds (e : C9Loss4.Edge) (he : e∈K.nativeBaseEdges) :
    e.1<18 ∧ e.2<18 ∧ e.1≠e.2 := by
  have hp : (baseEdges++sortedCoords T).Perm (coreEdges (T:=T)) :=
    F.sortedCoords_perm.append_left baseEdges
  exact F.coreEdges_bounds e (hp.mem_iff.mp he)

theorem nativeBase_actual (e : C9Loss4.Edge) (he : e∈K.nativeBaseEdges) :
    G.Adj (K.lab e.1) (K.lab e.2) :=
  F.native_core_actual K.xs K.masks e (List.mem_append.mpr (Or.inl he))

theorem row_to_parent {a u : Nat} (ha : a<18) (_hu : u<K.xs.length)
    (h : (K.g.getD a 0).testBit (18+u)=true) :
    ∃ v∈F.nativeParents.getD u [],9+v=a := by
  obtain ⟨e,he,hh|hh⟩ := (K.row_iff _ _).mp h
  · rw [←hh] at he
    rcases List.mem_append.mp he with he|he
    · have hb := K.nativeBase_bounds _ he
      omega
    · have hb := C9NineFourKey.positiveEdges_shape _ _ F.native_shared_guard _ he
      omega
  · have heq : e=(18+u,a) := by simpa using (congrArg Prod.swap hh).symm
    rw [heq] at he
    rcases List.mem_append.mp he with he|he
    · have hb := K.nativeBase_bounds _ he
      omega
    · obtain ⟨u',hu',he⟩ := List.mem_flatMap.mp he
      obtain ⟨v,hv,heq⟩ := List.mem_map.mp he
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      change 18+u'=18+u at h1
      change 9+v=a at h2
      have h3 : u'=u := by omega
      exact ⟨v,h3 ▸ hv,h2⟩

theorem parentTouches_of_row (a : C9Loss4.Edge) {x u : Nat} (hx : x=a.1∨x=a.2)
    (hxb : x<18) (hu : u<K.xs.length) (h : (K.g.getD x 0).testBit (18+u)=true) :
    C9NineFourKey.parentTouches F.nativeParents u a=true := by
  obtain ⟨v,hv,he⟩ := K.row_to_parent hxb hu h
  apply List.any_eq_true.mpr
  refine ⟨v,hv,?_⟩
  rcases hx with h|h
  · simp [he,h]
  · simp [he,h]

theorem demand_walk_crosses (a b : C9Loss4.Edge) {x y : Nat}
    (hx : x=a.1∨x=a.2) (hy : y=b.1∨y=b.2)
    (hxb : x<18) (hyb : y<18)
    (p : G.Walk (K.lab x) (K.lab y)) (hp : p.length≤3)
    (hn : C9Loss4.near K.g x y 3=false) :
    ∃ e∈K.ppList,C9NineFourKey.crossesDemand F.nativeParents a b e=true := by
  rcases K.rowWithin_three_core_cases p hp x y hxb hyb rfl rfl with hw|⟨u,hu,v,hv,ha,h1,h2⟩
  · have hnear := C9Loss4.near_complete _ _ _ _ hw
    rw [hn] at hnear
    simp at hnear
  · have htu := K.parentTouches_of_row a hx hxb hu h1
    have htv := K.parentTouches_of_row b hy hyb hv (K.row_symm h2)
    have hne : u≠v := by intro h; subst v; exact ha.ne rfl
    have hlen := K.len_parents
    rcases lt_or_gt_of_ne hne with h|h
    · refine ⟨(u,v),(K.ppList_mem _).mpr ⟨h,by omega,ha⟩,?_⟩
      simp [C9NineFourKey.crossesDemand,htu,htv]
    · refine ⟨(v,u),(K.ppList_mem _).mpr ⟨h,by omega,ha.symm⟩,?_⟩
      simp [C9NineFourKey.crossesDemand,htu,htv]

theorem valid_demand_clause_met (r : (C9Loss4.Edge×C9Loss4.Edge)×Nat)
    (hr : C9NineFourKey.demandValid K.nativeBaseEdges K.g r=true) :
    C9NineFourKey.clauseMet K.ppList
      (C9NineFourKey.demandClause F.nativeParents K.d K.nativeBudget r)=true := by
  have h : (K.nativeBaseEdges.contains r.1.1=true) ∧
      (K.nativeBaseEdges.contains r.1.2=true) ∧ C9NineFourKey.coreFar K.g r.1.1 r.1.2=true := by
    simpa [C9NineFourKey.demandValid,and_assoc] using hr
  let a := r.1.1
  let b := r.1.2
  have ha : a∈K.nativeBaseEdges := List.contains_iff_mem.mp h.1
  have hb : b∈K.nativeBaseEdges := List.contains_iff_mem.mp h.2.1
  have hfar : C9NineFourKey.coreFar K.g a b=true := h.2.2
  have hab := K.nativeBase_bounds a ha
  have hbb := K.nativeBase_bounds b hb
  obtain ⟨x,hx,y,hy,p,hp⟩ := near_edges G F.noFar
    (K.nativeBase_actual a ha) (K.nativeBase_actual b hb)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  have hex : ∃ e∈K.ppList,C9NineFourKey.crossesDemand F.nativeParents a b e=true := by
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · apply K.demand_walk_crosses a b (Or.inl rfl) (Or.inl rfl) hab.1 hbb.1 p (by omega)
      apply C9NineFourKey.bool_not_true_false
      simp only [C9NineFourKey.coreFar,Bool.and_eq_true] at hfar
      tauto
    · apply K.demand_walk_crosses a b (Or.inl rfl) (Or.inr rfl) hab.1 hbb.2.1 p (by omega)
      apply C9NineFourKey.bool_not_true_false
      simp only [C9NineFourKey.coreFar,Bool.and_eq_true] at hfar
      tauto
    · apply K.demand_walk_crosses a b (Or.inr rfl) (Or.inl rfl) hab.2.1 hbb.1 p (by omega)
      apply C9NineFourKey.bool_not_true_false
      simp only [C9NineFourKey.coreFar,Bool.and_eq_true] at hfar
      tauto
    · apply K.demand_walk_crosses a b (Or.inr rfl) (Or.inr rfl) hab.2.1 hbb.2.1 p (by omega)
      apply C9NineFourKey.bool_not_true_false
      simp only [C9NineFourKey.coreFar,Bool.and_eq_true] at hfar
      tauto
  obtain ⟨e,he,hh⟩ := hex
  apply List.any_eq_true.mpr
  refine ⟨e,he,?_⟩
  apply List.contains_iff_mem.mpr
  exact List.mem_filter.mpr ⟨K.ppList_sublist.subset he,hh⟩

end NativeCoreContext
end NineSpokeFourContext
end Cycle9Frame
end Erdos934Subcubic

#print axioms C9NineFourKey.unorderedPairs_proj
#print axioms C9NineFourKey.pairs_range_small
#print axioms C9NineFourKey.pairs_range_nodup_small
#print axioms C9NineFourKey.pairs_range_mem
#print axioms C9NineFourKey.filter_sublist_of_imp
#print axioms C9NineFourKey.ppCost_sum
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.parent_count_le10
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppList_mem
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppList_nodup
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppList_bounds
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.data_q_native
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.data_ell_native
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppOrdered_props
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppCost_ordered
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppOrdered_native_subset
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppOrdered_native_inj
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.outerOrdered_cost
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppCost_le_budget
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppCost_single_le
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.row_actual_bounds
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppList_near_false
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.ppList_sublist
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.nativeBase_bounds
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.nativeBase_actual
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.row_to_parent
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.parentTouches_of_row
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.demand_walk_crosses
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.valid_demand_clause_met

#print axioms C9NineFourKey.unorderedPairs_sorted_mem
#print axioms C9NineFourKey.unorderedPairs_nodup_of_nodup
#print axioms C9NineFourKey.bool_not_true_false
#print axioms C9NineFourKey.ordered_pairs_disjoint
#print axioms C9NineFourKey.ordered_pairs_sum
