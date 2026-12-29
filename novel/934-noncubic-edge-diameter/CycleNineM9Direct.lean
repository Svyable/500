/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
General nine-spoke direct-core transport, irrespective of the direct-edge count.
Reuses coordinate lists and finite key/order lemmas from the verified t4 leaf. -/
import CycleNineM9T4Ordered
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame

structure NineSpokeDirectContext (T : Cycle9Frame G) (t : Nat) where
  cubic : CubicOnSupport G
  girth : GirthSix G
  edges : G.edgeFinset.card=48
  noFar : ¬HasFarEdges G 4
  spokes : T.X9s.card=9
  direct : (∑ x∈T.X9s,degIn G T.X9s x)=2*t

namespace NineSpokeDirectContext
open NineSpokeFourContext
variable {T : Cycle9Frame G} {t : Nat} (F : NineSpokeDirectContext T t)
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
    (univ.filter (fun p : Fin 9 × Fin 9=>G.Adj (T.X p.1) (T.X p.2))).card=2*t := by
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

theorem direct_card : T.Direct9.card=t := by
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
  have hc : P.card=2*t := F.ordered_direct_count
  rw [he,card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective] at hc
  omega

theorem directList_length : (directList (T:=T)).length=t := by
  simpa [directList] using F.direct_card

theorem directList_edge (p : Fin 9 × Fin 9) (hp : p∈directList (T:=T)) :
    p.1<p.2 ∧ G.Adj (T.X p.1) (T.X p.2) ∧ 3≤cyclicDist9 p.1 p.2 := by
  obtain ⟨hlt,hadj⟩ := F.direct_mem.mp ((directList_mem p).mp hp)
  exact ⟨hlt,hadj,T.direct_spoke_distance F.cubic F.girth hadj⟩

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

theorem directCoords_order (e : C9Loss4.Edge) (he : e∈directCoords (T:=T)) : e.1<e.2 := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  have h := (F.directList_edge p hp).1
  change p.1.val<p.2.val at h
  change 9+p.1.val<9+p.2.val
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

theorem transformContext (r : Fin 9) (b : Bool) : NineSpokeDirectContext (transform T r b) t where
  cubic := F.cubic
  girth := F.girth
  edges := F.edges
  noFar := F.noFar
  spokes := by rw [transform_X9s,F.spokes]
  direct := by rw [transform_X9s,F.direct]

theorem orient_mem_direct {a b : Fin 9} (h : G.Adj (T.X a) (T.X b)) :
    orientFin a b∈T.Direct9 := by
  have hn : a≠b := fun he=>h.ne (congrArg T.X he)
  rcases lt_or_gt_of_ne hn with hlt|hlt
  · exact F.direct_mem.mpr ⟨by simpa [orientFin,min_eq_left hlt.le,max_eq_right hlt.le] using hlt,
      by simpa [orientFin,min_eq_left hlt.le,max_eq_right hlt.le] using h⟩
  · exact F.direct_mem.mpr ⟨by simpa [orientFin,min_eq_right hlt.le,max_eq_left hlt.le] using hlt,
      by simpa [orientFin,min_eq_right hlt.le,max_eq_left hlt.le] using h.symm⟩

theorem directList_transform_perm (r : Fin 9) (b : Bool) :
    (directList (T:=transform T r b)).Perm ((directList (T:=T)).map (movePair r b)) := by
  have hn : ((directList (T:=T)).map (movePair r b)).Nodup :=
    List.Nodup.map_on (fun p hp q hq h=>movePair_inj r b
      (F.directList_edge p hp).1 (F.directList_edge q hq).1 h) directList_nodup
  apply (List.perm_ext_iff_of_nodup directList_nodup hn).mpr
  intro p
  constructor
  · intro hp
    obtain ⟨hlt,ha⟩ := (F.transformContext r b).direct_mem.mp ((directList_mem p).mp hp)
    rw [transform_X,transform_X] at ha
    let q := orientFin (prev r b p.1) (prev r b p.2)
    have hq : q∈directList (T:=T) := (directList_mem q).mpr (F.orient_mem_direct ha)
    refine List.mem_map.mpr ⟨q,hq,?_⟩
    rcases orient_cases (prev r b p.1) (prev r b p.2) with hh|hh
    · simp only [q,hh,movePair,relabel_prev]
      exact orient_sorted hlt
    · simp only [q,hh,movePair,relabel_prev]
      rw [orient_swap]
      exact orient_sorted hlt
  · intro hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have ha := (F.directList_edge q hq).2.1
    have ht : G.Adj ((transform T r b).X (relabel r b q.1))
        ((transform T r b).X (relabel r b q.2)) := by
      rw [transform_X,transform_X,prev_relabel,prev_relabel]
      exact ha
    exact (directList_mem _).mpr ((F.transformContext r b).orient_mem_direct ht)

theorem transform_key (r : Fin 9) (b : Bool) :
    C9NineFourKey.directKey (numericList (transform T r b)) =
      C9NineFourKey.directKey ((directList (T:=T)).map
        (fun p => ((relabel r b p.1).val,(relabel r b p.2).val))) := by
  calc
    _ = C9NineFourKey.directKey (((directList (T:=T)).map (movePair r b)).map pairNat) :=
      C9NineFourKey.directKey_perm ((F.directList_transform_perm r b).map pairNat)
    _ = _ := by
      apply C9NineFourKey.directKey_codes
      simp only [List.map_map]
      congr 1
      funext p
      exact orient_code _ _

theorem exists_canonical :
    ∃ (A : Cycle9Frame G), Nonempty (NineSpokeDirectContext A t) ∧
      A.X9s=T.X9s ∧ A.C9s=T.C9s ∧ C9NineFourKey.canonicalDirect (numericList A)=true := by
  classical
  let key : Fin 9 × Bool → Nat := fun p=>C9NineFourKey.directKey (numericList (transform T p.1 p.2))
  obtain ⟨p,_,hp⟩ := Finset.exists_min_image (univ : Finset (Fin 9 × Bool)) key univ_nonempty
  let A := transform T p.1 p.2
  let FA := F.transformContext p.1 p.2
  refine ⟨A,⟨FA⟩,transform_X9s T p.1 p.2,transform_C9s T p.1 p.2,?_⟩
  unfold C9NineFourKey.canonicalDirect
  apply List.all_eq_true.mpr
  intro n hn
  have hn' : n<18 := List.mem_range.mp hn
  let s : Fin 18 := ⟨n,hn'⟩
  let r : Fin 9 := ⟨n%9,Nat.mod_lt _ (by decide)⟩
  let b := decide (9≤n)
  apply decide_eq_true
  have he : C9NineFourKey.directKey (numericList (transform A r b)) =
      C9NineFourKey.directKey ((numericList A).map
        (fun e=>(C9NineFourKey.dihedral n e.1,C9NineFourKey.dihedral n e.2))) := by
    rw [FA.transform_key]
    unfold numericList
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    intro q _
    exact Prod.ext (numeric_match s q.1) (numeric_match s q.2)
  obtain ⟨t,d,ht⟩ := prev_comp_closed p.1 r p.2 b
  have hs : numericList (transform A r b)=numericList (transform T t d) := by
    apply direct_same_X
    intro i
    dsimp [A]
    rw [transform_X,transform_X,transform_X,ht]
  rw [← he,hs]
  exact hp (t,d) (mem_univ _)

theorem numericList_allowed (e : C9Loss4.Edge) (he : e∈numericList T) :
    e∈C9NineFourKey.directAllowed := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  have h := F.directList_edge p hp
  exact (pairNat_allowed p).mpr ⟨h.1,h.2.2⟩

theorem sorted_perm : (sortedNumericList T).Perm (numericList T) := by
  apply (List.perm_ext_iff_of_nodup (C9NineFourKey.directAllowed_nodup.filter _) numericList_nodup).mpr
  intro e
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h=>h.2,fun h=>⟨F.numericList_allowed e h,h⟩⟩

theorem sorted_length : (sortedNumericList T).length=t := by
  rw [F.sorted_perm.length_eq]
  simpa [numericList] using F.directList_length

theorem sorted_canonical (h : C9NineFourKey.canonicalDirect (numericList T)=true) :
    C9NineFourKey.canonicalDirect (sortedNumericList T)=true :=
  C9NineFourKey.canonical_perm F.sorted_perm.symm h

theorem sortedCoords_perm : (sortedCoords T).Perm (directCoords (T:=T)) := by
  have h := F.sorted_perm.map (fun e=>(9+e.1,9+e.2))
  rw [numericList,List.map_map] at h
  exact h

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

theorem sorted_neighbours_nodup (u : Nat) :
    (C9Loss4.neighbours (sortedNumericList T) u).Nodup := by
  apply C9NineFourKey.neighbours_nodup _ _
  · exact F.sorted_perm.nodup_iff.mpr numericList_nodup
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (F.sorted_perm.mem_iff.mp hp)
    exact (F.directList_edge q hq).1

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

theorem sorted_direct_contract (hc : C9NineFourKey.canonicalDirect (numericList T)=true) :
    (sortedNumericList T).Sublist C9NineFourKey.directAllowed ∧
    (sortedNumericList T).length=t ∧
    ((List.range 9).all fun u=>decide ((C9Loss4.neighbours (sortedNumericList T) u).length≤2))=true ∧
    C9NineFourKey.canonicalDirect (sortedNumericList T)=true ∧
    (C9Loss4.safeEdges (C9Loss4.addEdges (List.replicate 32 0) baseEdges)
      (sortedCoords T)).isSome=true := by
  refine ⟨sorted_sublist,F.sorted_length,?_,F.sorted_canonical hc,F.sorted_safe⟩
  apply List.all_eq_true.mpr
  intro u hu
  exact decide_eq_true (F.sorted_degree ⟨u,List.mem_range.mp hu⟩)

end NineSpokeDirectContext
#print axioms NineSpokeDirectContext.double_empty
#print axioms NineSpokeDirectContext.reps_all
#print axioms NineSpokeDirectContext.X_injective
#print axioms NineSpokeDirectContext.direct_mem
#print axioms NineSpokeDirectContext.directNbr_card
#print axioms NineSpokeDirectContext.direct_degree_bound
#print axioms NineSpokeDirectContext.ordered_direct_count
#print axioms NineSpokeDirectContext.direct_card
#print axioms NineSpokeDirectContext.directList_length
#print axioms NineSpokeDirectContext.directList_edge
#print axioms NineSpokeDirectContext.coreLab_injective
#print axioms NineSpokeDirectContext.directCoords_order
#print axioms NineSpokeDirectContext.coreEdges_noSwap
#print axioms NineSpokeDirectContext.coreEdges_bounds
#print axioms NineSpokeDirectContext.coreEdges_actual
#print axioms NineSpokeDirectContext.coreEdges_actual_nodup
#print axioms NineSpokeDirectContext.coreEdges_safe
#print axioms NineSpokeDirectContext.transformContext
#print axioms NineSpokeDirectContext.orient_mem_direct
#print axioms NineSpokeDirectContext.directList_transform_perm
#print axioms NineSpokeDirectContext.transform_key
#print axioms NineSpokeDirectContext.exists_canonical
#print axioms NineSpokeDirectContext.numericList_allowed
#print axioms NineSpokeDirectContext.sorted_perm
#print axioms NineSpokeDirectContext.sorted_length
#print axioms NineSpokeDirectContext.sorted_canonical
#print axioms NineSpokeDirectContext.sortedCoords_perm
#print axioms NineSpokeDirectContext.sorted_safe
#print axioms NineSpokeDirectContext.sorted_neighbours_mem
#print axioms NineSpokeDirectContext.sorted_neighbours_nodup
#print axioms NineSpokeDirectContext.sorted_degree
#print axioms NineSpokeDirectContext.sorted_direct_contract
end Cycle9Frame
end Erdos934Subcubic
