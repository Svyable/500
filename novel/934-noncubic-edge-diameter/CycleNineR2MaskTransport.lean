/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleNineR2MaskTable
import CycleNineR2LossFive

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
variable (T : Cycle9Frame G)

theorem maskRaw_mem9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (y : V) (i : Fin 9) :
    i ∈ T.directLabels9 y ↔ spokeRep9 T.DoubleSet i ∈ T.childLabels9 y := by
  have hr : spokeRep9 T.DoubleSet i ∈ spokeReps9 T.DoubleSet :=
    mem_filter.mpr ⟨mem_univ _,spokeRep9_idem T.DoubleSet (T.doubleSet_sparse hc hg) i⟩
  simp only [T.mem_directLabels9,childLabels9,mem_filter,hr,true_and]
  rw [T.actual_spoke_rep hc hg i]

theorem maskRaw_single9 (hc : CubicOnSupport G) (hg : GirthSix G)
    {y : V} {r : Fin 9} (h : T.childLabels9 y={r}) :
    T.directLabels9 y=maskFiber9 T.DoubleSet r := by
  ext i
  rw [T.maskRaw_mem9 hc hg y i,h]
  simp [maskFiber9]

theorem maskRaw_pair9 (hc : CubicOnSupport G) (hg : GirthSix G)
    {y : V} {a b : Fin 9} (h : T.childLabels9 y={a,b}) :
    T.directLabels9 y=rawPair9 T.DoubleSet a b := by
  ext i
  rw [T.maskRaw_mem9 hc hg y i,h]
  simp [rawPair9]

theorem maskFiber_actual9 (hc : CubicOnSupport G) (hg : GirthSix G)
    {r : Fin 9} (hr : r∈spokeReps9 T.DoubleSet) :
    T.rawFiber9 (T.X r)=maskFiber9 T.DoubleSet r := by
  have hrr : spokeRep9 T.DoubleSet r=r := (mem_filter.mp hr).2
  ext i
  simp only [rawFiber9,maskFiber9,mem_filter,mem_univ,true_and]
  constructor
  · intro he
    exact (T.localRepEq9 hc hg he).trans hrr
  · intro he
    exact (T.actual_spoke_rep hc hg i).symm.trans (congrArg T.X he)

theorem mask_shared_parent9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) (hs : T.X9s.card=7)
    {z : V} (hz : z∈T.O9s) (hq : T.qR1 z=2)
    {r : Fin 9} (hr : r∈T.childLabels9 z) :
    r ∈ SingletonAlphabet9 T.DoubleSet := by
  have hrep := T.child_label_subset9 z hr
  have h := T.seven_spoke_r2_shared_parent_singleton hc hg hm hf hs hz hq hr
  rw [←T.rawFiber9_card hc hg (T.X9s_mem r),T.maskFiber_actual9 hc hg hrep] at h
  exact mem_filter.mpr ⟨mem_univ _,by
    rw [(mem_filter.mp hrep).2]
    exact h⟩

theorem mask_no_adjacent9 (hc : CubicOnSupport G) (hg : GirthSix G)
    {z : V} (_hz : z∈T.O9s)
    {a b : Fin 9} (ha : a∈T.childLabels9 z) (hb : b∈T.childLabels9 z) :
    a+1≠b := by
  intro hab
  have hne : a≠b := by
    intro he
    exact (by decide : ∀ i : Fin 9,i+1≠i) a (hab.trans he.symm)
  have hX : T.X a≠T.X b :=
    fun he=>hne (T.actual_spoke_reps_inj hc hg (mem_filter.mp ha).1 (mem_filter.mp hb).1 he)
  have haz := (mem_filter.mp ha).2
  have hbz := (mem_filter.mp hb).2
  have hC : T.C a≠T.C b := fun he=>hne (T.C.injective he)
  have hAB : G.Adj (T.C a) (T.C b) := hab ▸ T.adj a
  let p : G.Walk (T.X a) (T.X b) := .cons haz (.cons hbz.symm .nil)
  let q : G.Walk (T.X a) (T.X b) := .cons (T.CX a).symm (.cons hAB (.cons (T.CX b) .nil))
  have hp : p.IsPath := by simp [p,Walk.isPath_def,haz.ne,hbz.ne.symm,hX]
  have hq : q.IsPath := by
    simp [q,Walk.isPath_def,T.spoke9_off_cycle hc hg a a,
      T.spoke9_off_cycle hc hg a b,T.spoke9_off_cycle hc hg b a,
      T.spoke9_off_cycle hc hg b b,(T.spoke9_off_cycle hc hg b a).symm,
      (T.spoke9_off_cycle hc hg b b).symm,hC,hC.symm,hX,hX.symm]
  have he := short_paths_unique_g6 G hg hp hq (by change 2+3≤5; decide)
  have hlen := congrArg Walk.length he
  simp [p,q] at hlen

theorem mask_paircode_injective9 :
    ∀ a b c d : Fin 9, ({a,b}:Finset (Fin 9))≠{c,d} →
      maskPairCode9 a b≠maskPairCode9 c d := by decide +kernel

theorem mask_pairpays_congr9 :
    ∀ (D : Finset (Fin 9)) (r s a b i j : Fin 9), ({r,s}:Finset (Fin 9))={a,b} →
      PairPays9 D r s i j → PairPays9 D a b i j := by
  intro D r s a b i j h hp
  have h1 : r=a ∨ r=b := by
    have h0 : r∈({a,b}:Finset (Fin 9)) := by rw [←h]; simp
    simpa using h0
  have h2 : s=a ∨ s=b := by
    have h0 : s∈({a,b}:Finset (Fin 9)) := by rw [←h]; simp
    simpa using h0
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · subst r
    subst s
    have hb : b=a := by
      have h0 : b∈({a,a}:Finset (Fin 9)) := by rw [h]; simp
      simpa using h0
    simpa [hb] using hp
  · subst r
    subst s
    exact hp
  · subst r
    subst s
    obtain ⟨k,hk,hp⟩ := hp
    exact ⟨k,hk,Or.symm hp⟩
  · subst r
    subst s
    have ha : a=b := by
      have h0 : a∈({b,b}:Finset (Fin 9)) := by rw [h]; simp
      simpa using h0
    simpa [ha] using hp

theorem mask_tariff_flags9 (ht : (∑ x∈T.X9s,degIn G T.X9s x)=0)
    (z : V) (i : Fin 9) :
    maskLabelPrice9 i (T.directLabels9 z)=
      (T.directCover9 i z).toNat+2*(T.thirdCover9 i z).toNat := by
  have hzero : T.spokePathLabels9 z=∅ :=
    card_eq_zero.mp (T.no_direct_path_zero9 ht z)
  have hd : T.directCover9 i z=true ↔
      (T.directLabels9 z∩{i-1,i,i+1,i+2}).Nonempty := by
    rw [T.directCover9_spec,hzero]
    simp [Finset.Nonempty]
  have hg : T.thirdCover9 i z=true ↔
      (T.directLabels9 z∩{i,i+1}).Nonempty := by
    rw [T.thirdCover9_spec]
    simp [Finset.Nonempty]
  unfold maskLabelPrice9
  cases h1 : T.directCover9 i z <;> cases h2 : T.thirdCover9 i z <;>
    simp_all

/-- Weighted version of the native outer histogram; the price of a
child depends only on its raw cycle labels and actual remaining degree. -/
theorem mask_tariff_histogram9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (i : Fin 9) (a b c d : Fin 9)
    (hmask : T.multiMasks9 = {{a,b},{c,d}})
    (hne : ({a,b}:Finset (Fin 9)) ≠ {c,d})
    (hab : a≠b) (hcd : c≠d)
    (ht : (∑ x∈T.X9s,degIn G T.X9s x)=0) :
    (∑ z∈T.O9s, T.dR1 z * maskLabelPrice9 i (T.directLabels9 z)) =
      maskFrameTariff9 T.DoubleSet a b c d i := by
  classical
  let A := T.emptyChildren9
  let B := (spokeReps9 T.DoubleSet).biUnion T.singletonChildren9
  let C := T.multiChildren9
  let f := fun z : V => T.dR1 z * maskLabelPrice9 i (T.directLabels9 z)
  have hB : ((spokeReps9 T.DoubleSet : Finset (Fin 9)):Set (Fin 9)).PairwiseDisjoint T.singletonChildren9 := by
    intro r hr s hs hne
    change Disjoint (T.singletonChildren9 r) (T.singletonChildren9 s)
    rw [Finset.disjoint_left]
    intro y hy hz
    have he := (mem_filter.mp hy).2.symm.trans (mem_filter.mp hz).2
    exact hne (singleton_inj.mp he)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro y hy hz
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp hz
    have he := (mem_filter.mp hy).2.symm.trans (mem_filter.mp hr).2
    have hh := congrArg Finset.card he
    simp at hh
  have hABC : Disjoint (A∪B) C := by
    rw [Finset.disjoint_left]
    intro y hy hz
    have hC := (mem_filter.mp hz).2
    rcases mem_union.mp hy with h|h
    · rw [(mem_filter.mp h).2,card_empty] at hC
      omega
    · obtain ⟨r,_,hr⟩ := mem_biUnion.mp h
      rw [(mem_filter.mp hr).2,card_singleton] at hC
      omega
  have hu : A∪B∪C=T.Outside9 := by
    ext y
    constructor
    · intro hy
      rcases mem_union.mp hy with h|h
      · rcases mem_union.mp h with ha|hb
        · exact (mem_filter.mp ha).1
        · obtain ⟨r,_,hr⟩ := mem_biUnion.mp hb
          exact (mem_filter.mp hr).1
      · exact (mem_filter.mp h).1
    · intro hy
      by_cases h0 : T.childLabels9 y=∅
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hy,h0⟩))))
      · by_cases h2 : 2≤(T.childLabels9 y).card
        · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hy,h2⟩))
        · obtain ⟨r,hr⟩ := nonempty_iff_ne_empty.mpr h0
          have hsub : ({r}:Finset (Fin 9))⊆T.childLabels9 y := singleton_subset_iff.mpr hr
          have he : T.childLabels9 y={r} := (eq_of_subset_of_card_le hsub (by simp; omega)).symm
          exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_biUnion.mpr
            ⟨r,T.child_label_subset9 y hr,mem_filter.mpr ⟨hy,he⟩⟩))))
  have hA : (∑ z∈A,f z)=0 := by
    apply sum_eq_zero
    intro z hz
    have hr : T.directLabels9 z=∅ := by
      ext j
      rw [T.maskRaw_mem9 hc hg z j,(mem_filter.mp hz).2]
      simp
    simp [f,hr,maskLabelPrice9]
  have hBsum : (∑ z∈B,f z)=
      ∑ r∈spokeReps9 T.DoubleSet,
        2*(3-(maskFiber9 T.DoubleSet r).card-maskUse9 r a b-maskUse9 r c d)*
          maskLabelPrice9 i (maskFiber9 T.DoubleSet r) := by
    rw [sum_biUnion hB]
    apply sum_congr rfl
    intro r hr
    have hslot := T.singleton_label_slot9 hc hg hr
    rw [hmask] at hslot
    have hcnt : (({{a,b},{c,d}} : Finset (Finset (Fin 9))).filter (fun L=>r∈L)).card =
        maskUse9 r a b+maskUse9 r c d := by
      by_cases h1 : r=a ∨ r=b <;> by_cases h2 : r=c ∨ r=d <;>
        simp [maskUse9,filter_insert,filter_singleton,h1,h2,hne]
    rw [hcnt] at hslot
    have hp := T.spoke_degree_partition9 hc hg (T.X9s_mem r)
    have hd0 : degIn G T.X9s (T.X r)=0 := by
      have h := single_le_sum (f:=degIn G T.X9s) (fun _ _=>Nat.zero_le _) (T.X9s_mem r)
      omega
    rw [hd0,add_zero] at hp
    have hfiber := T.rawFiber9_card hc hg (T.X9s_mem r)
    rw [T.maskFiber_actual9 hc hg hr] at hfiber
    change (T.singletonChildren9 r).card+_ = degIn G T.O9s (T.X r) at hslot
    have hnumber : (T.singletonChildren9 r).card =
        3-(maskFiber9 T.DoubleSet r).card-maskUse9 r a b-maskUse9 r c d := by omega
    have hpoint : ∀ z∈T.singletonChildren9 r,
        f z=2*maskLabelPrice9 i (maskFiber9 T.DoubleSet r) := by
      intro z hz
      have ho : z∈T.O9s := (mem_filter.mp hz).1
      have hl := (mem_filter.mp hz).2
      have hq := T.childLabels9_card_eq_q9 hc hg z
      rw [hl,card_singleton] at hq
      have hd := T.active_degree_partition9 hc hg (mem_sdiff.mp ho).1
      rw [T.outside_no_cycle9 ho,zero_add,←hq] at hd
      change 1+T.dR1 z=3 at hd
      have hd2 : T.dR1 z=2 := by omega
      simp [f,hd2,T.maskRaw_single9 hc hg hl]
    rw [sum_congr rfl hpoint,sum_const,nsmul_eq_mul,hnumber]
    let N := 3-(maskFiber9 T.DoubleSet r).card-maskUse9 r a b-maskUse9 r c d
    let P := maskLabelPrice9 i (maskFiber9 T.DoubleSet r)
    change N*(2*P)=2*N*P
    rw [←Nat.mul_assoc,Nat.mul_comm N 2]
  have hCsum : (∑ z∈C,f z)=
      maskLabelPrice9 i (rawPair9 T.DoubleSet a b)+
        maskLabelPrice9 i (rawPair9 T.DoubleSet c d) := by
    let F := fun L : Finset (Fin 9) =>
      maskLabelPrice9 i (univ.filter fun j=>spokeRep9 T.DoubleSet j∈L)
    have hpoint : ∀ z∈C,f z=F (T.childLabels9 z) := by
      intro z hz
      have ho : z∈T.O9s := (mem_filter.mp hz).1
      have hmem : T.childLabels9 z∈T.multiMasks9 := mem_image.mpr ⟨z,hz,rfl⟩
      rw [hmask,mem_insert,mem_singleton] at hmem
      have hcard : (T.childLabels9 z).card=2 := by
        rcases hmem with h|h
        · rw [h,card_pair hab]
        · rw [h,card_pair hcd]
      have hq := T.childLabels9_card_eq_q9 hc hg z
      rw [hcard] at hq
      have hd := T.active_degree_partition9 hc hg (mem_sdiff.mp ho).1
      rw [T.outside_no_cycle9 ho,zero_add,←hq] at hd
      change 2+T.dR1 z=3 at hd
      have hd1 : T.dR1 z=1 := by omega
      have hraw : T.directLabels9 z=univ.filter (fun j=>spokeRep9 T.DoubleSet j∈T.childLabels9 z) := by
        ext j
        rw [T.maskRaw_mem9 hc hg z j]
        simp
      simp [f,F,hd1,hraw]
    have hImage : (∑ L∈T.multiMasks9,F L)=∑ z∈C,F (T.childLabels9 z) := by
      unfold multiMasks9
      rw [sum_image]
      intro z hz w hw he
      exact T.multi_label_injective9 hc hg hz hw he
    rw [sum_congr rfl hpoint,←hImage]
    rw [hmask,sum_insert (by simpa using hne),sum_singleton]
    simp [F,rawPair9]
  change (∑ z∈T.Outside9,f z)=_
  rw [←hu,sum_union hABC,sum_union hAB,hA,hBsum,hCsum,zero_add]
  unfold maskFrameTariff9
  omega

/-- The actual residual mask hypotheses, including all nine tariffs,
are inherited from the graph; the enumeration is no longer optional. -/
theorem actual_mask_frame9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) (hs : T.X9s.card=7)
    (a b c d : Fin 9) (hab : a≠b) (hcd : c≠d)
    (hne : ({a,b}:Finset (Fin 9)) ≠ {c,d})
    (hmask : T.multiMasks9={{a,b},{c,d}}) :
    maskFrameOK9 T.DoubleSet a b c d := by
  classical
  have hm1 : ({a,b}:Finset (Fin 9))∈T.multiMasks9 := by rw [hmask]; simp
  have hm2 : ({c,d}:Finset (Fin 9))∈T.multiMasks9 := by rw [hmask]; simp
  obtain ⟨z,hz,hza⟩ := mem_image.mp hm1
  obtain ⟨w,hw,hwc⟩ := mem_image.mp hm2
  have hzO : z∈T.O9s := (mem_filter.mp hz).1
  have hwO : w∈T.O9s := (mem_filter.mp hw).1
  have hzq := T.childLabels9_card_eq_q9 hc hg z
  have hwq := T.childLabels9_card_eq_q9 hc hg w
  rw [hza,card_pair hab] at hzq
  rw [hwc,card_pair hcd] at hwq
  have ha : a∈T.childLabels9 z := by rw [hza]; simp
  have hb : b∈T.childLabels9 z := by rw [hza]; simp
  have hcc : c∈T.childLabels9 w := by rw [hwc]; simp
  have hd : d∈T.childLabels9 w := by rw [hwc]; simp
  obtain ⟨ht,_⟩ := T.seven_spoke_only_r2_48 hc hg hm hf hs
  have hcap := (T.seven_spoke_multiplicity9 hc hg hm hf hs).2.1
  have hpays : ∀ i j : Fin 9,FarDemand9 T.DoubleSet i j→maskPays9 T.DoubleSet a b c d i j := by
    intro i j h
    obtain ⟨r,s,_,hr,hp⟩ := T.actual_mask_pays9 hc hg hf (T.zero_direct_no_adj9 ht) hcap h
    rw [hmask,mem_insert,mem_singleton] at hr
    rcases hr with hr|hr
    · exact Or.inl (mask_pairpays_congr9 _ _ _ _ _ _ _ hr hp)
    · exact Or.inr (mask_pairpays_congr9 _ _ _ _ _ _ _ hr hp)
  refine ⟨T.mask_shared_parent9 hc hg hm hf hs hzO hzq.symm ha,
    T.mask_shared_parent9 hc hg hm hf hs hzO hzq.symm hb,
    T.mask_shared_parent9 hc hg hm hf hs hwO hwq.symm hcc,
    T.mask_shared_parent9 hc hg hm hf hs hwO hwq.symm hd,
    hab,hcd,T.mask_no_adjacent9 hc hg hzO ha hb,T.mask_no_adjacent9 hc hg hzO hb ha,
    T.mask_no_adjacent9 hc hg hwO hcc hd,T.mask_no_adjacent9 hc hg hwO hd hcc,
    mask_paircode_injective9 a b c d hne,?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · intro h
      exact ⟨hpays 6 2 (h.symm ▸ farD01_6_2),hpays 7 3 (h.symm ▸ farD01_7_3),
        hpays 2 7 (h.symm ▸ farD01_2_7)⟩
    · intro h
      exact hpays 7 3 (h.symm ▸ farD02_7_3)
    · intro h
      exact ⟨hpays 5 1 (h.symm ▸ farD03_5_1),hpays 1 6 (h.symm ▸ farD03_1_6)⟩
  · intro i
    have hglob := T.outer9_boolean_global_charge hc hf i
    have hdeg := T.outer9_degree_total hc hg hm
    rw [hs,ht] at hdeg
    have hsum := T.mask_tariff_histogram9 hc hg i a b c d hmask hne hab hcd ht
    have hrel : ∀ z : V, T.dR1 z * maskLabelPrice9 i (T.directLabels9 z) =
        T.dR1 z * (T.directCover9 i z).toNat +
        2 * (T.dR1 z * (T.thirdCover9 i z).toNat) := by
      intro z
      rw [T.mask_tariff_flags9 ht, mul_add, Nat.mul_left_comm (T.dR1 z) 2]
    have htotal :
        (∑ z∈T.O9s, T.dR1 z * maskLabelPrice9 i (T.directLabels9 z)) =
        (∑ z∈T.O9s, (T.dR1 z * (T.directCover9 i z).toNat +
          2 * (T.dR1 z * (T.thirdCover9 i z).toNat))) :=
      sum_congr rfl (fun z _=>hrel z)
    rw [sum_add_distrib,←mul_sum] at htotal
    change (∑ z∈T.O9s,T.dR1 z)≤2*(∑ z∈T.O9s,T.dR1 z*(T.directCover9 i z).toNat)+
      4*(∑ z∈T.O9s,T.dR1 z*(T.thirdCover9 i z).toNat) at hglob
    change (∑ z∈T.O9s,T.dR1 z)+6*7=78+0 at hdeg
    omega

/-- Every actual seven-spoke obstruction admits a canonical mask
in the finite table. It remains to exclude its actual outer graph. -/
theorem actual_m7_mask_table9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) (hs : T.X9s.card=7) :
    ∃ (T' : Cycle9Frame G) (a b c d : Fin 9),
      T'.C9s=T.C9s ∧ T'.X9s=T.X9s ∧
      (T'.DoubleSet={0,1} ∨ T'.DoubleSet={0,2} ∨ T'.DoubleSet={0,3}) ∧
      T'.multiMasks9={{a,b},{c,d}} ∧ maskFrameOK9 T'.DoubleSet a b c d ∧
      maskFrameCode9 a b c d ∈ maskTable9 T'.DoubleSet := by
  obtain ⟨T',hC,hX,hD,hcard,hshape,_⟩ := T.canonical_m7_r2_contract hc hg hm hf hs
  obtain ⟨A,B,hne,hAB⟩ := card_eq_two.mp hcard
  have hA : A∈T'.multiMasks9 := by rw [hAB]; simp
  have hB : B∈T'.multiMasks9 := by rw [hAB]; simp
  obtain ⟨a,b,hab,ha⟩ := card_eq_two.mp (hshape A hA)
  obtain ⟨c,d,hcd,hb⟩ := card_eq_two.mp (hshape B hB)
  rw [ha,hb] at hAB hne
  have hs' : T'.X9s.card=7 := by rw [hX,hs]
  have hok := T'.actual_mask_frame9 hc hg hm hf hs' a b c d hab hcd hne hAB
  exact ⟨T',a,b,c,d,hC,hX,hD,hAB,hok,mask_table_cover9 _ hD _ _ _ _ hok⟩

#print axioms maskRaw_mem9
#print axioms maskRaw_single9
#print axioms maskRaw_pair9
#print axioms maskFiber_actual9
#print axioms mask_shared_parent9
#print axioms mask_no_adjacent9
#print axioms mask_paircode_injective9
#print axioms mask_pairpays_congr9
#print axioms mask_tariff_flags9
#print axioms mask_tariff_histogram9
#print axioms actual_mask_frame9
#print axioms actual_m7_mask_table9
end Cycle9Frame
end Erdos934Subcubic
