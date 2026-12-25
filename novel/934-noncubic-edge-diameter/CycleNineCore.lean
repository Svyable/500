/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleNineFrame
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Cycle9Frame
variable (T : Cycle9Frame G)

abbrev CoreCoord9 := Fin 9 ⊕ ↥(spokeReps9 T.DoubleSet)
abbrev AllCoord9 := T.CoreCoord9 ⊕ Fin (14+T.DoubleSet.card)

noncomputable def coreEmbed9 (hc : CubicOnSupport G) (hg : GirthSix G) :
    T.CoreCoord9 ↪ V where
  toFun
    | .inl i=>T.C i
    | .inr j=>T.X j.val
  inj' := by
    intro u v h
    rcases u with i|i <;> rcases v with j|j
    · exact congrArg Sum.inl (T.C.injective h)
    · exact (T.spoke9_off_cycle hc hg j.val i h.symm).elim
    · exact (T.spoke9_off_cycle hc hg i.val j h).elim
    · exact congrArg Sum.inr (Subtype.ext (T.actual_spoke_reps_inj hc hg i.property j.property h))

noncomputable def coreSet9 (hc : CubicOnSupport G) (hg : GirthSix G) : Finset V :=
  univ.image (T.coreEmbed9 hc hg)
noncomputable def outerSet9 (hc : CubicOnSupport G) (hg : GirthSix G) : Finset V :=
  active G \ T.coreSet9 hc hg

theorem core9_active (hc : CubicOnSupport G) (hg : GirthSix G) :
    T.coreSet9 hc hg⊆active G := by
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  rcases a with i|j
  · exact adj_active G (T.CX i).symm
  · exact adj_active G (T.CX j.val)

theorem card_core9 (hc : CubicOnSupport G) (hg : GirthSix G) :
    (T.coreSet9 hc hg).card=9+(spokeReps9 T.DoubleSet).card := by
  change (univ.image (T.coreEmbed9 hc hg)).card = _
  rw [card_image_of_injective _ (T.coreEmbed9 hc hg).injective,card_univ,
    Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]

theorem card_outer9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) : (T.outerSet9 hc hg).card=14+T.DoubleSet.card := by
  have hcount := active_degree_sum G hc
  have hrep := spokeReps9_card T.DoubleSet (T.doubleSet_sparse hc hg)
  change (active G \ T.coreSet9 hc hg).card = _
  rw [card_sdiff_of_subset (T.core9_active hc hg),T.card_core9 hc hg]
  omega

noncomputable def outerEquiv9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) : ↥(T.outerSet9 hc hg) ≃ Fin (14+T.DoubleSet.card) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,T.card_outer9 hc hg hm])

/-- Generic disjoint-image partition. Opaque proof only sees
the two injection functions, not the large graph-dependent embeddings. -/
private noncomputable def partitionEquiv9 {A B W : Type*} (f : A→W) (g : B→W)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hdis : ∀ a b, f a≠g b)
    (hcover : ∀ w, (∃ a,f a=w) ∨ (∃ b,g b=w)) : A⊕B ≃ W :=
  Equiv.ofBijective (Sum.elim f g) ⟨by
    intro u v h
    rcases u with a|b <;> rcases v with c|d
    · exact congrArg Sum.inl (hf h)
    · exact (hdis a d h).elim
    · exact (hdis c b h.symm).elim
    · exact congrArg Sum.inr (hg h),by
    intro w
    rcases hcover w with ⟨a,ha⟩|⟨b,hb⟩
    · exact ⟨.inl a,ha⟩
    · exact ⟨.inr b,hb⟩⟩

private noncomputable def coreInActive9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (c : T.CoreCoord9) : ↥(active G) :=
  ⟨T.coreEmbed9 hc hg c,T.core9_active hc hg (mem_image.mpr ⟨c,mem_univ _,rfl⟩)⟩

private noncomputable def outerInActive9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (j : Fin (14+T.DoubleSet.card)) : ↥(active G) :=
  ⟨(T.outerEquiv9 hc hg hm).symm j,
    (mem_sdiff.mp ((T.outerEquiv9 hc hg hm).symm j).property).1⟩

/-- Coordinate renaming of every active vertex, with the actual
C9 and spoke representatives first and arbitrary outer labels last. -/
noncomputable def allCoords9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) : T.AllCoord9 ≃ ↥(active G) := by
  classical
  refine partitionEquiv9 (T.coreInActive9 hc hg) (T.outerInActive9 hc hg hm)
    ?_ ?_ ?_ ?_
  · intro a b h
    apply (T.coreEmbed9 hc hg).injective
    exact congrArg (fun z : ↥(active G)=>z.val) h
  · intro a b h
    apply (T.outerEquiv9 hc hg hm).symm.injective
    apply Subtype.ext
    exact congrArg (fun z : ↥(active G)=>z.val) h
  · intro a b h
    have hEq : T.coreEmbed9 hc hg a=((T.outerEquiv9 hc hg hm).symm b).val :=
      congrArg (fun z : ↥(active G)=>z.val) h
    exact ((mem_sdiff.mp ((T.outerEquiv9 hc hg hm).symm b).property).2
      (hEq ▸ mem_image.mpr ⟨a,mem_univ _,rfl⟩))
  · rintro ⟨v,hv⟩
    by_cases h : v∈T.coreSet9 hc hg
    · obtain ⟨c,_,rfl⟩ := mem_image.mp h
      exact Or.inl ⟨c,Subtype.ext rfl⟩
    · let z : ↥(T.outerSet9 hc hg) := ⟨v,mem_sdiff.mpr ⟨hv,h⟩⟩
      refine Or.inr ⟨T.outerEquiv9 hc hg hm z,Subtype.ext ?_⟩
      change ((T.outerEquiv9 hc hg hm).symm (T.outerEquiv9 hc hg hm z)).val=v
      rw [Equiv.symm_apply_apply]
      rfl

theorem allCoords9_core (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (c : T.CoreCoord9) :
    (T.allCoords9 hc hg hm (Sum.inl c)).val=T.coreEmbed9 hc hg c := rfl
theorem allCoords9_outer (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (j : Fin (14+T.DoubleSet.card)) :
    (T.allCoords9 hc hg hm (Sum.inr j)).val∈T.outerSet9 hc hg :=
  ((T.outerEquiv9 hc hg hm).symm j).property

/-- The actual graph in the finite search coordinates. -/
noncomputable def coordGraph9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) : SimpleGraph T.AllCoord9 :=
  G.comap (fun a=>(T.allCoords9 hc hg hm a).val)

theorem coordAdj9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (u v : T.AllCoord9) :
    (T.coordGraph9 hc hg hm).Adj u v ↔
      G.Adj (T.allCoords9 hc hg hm u).val (T.allCoords9 hc hg hm v).val := Iff.rfl

theorem coordCard9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (_hm : G.edgeFinset.card=48) : Fintype.card T.AllCoord9=32 := by
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe]
  have h := spokeReps9_card T.DoubleSet (T.doubleSet_sparse hc hg)
  omega

noncomputable def coordIso9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) :
    T.coordGraph9 hc hg hm ≃g G.induce (active G : Set V) :=
  ⟨T.allCoords9 hc hg hm,by intro u v; rfl⟩

theorem support_active9 {u v : V} (w : G.Walk u v) (hu : u∈active G) :
    ∀ z∈w.support,z∈active G := by
  induction w with
  | nil =>
    intro z hz
    simp at hz
    subst z
    exact hu
  | cons h p ih =>
    intro z hz
    simp only [Walk.support_cons,List.mem_cons] at hz
    rcases hz with rfl|hz
    · exact adj_active G h.symm
    · exact ih (adj_active G h) z hz

/-- Exact length-preserving graph-coordinate lift, using Mathlib's
induced-support walk transport rather than a dependent recursion. -/
noncomputable def liftWalk9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) {u v : V} (w : G.Walk u v)
    (hu : u∈active G) (hv : v∈active G) :
    (T.coordGraph9 hc hg hm).Walk ((T.allCoords9 hc hg hm).symm ⟨u,hu⟩)
      ((T.allCoords9 hc hg hm).symm ⟨v,hv⟩) :=
  (w.induce (active G : Set V) (support_active9 w hu)).map (T.coordIso9 hc hg hm).symm.toHom

theorem liftWalk9_length (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) {u v : V} (w : G.Walk u v)
    (hu : u∈active G) (hv : v∈active G) :
    (T.liftWalk9 hc hg hm w hu hv).length=w.length := by
  simp [liftWalk9,Walk.length_induce]

theorem coord_noFar9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) :
    ¬HasFarEdges (T.coordGraph9 hc hg hm) 4 := by
  intro h
  obtain ⟨u,v,x,y,huv,hxy,hf'⟩ := h
  have huv' := (T.coordAdj9 hc hg hm u v).mp huv
  have hxy' := (T.coordAdj9 hc hg hm x y).mp hxy
  obtain ⟨a,ha,b,hb,w,hw⟩ := near_edges G hf huv' hxy'
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with ha|ha <;> subst a <;> rcases hb with hb|hb <;> subst b
  · let p := T.liftWalk9 hc hg hm w (T.allCoords9 hc hg hm u).property (T.allCoords9 hc hg hm x).property
    have hp := p.edist_le
    have hlen := T.liftWalk9_length hc hg hm w (T.allCoords9 hc hg hm u).property (T.allCoords9 hc hg hm x).property
    have hlen' : p.length<4 := by change (T.liftWalk9 hc hg hm w _ _).length<4; omega
    have hh : (4:ℕ∞)≤(T.coordGraph9 hc hg hm).edist u x := hf' u (by simp) x (by simp)
    have he : (T.coordGraph9 hc hg hm).edist u x≤(p.length : ℕ∞) := by
      simpa [p] using hp
    exact (not_lt_of_ge (hh.trans he)) (by exact_mod_cast hlen')
  · let p := T.liftWalk9 hc hg hm w (T.allCoords9 hc hg hm u).property (T.allCoords9 hc hg hm y).property
    have hp := p.edist_le
    have hlen := T.liftWalk9_length hc hg hm w (T.allCoords9 hc hg hm u).property (T.allCoords9 hc hg hm y).property
    have hlen' : p.length<4 := by change (T.liftWalk9 hc hg hm w _ _).length<4; omega
    have hh : (4:ℕ∞)≤(T.coordGraph9 hc hg hm).edist u y := hf' u (by simp) y (by simp)
    have he : (T.coordGraph9 hc hg hm).edist u y≤(p.length : ℕ∞) := by simpa [p] using hp
    exact (not_lt_of_ge (hh.trans he)) (by exact_mod_cast hlen')
  · let p := T.liftWalk9 hc hg hm w (T.allCoords9 hc hg hm v).property (T.allCoords9 hc hg hm x).property
    have hp := p.edist_le
    have hlen := T.liftWalk9_length hc hg hm w (T.allCoords9 hc hg hm v).property (T.allCoords9 hc hg hm x).property
    have hlen' : p.length<4 := by change (T.liftWalk9 hc hg hm w _ _).length<4; omega
    have hh : (4:ℕ∞)≤(T.coordGraph9 hc hg hm).edist v x := hf' v (by simp) x (by simp)
    have he : (T.coordGraph9 hc hg hm).edist v x≤(p.length : ℕ∞) := by simpa [p] using hp
    exact (not_lt_of_ge (hh.trans he)) (by exact_mod_cast hlen')
  · let p := T.liftWalk9 hc hg hm w (T.allCoords9 hc hg hm v).property (T.allCoords9 hc hg hm y).property
    have hp := p.edist_le
    have hlen := T.liftWalk9_length hc hg hm w (T.allCoords9 hc hg hm v).property (T.allCoords9 hc hg hm y).property
    have hlen' : p.length<4 := by change (T.liftWalk9 hc hg hm w _ _).length<4; omega
    have hh : (4:ℕ∞)≤(T.coordGraph9 hc hg hm).edist v y := hf' v (by simp) y (by simp)
    have he : (T.coordGraph9 hc hg hm).edist v y≤(p.length : ℕ∞) := by simpa [p] using hp
    exact (not_lt_of_ge (hh.trans he)) (by exact_mod_cast hlen')

/-- Every cycle vertex has exactly the fixed two cycle edges and
its actual representative spoke; no extra core adjacency is hidden. -/
theorem cycle9_adj_iff (hc : CubicOnSupport G) (hg : GirthSix G) {i j : Fin 9} :
    G.Adj (T.C i) (T.C j) ↔ j=i-1 ∨ j=i+1 := by
  constructor
  · intro h
    have he := (G.mem_neighborFinset _ _).mpr h
    rw [T.nbr,mem_insert,mem_insert,mem_singleton] at he
    rcases he with h|h|h
    · exact Or.inl (T.C.injective h)
    · exact Or.inr (T.C.injective h)
    · exact (T.spoke9_off_cycle hc hg i j h.symm).elim
  · rintro (rfl|rfl)
    · exact T.cyc_prev i
    · exact T.cyc_next i

theorem cycle_spoke9_adj_iff (hc : CubicOnSupport G) (hg : GirthSix G) {i j : Fin 9} :
    G.Adj (T.C i) (T.X j) ↔ spokeRep9 T.DoubleSet i=spokeRep9 T.DoubleSet j := by
  constructor
  · intro h
    have he := (G.mem_neighborFinset _ _).mpr h
    rw [T.nbr,mem_insert,mem_insert,mem_singleton] at he
    rcases he with h|h|h
    · exact (T.spoke9_off_cycle hc hg j _ h).elim
    · exact (T.spoke9_off_cycle hc hg j _ h).elim
    · exact (spokeRep9_fiber _ (T.doubleSet_sparse hc hg) i j).mpr
        ((T.shared_spoke_iff hc hg).mp h.symm)
  · intro he
    have h := (T.shared_spoke_iff hc hg).mpr ((spokeRep9_fiber _ (T.doubleSet_sparse hc hg) i j).mp he)
    rw [←h]
    exact T.CX i

noncomputable instance coordDecidable9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) : DecidableRel (T.coordGraph9 hc hg hm).Adj :=
  fun u v=>inferInstanceAs (Decidable (G.Adj (T.allCoords9 hc hg hm u).val
    (T.allCoords9 hc hg hm v).val))

theorem coord_degree9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (u : T.AllCoord9) :
    ((T.coordGraph9 hc hg hm).neighborFinset u).card=3 := by
  classical
  let f := fun a : T.AllCoord9=>(T.allCoords9 hc hg hm a).val
  have hf : Function.Injective f := fun _ _ h=>(T.allCoords9 hc hg hm).injective (Subtype.ext h)
  have him : ((T.coordGraph9 hc hg hm).neighborFinset u).image f=G.neighborFinset (f u) := by
    ext y
    constructor
    · intro hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      exact (G.mem_neighborFinset _ _).mpr
        ((T.coordAdj9 hc hg hm u a).mp (((T.coordGraph9 hc hg hm).mem_neighborFinset _ _).mp ha))
    · intro hy
      have hadj := (G.mem_neighborFinset _ _).mp hy
      let a := (T.allCoords9 hc hg hm).symm ⟨y,adj_active G hadj⟩
      have he : f a=y := by simp [f,a]
      have hA : (T.coordGraph9 hc hg hm).Adj u a := by
        apply (T.coordAdj9 hc hg hm u a).mpr
        change G.Adj (f u) (f a)
        rwa [he]
      exact mem_image.mpr ⟨a,((T.coordGraph9 hc hg hm).mem_neighborFinset _ _).mpr hA,he⟩
  have hd := active_degree G hc (T.allCoords9 hc hg hm u).property
  change (G.neighborFinset (f u)).card=3 at hd
  rwa [←him,card_image_of_injective _ hf] at hd

noncomputable def coordHom9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) : T.coordGraph9 hc hg hm →g G :=
  ⟨fun a=>(T.allCoords9 hc hg hm a).val,fun h=>h⟩

theorem coord_girth9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) : GirthSix (T.coordGraph9 hc hg hm) := by
  intro u p hp
  have hi : Function.Injective (T.coordHom9 hc hg hm) :=
    fun _ _ h=>(T.allCoords9 hc hg hm).injective (Subtype.ext h)
  have hcycle : (p.map (T.coordHom9 hc hg hm)).IsCycle := hp.map hi
  have hh := hg _ hcycle
  simpa using hh

/-- A fully faithful finite graph object with exact order 32,
all degrees three, girth at least six, and the original no-far
predicate. No extra isolated vertex or path premise is smuggled in. -/
theorem finite_coord9_contract (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) :
    Fintype.card T.AllCoord9=32 ∧
    (∀ u : T.AllCoord9,((T.coordGraph9 hc hg hm).neighborFinset u).card=3) ∧
    GirthSix (T.coordGraph9 hc hg hm) ∧ ¬HasFarEdges (T.coordGraph9 hc hg hm) 4 :=
  ⟨T.coordCard9 hc hg hm,T.coord_degree9 hc hg hm,T.coord_girth9 hc hg hm,T.coord_noFar9 hc hg hm hf⟩

/-- Exact direct-spoke edges, with each actual spoke named by its
canonical representative. -/
def Direct9 : Finset (Fin 9×Fin 9) :=
  univ.filter fun p=>p.1<p.2 ∧ p.1∈spokeReps9 T.DoubleSet ∧
    p.2∈spokeReps9 T.DoubleSet ∧ G.Adj (T.X p.1) (T.X p.2)

theorem direct9_allowed (hc : CubicOnSupport G) (hg : GirthSix G) {p : Fin 9×Fin 9}
    (hp : p∈T.Direct9) {i j : Fin 9}
    (hi : spokeRep9 T.DoubleSet i=p.1) (hj : spokeRep9 T.DoubleSet j=p.2) :
    3≤cyclicDist9 i j := by
  have he := (mem_filter.mp hp).2.2.2.2
  have hi' := T.actual_spoke_rep hc hg i
  have hj' := T.actual_spoke_rep hc hg j
  rw [hi] at hi'
  rw [hj] at hj'
  exact T.direct_spoke_distance hc hg (hi' ▸ hj' ▸ he)

def spokeFiber9 (r : Fin 9) : Finset (Fin 9) :=
  univ.filter fun i=>spokeRep9 T.DoubleSet i=r
def directNbr9 (r : Fin 9) : Finset (Fin 9) :=
  (spokeReps9 T.DoubleSet).filter fun j=>G.Adj (T.X r) (T.X j)

/-- The exact residual-degree capacity used in the direct-frame
enumeration: cycle attachments plus direct spoke neighbors cost
at most three slots of the actual cubic spoke. -/
theorem direct9_capacity (hc : CubicOnSupport G) (hg : GirthSix G)
    {r : Fin 9} (hr : r∈spokeReps9 T.DoubleSet) :
    (T.spokeFiber9 r).card+(T.directNbr9 r).card≤3 := by
  classical
  let A := (T.spokeFiber9 r).image T.C
  let B := (T.directNbr9 r).image T.X
  have hA : A.card=(T.spokeFiber9 r).card := card_image_of_injective _ T.C.injective
  have hB : B.card=(T.directNbr9 r).card := by
    apply card_image_iff.mpr
    intro i hi j hj he
    exact T.actual_spoke_reps_inj hc hg (mem_filter.mp hi).1 (mem_filter.mp hj).1 he
  have hdis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,he⟩ := mem_image.mp hy
    exact T.spoke9_off_cycle hc hg j i he
  have hsub : A∪B⊆G.neighborFinset (T.X r) := by
    intro z hz
    rcases mem_union.mp hz with ha|hb
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      have hrep : spokeRep9 T.DoubleSet i=r := (mem_filter.mp hi).2
      have hr' : spokeRep9 T.DoubleSet r=r := (mem_filter.mp hr).2
      exact (G.mem_neighborFinset _ _).mpr
        ((T.cycle_spoke9_adj_iff hc hg).mpr (hrep.trans hr'.symm)).symm
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hj).2
  have hh := card_le_card hsub
  rw [card_union_of_disjoint hdis,hA,hB,hc _ _ (T.CX r)] at hh
  exact hh

end Cycle9Frame

#print axioms Cycle9Frame.card_outer9
#print axioms Cycle9Frame.allCoords9
#print axioms Cycle9Frame.coordCard9
#print axioms Cycle9Frame.liftWalk9_length
#print axioms Cycle9Frame.coord_noFar9
#print axioms Cycle9Frame.cycle_spoke9_adj_iff
#print axioms Cycle9Frame.coord_degree9
#print axioms Cycle9Frame.coord_girth9
#print axioms Cycle9Frame.finite_coord9_contract
#print axioms Cycle9Frame.direct9_allowed
#print axioms Cycle9Frame.direct9_capacity
end Erdos934Subcubic
