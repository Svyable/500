/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Actual graph-to-arc adapters. All arc covers are inherited from
the noFar short-walk theorem, not postulated from local incidence.
-/
import CycleNineR1Profiles

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
variable (T : Cycle9Frame G)

/-- Representative labels count distinct actual spoke neighbors,
not raw cycle-label occurrences. -/
theorem childLabels9_card_eq_q9 (hc : CubicOnSupport G) (hg : GirthSix G) (y : V) :
    (T.childLabels9 y).card=degIn G T.X9s y := by
  have he : (T.childLabels9 y).image T.X=G.neighborFinset y∩T.X9s := by
    ext x
    constructor
    · intro hx
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp hr).2.symm,T.X9s_mem r⟩
    · intro hx
      obtain ⟨ha,hx⟩ := mem_inter.mp hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      let r := spokeRep9 T.DoubleSet i
      have hrX : T.X r=T.X i := T.actual_spoke_rep hc hg i
      have hr : r∈T.childLabels9 y := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,spokeRep9_idem T.DoubleSet (T.doubleSet_sparse hc hg) i⟩,
          hrX.symm ▸ ((G.mem_neighborFinset _ _).mp ha).symm⟩
      exact mem_image.mpr ⟨r,hr,hrX⟩
  have hcard : ((T.childLabels9 y).image T.X).card=(T.childLabels9 y).card := by
    apply card_image_iff.mpr
    intro i hi j hj hij
    exact T.actual_spoke_reps_inj hc hg (mem_filter.mp hi).1 (mem_filter.mp hj).1 hij
  unfold degIn
  rw [←he,hcard]

/-- Exactly one actual q=2 child and no q>2 child gives the
single-pair contract, with its genuine distinct representative
labels. Every outside child with two labels must be that child. -/
theorem unique_q2_onlyPair9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hcap : ∀ y∈T.O9s,degIn G T.X9s y≤2)
    (hcard : (T.O9s.filter fun y=>degIn G T.X9s y=2).card=1) :
    ∃ y∈T.O9s,∃ r s : Fin 9,r≠s ∧ T.childLabels9 y={r,s} ∧ T.OnlyPair9 r s := by
  obtain ⟨y,hy⟩ := card_eq_one.mp hcard
  have hym : y∈T.O9s.filter fun y=>degIn G T.X9s y=2 := by rw [hy]; simp
  obtain ⟨hyO,hy2⟩ := mem_filter.mp hym
  have hyCard : (T.childLabels9 y).card=2 := (T.childLabels9_card_eq_q9 hc hg y).trans hy2
  obtain ⟨r,s,hrs,hpair⟩ := card_eq_two.mp hyCard
  refine ⟨y,hyO,r,s,hrs,hpair,?_⟩
  intro z a b hz hab ha hb
  have hzO : z∈T.O9s := mem_sdiff.mpr ⟨adj_active G (mem_filter.mp ha).2,hz⟩
  have hsub : ({a,b}:Finset (Fin 9))⊆T.childLabels9 z := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> assumption
  have hle := card_le_card hsub
  have htwo : ({a,b}:Finset (Fin 9)).card=2 := by simp [hab]
  rw [htwo,T.childLabels9_card_eq_q9 hc hg z] at hle
  have hz2 : degIn G T.X9s z=2 := by have h := hcap z hzO; omega
  have hzm : z∈T.O9s.filter fun w=>degIn G T.X9s w=2 := mem_filter.mpr ⟨hzO,hz2⟩
  rw [hy,mem_singleton] at hzm
  rw [hzm,hpair,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (hab rfl).elim
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact (hab rfl).elim

/-- An actual singleton raw label belongs to the singleton
spoke alphabet. All labels of the same representative would
otherwise be present at this child. -/
theorem raw_singleton_alphabet9 (hc : CubicOnSupport G) (hg : GirthSix G)
    {y : V} {a : Fin 9} (hraw : T.directLabels9 y={a}) :
    a∈SingletonAlphabet9 T.DoubleSet := by
  have ha : a∈T.directLabels9 y := by rw [hraw]; simp
  have he := T.mem_directLabels9.mp ha
  have hgroup : ((univ : Finset (Fin 9)).filter fun j=>spokeRep9 T.DoubleSet j=spokeRep9 T.DoubleSet a)={a} := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro h
      have hX : T.X j=T.X a := (T.actual_spoke_rep hc hg j).symm.trans
        ((congrArg T.X h).trans (T.actual_spoke_rep hc hg a))
      have hj := T.mem_directLabels9.mpr (hX.symm ▸ he)
      rwa [hraw,mem_singleton] at hj
    · intro h
      rw [h]
  exact mem_filter.mpr ⟨mem_univ _,by rw [hgroup]; simp⟩

/-- A two-label child with just one distinct spoke neighbor
is a double-spoke fiber, so its raw pair has cyclic separation four. -/
theorem raw_double_single_parent_four9 (hc : CubicOnSupport G) (hg : GirthSix G)
    {y : V} {a b : Fin 9} (hne : a≠b) (hq : degIn G T.X9s y=1)
    (hraw : T.directLabels9 y={a,b}) : min (a-b).val (b-a).val=4 := by
  have ha : a∈T.directLabels9 y := by rw [hraw]; simp
  have hb : b∈T.directLabels9 y := by rw [hraw]; simp
  have hma : T.X a∈G.neighborFinset y∩T.X9s :=
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (T.mem_directLabels9.mp ha).symm,T.X9s_mem a⟩
  have hmb : T.X b∈G.neighborFinset y∩T.X9s :=
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (T.mem_directLabels9.mp hb).symm,T.X9s_mem b⟩
  change (G.neighborFinset y∩T.X9s).card=1 at hq
  obtain ⟨x,hx⟩ := card_eq_one.mp hq
  rw [hx,mem_singleton] at hma hmb
  have hr := T.shared_spoke_distance_four hc hg hne (hma.trans hmb.symm)
  simpa [cyclicDist9,min_comm] using hr

/-- The shared child realizes exactly the union of its two
representative fibers under the single-pair contract. -/
theorem raw_onlyPair9 (hc : CubicOnSupport G) (hg : GirthSix G)
    {r s : Fin 9} (hone : T.OnlyPair9 r s) {y : V} (hy : y∉T.CX9)
    (hr : r∈T.childLabels9 y) (hs : s∈T.childLabels9 y) :
    T.directLabels9 y=rawPair9 T.DoubleSet r s := by
  ext i
  simp only [T.mem_directLabels9,rawPair9,mem_filter,mem_univ,true_and]
  constructor
  · intro he
    let t := spokeRep9 T.DoubleSet i
    have ht : t∈T.childLabels9 y := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,spokeRep9_idem T.DoubleSet (T.doubleSet_sparse hc hg) i⟩,
      (T.actual_spoke_rep hc hg i).symm ▸ he⟩
    by_cases htr : t=r
    · exact Or.inl htr
    · rcases hone y t r hy htr ht hr with h|h
      · exact (htr h.1).elim
      · exact Or.inr h.1
  · intro h
    rcases h with h|h
    · have he := (mem_filter.mp hr).2
      exact (T.actual_spoke_rep hc hg i) ▸ (h.symm ▸ he)
    · have he := (mem_filter.mp hs).2
      exact (T.actual_spoke_rep hc hg i) ▸ (h.symm ▸ he)

theorem tightArc9_of_outer_edge (hf : ¬HasFarEdges G 4)
    (hn : ∀ i j : Fin 9,¬G.Adj (T.X i) (T.X j))
    {u v : V} (hu : u∈T.O9s) (hv : v∈T.O9s) (he : G.Adj u v)
    {a b c d : Fin 9} (hrawu : T.directLabels9 u={a}) (hrawv : T.directLabels9 v=∅)
    (hU : ∀ y∈T.thirdNeighbors9 u v,T.directLabels9 y⊆{b,c,d})
    (hV : ∀ y∈T.thirdNeighbors9 v u,T.directLabels9 y⊆{b,c,d}) :
    TightArc9 a b c d := by
  unfold TightArc9
  ext i
  simp only [mem_univ,iff_true,mem_union]
  have hthird : ∀ y : V,T.directLabels9 y⊆{b,c,d}→T.thirdCover9 i y=true→
      (i∈slots2_9 b ∨ i∈slots2_9 c) ∨ i∈slots2_9 d := by
    intro y hsub hh
    obtain ⟨k,hk,hslot⟩ := (T.thirdCover9_spec i y).mp hh
    have hk' := hsub hk
    simp only [mem_insert,mem_singleton] at hk'
    have hs : i∈slots2_9 k := mem_filter.mpr ⟨mem_univ _,hslot⟩
    rcases hk' with rfl|rfl|rfl
    · exact Or.inl (Or.inl hs)
    · exact Or.inl (Or.inr hs)
    · exact Or.inr hs
  rcases T.outer9_edge_flags hf hu hv he i with hu'|hv'|⟨y,hy,hy'⟩|⟨y,hy,hy'⟩
  · rcases (T.directCover9_spec i u).mp hu' with ⟨k,hk,hslot⟩|⟨k,hk,_⟩
    · rw [hrawu,mem_singleton] at hk
      subst k
      exact Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨mem_univ _,hslot⟩)))
    · obtain ⟨r,he',_⟩ := T.mem_spokePathLabels9.mp hk
      exact (hn k r he').elim
  · rcases (T.directCover9_spec i v).mp hv' with ⟨k,hk,_⟩|⟨k,hk,_⟩
    · rw [hrawv] at hk
      exact (not_mem_empty k hk).elim
    · obtain ⟨r,he',_⟩ := T.mem_spokePathLabels9.mp hk
      exact (hn k r he').elim
  · rcases hthird y (hU y hy) hy' with (h|h)|h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rcases hthird y (hV y hy) hy' with (h|h)|h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- One marked single endpoint and a blank with two other
single children yield exactly one four-arc/two/two/two cover. -/
theorem tightArc9_marked_single (hf : ¬HasFarEdges G 4)
    (hn : ∀ i j : Fin 9,¬G.Adj (T.X i) (T.X j))
    {u v x y z : V} (hu : u∈T.O9s) (hv : v∈T.O9s) (he : G.Adj u v)
    {a b c d : Fin 9}
    (hu' : T.directLabels9 u={a}) (hv' : T.directLabels9 v=∅)
    (hx : T.directLabels9 x={d}) (hy : T.directLabels9 y={b}) (hz : T.directLabels9 z={c})
    (hU : T.thirdNeighbors9 u v={x}) (hV : T.thirdNeighbors9 v u={y,z}) :
    TightArc9 a b c d := by
  apply T.tightArc9_of_outer_edge hf hn hu hv he hu' hv'
  · intro w hw
    rw [hU,mem_singleton] at hw
    subst w
    rw [hx]
    intro k hk
    simp only [mem_singleton] at hk
    simp [hk]
  · intro w hw
    rw [hV,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · rw [hy]
      intro k hk
      simp only [mem_singleton] at hk
      simp [hk]
    · rw [hz]
      intro k hk
      simp only [mem_singleton] at hk
      simp [hk]

/-- An unmarked single endpoint and a blank with one other
single child and one double-label child yield the paired arc
cover used in the cyclic-separation cut. -/
theorem tightArc9_unmarked_single (hf : ¬HasFarEdges G 4)
    (hn : ∀ i j : Fin 9,¬G.Adj (T.X i) (T.X j))
    {u v x y z : V} (hu : u∈T.O9s) (hv : v∈T.O9s) (he : G.Adj u v)
    {a b c d : Fin 9}
    (hu' : T.directLabels9 u={a}) (hv' : T.directLabels9 v=∅)
    (hx : T.directLabels9 x=∅) (hy : T.directLabels9 y={b}) (hz : T.directLabels9 z={c,d})
    (hU : T.thirdNeighbors9 u v={x}) (hV : T.thirdNeighbors9 v u={y,z}) :
    TightArc9 a b c d := by
  apply T.tightArc9_of_outer_edge hf hn hu hv he hu' hv'
  · intro w hw
    rw [hU,mem_singleton] at hw
    subst w
    rw [hx]
    exact empty_subset _
  · intro w hw
    rw [hV,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · rw [hy]
      intro k hk
      simp only [mem_singleton] at hk
      simp [hk]
    · rw [hz]
      intro k hk
      exact mem_insert.mpr (Or.inr hk)

/-- An actual low blank with three single neighbors cannot
have all three LL partners single in any of the canonical
single-shared-child profiles. The literal alphabet hypothesis
is the exact partner exclusion, not absence of spacing alone. -/
theorem no_three_single_partners9 (hf : ¬HasFarEdges G 4)
    (hn : ∀ i j : Fin 9,¬G.Adj (T.X i) (T.X j))
    (hD : T.DoubleSet={0,2} ∨ T.DoubleSet={0,3})
    {u v w z x y t : V}
    (hu : u∈T.O9s) (hv : v∈T.O9s) (hw : w∈T.O9s) (hz : z∈T.O9s)
    (heu : G.Adj u z) (hev : G.Adj v z) (hew : G.Adj w z)
    {a b c α β γ : Fin 9}
    (ha : T.directLabels9 u={a}) (hb : T.directLabels9 v={b}) (hc : T.directLabels9 w={c})
    (hz' : T.directLabels9 z=∅)
    (hα : T.directLabels9 x={α}) (hβ : T.directLabels9 y={β}) (hγ : T.directLabels9 t={γ})
    (huN : T.thirdNeighbors9 u z={x}) (hvN : T.thirdNeighbors9 v z={y})
    (hwN : T.thirdNeighbors9 w z={t})
    (hzu : T.thirdNeighbors9 z u={v,w}) (hzv : T.thirdNeighbors9 z v={u,w})
    (hzw : T.thirdNeighbors9 z w={u,v})
    (haS : a∈SingletonAlphabet9 T.DoubleSet) (hbS : b∈SingletonAlphabet9 T.DoubleSet)
    (hcS : c∈SingletonAlphabet9 T.DoubleSet)
    (hαS : α∈SingletonAlphabet9 T.DoubleSet) (hβS : β∈SingletonAlphabet9 T.DoubleSet)
    (hγS : γ∈SingletonAlphabet9 T.DoubleSet) : False := by
  exact r1_canonical_alphabet_cut9 T.DoubleSet hD a b c haS hbS hcS
    ⟨⟨α,hαS,T.tightArc9_marked_single hf hn hu hz heu ha hz' hα hb hc huN hzu⟩,
     ⟨β,hβS,T.tightArc9_marked_single hf hn hv hz hev hb hz' hβ ha hc hvN hzv⟩,
     ⟨γ,hγS,T.tightArc9_marked_single hf hn hw hz hew hc hz' hγ ha hb hwN hzw⟩⟩

/-- An actual baseline M=4 blank with a high child of cyclic
separation four must have at least one marked single neighbor:
if both single endpoints' remaining neighbors were blank, the
two paired tight arcs would force separation two. -/
theorem no_two_unmarked_four9 (hf : ¬HasFarEdges G 4)
    (hn : ∀ i j : Fin 9,¬G.Adj (T.X i) (T.X j))
    {u v z w x y : V} (hu : u∈T.O9s) (hv : v∈T.O9s) (hz : z∈T.O9s)
    (heu : G.Adj u z) (hev : G.Adj v z)
    {a b c d : Fin 9}
    (ha : T.directLabels9 u={a}) (hb : T.directLabels9 v={b})
    (hz' : T.directLabels9 z=∅) (hw : T.directLabels9 w={c,d})
    (hx : T.directLabels9 x=∅) (hy : T.directLabels9 y=∅)
    (huN : T.thirdNeighbors9 u z={x}) (hvN : T.thirdNeighbors9 v z={y})
    (hzu : T.thirdNeighbors9 z u={v,w}) (hzv : T.thirdNeighbors9 z v={u,w})
    (hsep : min (c-d).val (d-c).val=4) : False := by
  have h1 := T.tightArc9_unmarked_single hf hn hu hz heu ha hz' hx hb hw huN hzu
  have h2 := T.tightArc9_unmarked_single hf hn hv hz hev hb hz' hy ha hw hvN hzv
  have h := paired_tight9 h1 h2
  rw [hsep] at h
  omega

#print axioms childLabels9_card_eq_q9
#print axioms unique_q2_onlyPair9
#print axioms raw_singleton_alphabet9
#print axioms raw_double_single_parent_four9
#print axioms raw_onlyPair9
#print axioms no_three_single_partners9
#print axioms no_two_unmarked_four9
#print axioms tightArc9_of_outer_edge
#print axioms tightArc9_marked_single
#print axioms tightArc9_unmarked_single
end Cycle9Frame
end Erdos934Subcubic
