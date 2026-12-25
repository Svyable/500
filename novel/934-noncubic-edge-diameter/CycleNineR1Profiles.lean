/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The no-direct-spoke, single shared-child C9 case uses only
three canonical two-double-spoke masks and six far core
demands. No enumeration of complete child frames is needed.
-/
import CycleNineArcTight

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame

abbrev LocalCoord9 := Fin 9 ⊕ Fin 9

def LocalValid9 (D : Finset (Fin 9)) : LocalCoord9→Prop
  | .inl _ => True
  | .inr r => spokeRep9 D r=r

def LocalAdj9 (D : Finset (Fin 9)) : LocalCoord9→LocalCoord9→Prop
  | .inl i,.inl j => j=i-1 ∨ j=i+1
  | .inl i,.inr r => spokeRep9 D i=r
  | .inr r,.inl i => spokeRep9 D i=r
  | .inr _,.inr _ => False

instance (D : Finset (Fin 9)) (a b : LocalCoord9) : Decidable (LocalAdj9 D a b) := by
  cases a <;> cases b <;> unfold LocalAdj9 <;> infer_instance

def localNbrs9 (D : Finset (Fin 9)) (a : LocalCoord9) : Finset LocalCoord9 :=
  univ.filter (LocalAdj9 D a)

def localBall9 (D : Finset (Fin 9)) : LocalCoord9→ℕ→Finset LocalCoord9
  | a,0 => {a}
  | a,n+1 => insert a ((localNbrs9 D a).biUnion fun b=>localBall9 D b n)

theorem localBall9_self (D : Finset (Fin 9)) (a : LocalCoord9) (n : ℕ) :
    a∈localBall9 D a n := by cases n <;> simp [localBall9]

def FarDemand9 (D : Finset (Fin 9)) (i j : Fin 9) : Prop :=
    ∀ k : Fin 9,k=i ∨ k=i+1→
      (Sum.inl j : LocalCoord9)∉localBall9 D (.inl k) 3 ∧
      (Sum.inr (spokeRep9 D j) : LocalCoord9)∉localBall9 D (.inl k) 3

instance (D : Finset (Fin 9)) (i j : Fin 9) : Decidable (FarDemand9 D i j) := by
  unfold FarDemand9
  infer_instance

theorem farD01_6_2 : FarDemand9 ({0,1}:Finset (Fin 9)) 6 2 := by decide +kernel
theorem farD01_7_3 : FarDemand9 ({0,1}:Finset (Fin 9)) 7 3 := by decide +kernel
theorem farD01_2_7 : FarDemand9 ({0,1}:Finset (Fin 9)) 2 7 := by decide +kernel
theorem farD02_7_3 : FarDemand9 ({0,2}:Finset (Fin 9)) 7 3 := by decide +kernel
theorem farD03_5_1 : FarDemand9 ({0,3}:Finset (Fin 9)) 5 1 := by decide +kernel
theorem farD03_1_6 : FarDemand9 ({0,3}:Finset (Fin 9)) 1 6 := by decide +kernel

def PairPays9 (D : Finset (Fin 9)) (r s i j : Fin 9) : Prop :=
  ∃ k : Fin 9,(k=i ∨ k=i+1) ∧
    ((spokeRep9 D k=r ∧ spokeRep9 D j=s) ∨
     (spokeRep9 D k=s ∧ spokeRep9 D j=r))
instance (D : Finset (Fin 9)) (r s i j : Fin 9) : Decidable (PairPays9 D r s i j) := by
  unfold PairPays9
  infer_instance

theorem two_double_canonical9 :
    ∀ D : Finset (Fin 9),D.card=2→mask9 D∈reps9→
      D={0,1} ∨ D={0,2} ∨ D={0,3} := by decide +kernel

theorem pairD01_no9 : ∀ r s : Fin 9,
    PairPays9 {0,1} r s 6 2→PairPays9 {0,1} r s 7 3→PairPays9 {0,1} r s 2 7→False := by
  decide +kernel

theorem pairD02_9 : ∀ r s : Fin 9,PairPays9 {0,2} r s 7 3→
    ({r,s}:Finset (Fin 9))={3,7} ∨ ({r,s}:Finset (Fin 9))={3,8} := by
  decide +kernel

theorem pairD03_9 : ∀ r s : Fin 9,PairPays9 {0,3} r s 5 1→PairPays9 {0,3} r s 1 6→
    ({r,s}:Finset (Fin 9))={1,6} := by decide +kernel

def rawPair9 (D : Finset (Fin 9)) (r s : Fin 9) : Finset (Fin 9) :=
  univ.filter fun i=>spokeRep9 D i=r ∨ spokeRep9 D i=s

def SingletonAlphabet9 (D : Finset (Fin 9)) : Finset (Fin 9) :=
  univ.filter fun i=>((univ : Finset (Fin 9)).filter fun j=>spokeRep9 D j=spokeRep9 D i).card=1

def ThreeR1Profiles9 (D : Finset (Fin 9)) (r s : Fin 9) : Prop :=
  (D={0,2} ∧ (({r,s}:Finset (Fin 9))={3,7} ∨ ({r,s}:Finset (Fin 9))={3,8})) ∨
  (D={0,3} ∧ ({r,s}:Finset (Fin 9))={1,6})

theorem r1_raw_pair_four9 (D : Finset (Fin 9)) (r s : Fin 9) (h : ThreeR1Profiles9 D r s) :
    ∃ a b : Fin 9,rawPair9 D r s={a,b} ∧ min (a-b).val (b-a).val=4 := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact (by decide : ∀ r s : Fin 9,(({r,s}:Finset (Fin 9))={3,7} ∨
      ({r,s}:Finset (Fin 9))={3,8})→∃ a b : Fin 9,rawPair9 {0,2} r s={a,b} ∧
      min (a-b).val (b-a).val=4) r s h
  · exact (by decide : ∀ r s : Fin 9,({r,s}:Finset (Fin 9))={1,6}→
      ∃ a b : Fin 9,rawPair9 {0,3} r s={a,b} ∧ min (a-b).val (b-a).val=4) r s h

theorem r1_canonical_alphabet_cut9 (D : Finset (Fin 9)) (h : D={0,2} ∨ D={0,3}) :
    ∀ a b c : Fin 9,a∈SingletonAlphabet9 D→b∈SingletonAlphabet9 D→c∈SingletonAlphabet9 D→
      ¬((∃ x∈SingletonAlphabet9 D,TightArc9 a b c x) ∧
        (∃ y∈SingletonAlphabet9 D,TightArc9 b a c y) ∧
        (∃ z∈SingletonAlphabet9 D,TightArc9 c a b z)) := by
  rcases h with rfl|rfl
  · have he : SingletonAlphabet9 ({0,2}:Finset (Fin 9))={1,3,5,7,8} := by decide +kernel
    rw [he]
    decide +kernel
  · have he : SingletonAlphabet9 ({0,3}:Finset (Fin 9))={1,2,5,6,8} := by decide +kernel
    rw [he]
    decide +kernel

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

def localPoint9 : LocalCoord9→V
  | .inl i=>T.C i
  | .inr r=>T.X r

theorem localRepValid9 (hc : CubicOnSupport G) (hg : GirthSix G) (i : Fin 9) :
    LocalValid9 T.DoubleSet (.inr (spokeRep9 T.DoubleSet i)) :=
  spokeRep9_idem T.DoubleSet (T.doubleSet_sparse hc hg) i

theorem localRepEq9 (hc : CubicOnSupport G) (hg : GirthSix G) {i j : Fin 9}
    (h : T.X i=T.X j) : spokeRep9 T.DoubleSet i=spokeRep9 T.DoubleSet j := by
  apply T.actual_spoke_reps_inj hc hg
  · exact mem_filter.mpr ⟨mem_univ _,spokeRep9_idem T.DoubleSet (T.doubleSet_sparse hc hg) i⟩
  · exact mem_filter.mpr ⟨mem_univ _,spokeRep9_idem T.DoubleSet (T.doubleSet_sparse hc hg) j⟩
  · exact (T.actual_spoke_rep hc hg i).trans (h.trans (T.actual_spoke_rep hc hg j).symm)

theorem localCoreStep9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hn : ∀ i j : Fin 9,¬G.Adj (T.X i) (T.X j)) {a : LocalCoord9}
    (ha : LocalValid9 T.DoubleSet a) {y : V} (hy : y∈T.CX9)
    (he : G.Adj (T.localPoint9 a) y) :
    ∃ b : LocalCoord9,LocalValid9 T.DoubleSet b ∧ T.localPoint9 b=y ∧ LocalAdj9 T.DoubleSet a b := by
  rcases a with i|r
  · change G.Adj (T.C i) y at he
    rcases T.C9_next he with rfl|rfl|rfl
    · exact ⟨.inl (i-1),True.intro,rfl,Or.inl rfl⟩
    · exact ⟨.inl (i+1),True.intro,rfl,Or.inr rfl⟩
    · exact ⟨.inr (spokeRep9 T.DoubleSet i),T.localRepValid9 hc hg i,
        T.actual_spoke_rep hc hg i,rfl⟩
  · change G.Adj (T.X r) y at he
    change spokeRep9 T.DoubleSet r=r at ha
    rcases mem_union.mp hy with hy|hy
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      rcases T.C9_next he.symm with h|h|h
      · exact (T.spoke9_off_cycle hc hg r (j-1) h).elim
      · exact (T.spoke9_off_cycle hc hg r (j+1) h).elim
      · exact ⟨.inl j,True.intro,rfl,(T.localRepEq9 hc hg h).symm.trans ha⟩
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact (hn r j he).elim

theorem localCoreWalk9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hn : ∀ i j : Fin 9,¬G.Adj (T.X i) (T.X j)) (n : ℕ)
    {a : LocalCoord9} (ha : LocalValid9 T.DoubleSet a) {z : V}
    (p : G.Walk (T.localPoint9 a) z) (hp : p.length≤n)
    (hcore : ∀ y∈p.support,y∈T.CX9) :
    ∃ b : LocalCoord9,LocalValid9 T.DoubleSet b ∧ T.localPoint9 b=z ∧ b∈localBall9 T.DoubleSet a n := by
  induction n generalizing a z with
  | zero =>
    cases p with
    | nil => exact ⟨a,ha,rfl,localBall9_self _ _ 0⟩
    | cons e p => simp only [Walk.length_cons] at hp; omega
  | succ n ih =>
    cases p with
    | nil => exact ⟨a,ha,rfl,localBall9_self _ _ (n+1)⟩
    | @cons _ y _ e p =>
      have hy := hcore y (by simp [Walk.support_cons])
      obtain ⟨b,hb,hby,hAdj⟩ := T.localCoreStep9 hc hg hn ha hy e
      have htail : ∀ w∈p.support,w∈T.CX9 := by
        intro w hw
        apply hcore w
        simp only [Walk.support_cons,List.mem_cons]
        exact Or.inr hw
      have hp' : p.length≤n := by simp only [Walk.length_cons] at hp; omega
      subst y
      obtain ⟨c,hc',hcz,hball⟩ := ih hb p hp' htail
      exact ⟨c,hc',hcz,mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨b,
        mem_filter.mpr ⟨mem_univ _,hAdj⟩,hball⟩))⟩

theorem localPoint_cycle9 (hc : CubicOnSupport G) (hg : GirthSix G)
    {b : LocalCoord9} {j : Fin 9} (he : T.localPoint9 b=T.C j) : b=.inl j := by
  rcases b with i|r
  · exact congrArg Sum.inl (T.C.injective he)
  · exact (T.spoke9_off_cycle hc hg r j he).elim

theorem localPoint_spoke9 (hc : CubicOnSupport G) (hg : GirthSix G)
    {b : LocalCoord9} (hb : LocalValid9 T.DoubleSet b) {j : Fin 9}
    (he : T.localPoint9 b=T.X j) : b=.inr (spokeRep9 T.DoubleSet j) := by
  rcases b with i|r
  · exact (T.spoke9_off_cycle hc hg j i he.symm).elim
  · change spokeRep9 T.DoubleSet r=r at hb
    exact congrArg Sum.inr (hb.symm.trans (T.localRepEq9 hc hg he))

theorem actual_farDemand9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hn : ∀ i j : Fin 9,¬G.Adj (T.X i) (T.X j)) {i j : Fin 9}
    (h : FarDemand9 T.DoubleSet i j) :
    ∀ a∈({T.C j,T.X j}:Set V),∀ k∈({i,i+1}:Set (Fin 9)),¬T.CoreNear9 (T.C k) a := by
  intro a ha k hk hnear
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hk
  obtain ⟨p,hp,hcore⟩ := hnear
  have hp' : p.length≤3 := by omega
  obtain ⟨b,hb,hba,hball⟩ := T.localCoreWalk9 hc hg hn 3
    (a:=.inl k) True.intro p hp' hcore
  rcases ha with rfl|rfl
  · have he := T.localPoint_cycle9 hc hg hba
    rw [he] at hball
    exact (h k hk).1 hball
  · have he := T.localPoint_spoke9 hc hg hb hba
    rw [he] at hball
    exact (h k hk).2 hball

/-- Single shared-child contract. The actual graph bookkeeping
has only to show that every two distinct representative labels
at any outside child are this same pair. -/
def OnlyPair9 (r s : Fin 9) : Prop :=
  ∀ (y : V) (a b : Fin 9),y∉T.CX9→a≠b→
    a∈T.childLabels9 y→b∈T.childLabels9 y→
      (a=r ∧ b=s) ∨ (a=s ∧ b=r)

theorem actual_pair_pays9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hf : ¬HasFarEdges G 4) (hn : ∀ i j : Fin 9,¬G.Adj (T.X i) (T.X j))
    {r s i j : Fin 9} (hone : T.OnlyPair9 r s) (hd : FarDemand9 T.DoubleSet i j) :
    PairPays9 T.DoubleSet r s i j := by
  have hfar := T.actual_farDemand9 hc hg hn hd
  obtain ⟨a,ha,k,hk,y,l,hy,hax,h1,h2⟩ := T.core_edge_demand9 hf
    (T.C_mem_CX9 j) (T.X_mem_CX9 j) (T.CX j) i hfar
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with ha|ha
  · exact (T.spoke9_off_cycle hc hg l j (hax.symm.trans ha)).elim
  · have hX : T.X l=T.X j := hax.symm.trans ha
    have hne : spokeRep9 T.DoubleSet k≠spokeRep9 T.DoubleSet j := by
      intro he
      have hK : T.X k=T.X j := (T.actual_spoke_rep hc hg k).symm.trans
        ((congrArg T.X he).trans (T.actual_spoke_rep hc hg j))
      have hn' : G.Adj (T.C k) (T.X j) := hK ▸ T.CX k
      apply hfar (T.X j) (by simp) k hk
      refine ⟨Walk.cons hn' Walk.nil,by simp,?_⟩
      intro w hw
      simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl
      · exact T.C_mem_CX9 k
      · exact T.X_mem_CX9 j
    have hka : spokeRep9 T.DoubleSet k∈T.childLabels9 y :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,spokeRep9_idem T.DoubleSet
        (T.doubleSet_sparse hc hg) k⟩,(T.actual_spoke_rep hc hg k).symm ▸ h1⟩
    have hjb : spokeRep9 T.DoubleSet j∈T.childLabels9 y :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,spokeRep9_idem T.DoubleSet
        (T.doubleSet_sparse hc hg) j⟩,(T.actual_spoke_rep hc hg j).symm ▸ (hX ▸ h2.symm)⟩
    have hk' : k=i ∨ k=i+1 := by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hk
    exact ⟨k,hk',hone y _ _ hy hne hka hjb⟩

theorem actual_three_r1_profiles9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hf : ¬HasFarEdges G 4) (hn : ∀ i j : Fin 9,¬G.Adj (T.X i) (T.X j))
    {r s : Fin 9} (hone : T.OnlyPair9 r s) (hcard : T.DoubleSet.card=2)
    (hcanon : mask9 T.DoubleSet∈reps9) : ThreeR1Profiles9 T.DoubleSet r s := by
  rcases two_double_canonical9 _ hcard hcanon with h|h|h
  · have h1 : FarDemand9 T.DoubleSet 6 2 := by rw [h]; exact farD01_6_2
    have h2 : FarDemand9 T.DoubleSet 7 3 := by rw [h]; exact farD01_7_3
    have h3 : FarDemand9 T.DoubleSet 2 7 := by rw [h]; exact farD01_2_7
    have p1 := T.actual_pair_pays9 hc hg hf hn hone h1
    have p2 := T.actual_pair_pays9 hc hg hf hn hone h2
    have p3 := T.actual_pair_pays9 hc hg hf hn hone h3
    rw [h] at p1 p2 p3
    exact (pairD01_no9 r s p1 p2 p3).elim
  · have h1 : FarDemand9 T.DoubleSet 7 3 := by rw [h]; exact farD02_7_3
    have p := T.actual_pair_pays9 hc hg hf hn hone h1
    rw [h] at p
    exact Or.inl ⟨h,pairD02_9 r s p⟩
  · have h1 : FarDemand9 T.DoubleSet 5 1 := by rw [h]; exact farD03_5_1
    have h2 : FarDemand9 T.DoubleSet 1 6 := by rw [h]; exact farD03_1_6
    have p1 := T.actual_pair_pays9 hc hg hf hn hone h1
    have p2 := T.actual_pair_pays9 hc hg hf hn hone h2
    rw [h] at p1 p2
    exact Or.inr ⟨h,pairD03_9 r s p1 p2⟩

#print axioms farD01_6_2
#print axioms farD02_7_3
#print axioms farD03_5_1
#print axioms two_double_canonical9
#print axioms pairD01_no9
#print axioms pairD02_9
#print axioms pairD03_9
#print axioms r1_raw_pair_four9
#print axioms r1_canonical_alphabet_cut9
#print axioms localCoreStep9
#print axioms localCoreWalk9
#print axioms actual_farDemand9
#print axioms actual_pair_pays9
#print axioms actual_three_r1_profiles9

end Cycle9Frame
end Erdos934Subcubic
