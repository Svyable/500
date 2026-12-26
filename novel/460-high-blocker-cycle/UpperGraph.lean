import UpperHalf
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Native upper-half degree and cycle rebate

Three distinct high neighbors of an upper-half label would demand
three distinct shell offsets. Every pair would be separated by the
same prime, which is impossible. Thus the actual finite native graph
has degree at most two. The prior actual girth theorem transports
to native cyclic walks. In a finite degree-two graph the cyclomatic
excess is exactly the number of cyclic components; each cyclic component
consumes at least the girth number of vertices. This bounds the rebate
lost by a spanning forest, without declaring the graph a forest.
-/

namespace HighBlockerCycle
namespace Upper

open Finset SimpleGraph
open scoped BigOperators

/-- No upper-half prime can divide three different shell translates. -/
theorem no_three_hits {X n a b c p : ℕ} (hx : 1300≤X) (hn : 2*X*X≤n)
    (hupper : X<2*p) (ha : Shell X a) (hb : Shell X b) (hc : Shell X c)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hda : p∣n-a) (hdb : p∣n-b) (hdc : p∣n-c) : False := by
  have bound (x : ℕ) (h : Shell X x) : x≤n := by
    have := Nat.mul_le_mul_left (2*X) (show 1≤X by omega)
    unfold Shell at h
    omega
  have gap (x y : ℕ) (hsx : Shell X x) (hsy : Shell X y) (hne : x≠y)
      (hdx : p∣n-x) (hdy : p∣n-y) : x+p=y ∨ y+p=x := by
    rcases lt_or_gt_of_ne hne with h | h
    · have := gap_eq_label hupper hsx hsy (bound y hsy) h hdx hdy
      exact Or.inl (by omega)
    · have := gap_eq_label hupper hsy hsx (bound x hsx) h hdy hdx
      exact Or.inr (by omega)
  have g₁ := gap a b ha hb hab hda hdb
  have g₂ := gap a c ha hc hac hda hdc
  have g₃ := gap b c hb hc hbc hdb hdc
  rcases g₁ with h | h <;> rcases g₂ with h' | h' <;> rcases g₃ with h'' | h'' <;> omega

/-- The center may be upper-half even if its neighbors are only high.
Three different actual high neighbors are impossible. -/
theorem no_three_high_neighbors {X n p q₁ q₂ q₃ : ℕ}
    (hx : 1300≤X) (hn : 2*X*X≤n ∧ n≤4*X*X)
    (hp : High X p) (hupper : X<2*p)
    (hq₁ : High X q₁) (hq₂ : High X q₂) (hq₃ : High X q₃)
    (h₁₂ : q₁≠q₂) (h₁₃ : q₁≠q₃) (h₂₃ : q₂≠q₃)
    (e₁ : Edge X n p q₁) (e₂ : Edge X n p q₂) (e₃ : Edge X n p q₃) : False := by
  obtain ⟨hp₁,a,ha,hpa,hqa⟩ := e₁
  obtain ⟨hp₂,b,hb,hpb,hqb⟩ := e₂
  obtain ⟨hp₃,c,hc,hpc,hqc⟩ := e₃
  have hab : a≠b := by
    intro h
    rw [← h] at hqb
    exact triple_labels_impossible hx hn ha hp hq₁ hq₂ hp₁ hp₂ h₁₂ hpa hqa hqb
  have hac : a≠c := by
    intro h
    rw [← h] at hqc
    exact triple_labels_impossible hx hn ha hp hq₁ hq₃ hp₁ hp₃ h₁₃ hpa hqa hqc
  have hbc : b≠c := by
    intro h
    rw [← h] at hqc
    exact triple_labels_impossible hx hn hb hp hq₂ hq₃ hp₂ hp₃ h₂₃ hpb hqb hqc
  exact no_three_hits hx hn.1 hupper ha hb hc hab hac hbc hpa hpb hpc

/-- Actual finite native graph on a finite set of labels. -/
def labelGraph (X n : ℕ) (P : Finset ℕ) : SimpleGraph P where
  Adj p q := Edge X n p.val q.val
  symm.symm := by rintro p q ⟨h,a,ha,hp,hq⟩; exact ⟨h.symm,a,ha,hq,hp⟩
  loopless.irrefl := by intro p h; exact h.1 rfl

/-- Degree at most two on the induced upper-half graph. -/
theorem labelGraph_degree_le_two {X n : ℕ} {P : Finset ℕ}
    [DecidableRel (labelGraph X n P).Adj]
    (hx : 1300≤X) (hn : 2*X*X≤n ∧ n≤4*X*X)
    (hP : ∀ p∈P, High X p ∧ X<2*p) (p : P) :
    (labelGraph X n P).degree p ≤ 2 := by
  by_contra! h
  rw [← card_neighborFinset_eq_degree] at h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h
  exact no_three_high_neighbors hx hn (hP p.val p.property).1 (hP p.val p.property).2
    (hP a.val a.property).1 (hP b.val b.property).1 (hP c.val c.property).1
    (fun h => hab (Subtype.ext h)) (fun h => hac (Subtype.ext h)) (fun h => hbc (Subtype.ext h))
    ((mem_neighborFinset _ _ _).mp ha) ((mem_neighborFinset _ _ _).mp hb) ((mem_neighborFinset _ _ _).mp hc)

set_option maxRecDepth 10000 in
/-- Sharp local dropped-premise control: a lower-half high prime has three
genuine high neighbors in the same square-scale regime. -/
theorem lower_half_degree_three_control :
    1300 ≤ (1300:ℕ) ∧ 2*1300*1300 ≤ (3389063:ℕ) ∧ 3389063 ≤ 4*1300*1300 ∧
    High 1300 439 ∧ 2*439≤1300 ∧ High 1300 7717 ∧ High 1300 643 ∧ High 1300 1543 ∧
    Edge 1300 3389063 439 7717 ∧ Edge 1300 3389063 439 643 ∧ Edge 1300 3389063 439 1543 := by
  refine ⟨by decide,by decide,by decide,by norm_num [High],by decide,by norm_num [High],
    by norm_num [High],by norm_num [High],⟨by decide,1300,by decide,by decide,by decide⟩,
    ⟨by decide,1739,by decide,by decide,by decide⟩,⟨by decide,2178,by decide,by decide,by decide⟩⟩

/-- Transport a native cyclic walk to the previous native-Edge cyclic
packet. This works equally well in a connected component. -/
theorem raw_cycle_of_walk {V : Type*} {G : SimpleGraph V} (p : V→ℕ)
    (hinj : Function.Injective p) {X n : ℕ} (hp : ∀ v, High X (p v) ∧ X<2*p v)
    (he : ∀ {u v : V}, G.Adj u v → Edge X n (p u) (p v))
    {v : V} {w : G.Walk v v} (hw : w.IsCycle) :
    RawUpperCycle X n w.length := by
  refine ⟨fun i => p (w.getVert i),?_,?_,?_,?_⟩
  · simp
  · intro i j hi hj hij h
    exact hij (hw.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) (hinj h))
  · intro i _
    exact hp (w.getVert i)
  · intro i hi
    exact he (w.adj_getVert_succ hi)

/-- A numerical girth target g is certified if all smaller admissible
even lengths violate the strict parity-product bound. -/
def GirthTarget (X g : ℕ) : Prop :=
  ∀ s : ℕ, 3≤2*(s+1) → 2*(s+1)<g → (s+1)*4*16^s≤X

/-- Native walk girth follows from the actual arithmetic theorem. -/
theorem walk_length_ge_target {V : Type*} {G : SimpleGraph V} (p : V→ℕ)
    (hinj : Function.Injective p) {X n g : ℕ} (hx : 1300≤X) (hn : 2*X*X≤n ∧ n≤4*X*X)
    (hp : ∀ v, High X (p v) ∧ X<2*p v)
    (he : ∀ {u v : V}, G.Adj u v → Edge X n (p u) (p v))
    (hg : GirthTarget X g)
    {v : V} {w : G.Walk v v} (hw : w.IsCycle) : g≤w.length := by
  have hr := raw_cycle_of_walk p hinj hp he hw
  have h3 := hw.three_le_length
  have hpar := upper_cycle_even hx hn h3 hr
  let s := w.length/2-1
  have hlen : w.length=2*(s+1) := by dsimp [s]; omega
  rw [hlen] at hr h3 ⊢
  by_contra! h
  exact (not_lt_of_ge (hg s h3 h)) (upper_even_cycle_bound hx hn h3 hr)

/-- At scale X≥3072 the actual upper-half girth is at least eight. -/
theorem target_eight {X : ℕ} (hx : 3072≤X) : GirthTarget X 8 := by
  intro s hs hg
  have : s=1 ∨ s=2 := by omega
  rcases this with rfl | rfl
  · norm_num
    omega
  · simpa using hx


/-- Degree at most two bounds the number of edges in each connected
component by its number of vertices. This uses the native degree sum. -/
theorem component_edge_le_vertices {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v≤2)
    (c : G.ConnectedComponent) : c.toSimpleGraph.edgeSet.ncard≤c.supp.ncard := by
  classical
  let H := c.toSimpleGraph
  have hcd (v : c) : H.degree v≤2 := by
    by_contra! hh
    rw [← card_neighborFinset_eq_degree] at hh
    obtain ⟨u,w,z,hu,hw,hz,huw,huz,hwz⟩ := two_lt_card_iff.mp hh
    have hu' : G.Adj v.val u.val := (mem_neighborFinset H v u).mp hu
    have hw' : G.Adj v.val w.val := (mem_neighborFinset H v w).mp hw
    have hz' : G.Adj v.val z.val := (mem_neighborFinset H v z).mp hz
    have hc' : 2<(G.neighborFinset v.val).card :=
      two_lt_card_iff.mpr ⟨u.val,w.val,z.val,
        (mem_neighborFinset _ _ _).mpr hu',(mem_neighborFinset _ _ _).mpr hw',
        (mem_neighborFinset _ _ _).mpr hz',
        fun h => huw (Subtype.ext h),fun h => huz (Subtype.ext h),fun h => hwz (Subtype.ext h)⟩
    rw [card_neighborFinset_eq_degree] at hc'
    have := hdeg v.val
    omega
  have hs : (∑ v : c, H.degree v)≤∑ _v : c, (2:ℕ) :=
    sum_le_sum fun v _ => hcd v
  rw [H.sum_degrees_eq_twice_card_edges] at hs
  simp at hs
  have hc : H.edgeFinset.card≤Fintype.card c := by omega
  change Nat.card H.edgeSet≤Nat.card c
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← edgeFinset_card]
  exact hc

/-- One if a native connected component contains a cycle, zero otherwise. -/
noncomputable def cycleIndicator {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) : ℕ := by
  classical
  exact if c.toSimpleGraph.IsAcyclic then 0 else 1

/-- The number of cyclic native connected components. -/
noncomputable def cyclicComponentCount {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ := by
  classical
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  exact ∑ c : G.ConnectedComponent, cycleIndicator c

/-- In a degree-at-most-two graph a connected component has edge count
equal to vertex count minus one if acyclic, and equal to vertex count
if cyclic. No assertion is made that a general graph has this property. -/
theorem component_cycle_rank {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v≤2)
    (c : G.ConnectedComponent) :
    c.toSimpleGraph.edgeSet.ncard+1=c.supp.ncard+cycleIndicator c := by
  classical
  have hc := component_edge_le_vertices G hdeg c
  by_cases ha : c.toSimpleGraph.IsAcyclic
  · have ht : c.toSimpleGraph.IsTree := ⟨c.connected_toSimpleGraph,ha⟩
    simpa [cycleIndicator,ha] using ht.ncard_edgeSet_add_one
  · have hlo := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    change c.supp.ncard≤c.toSimpleGraph.edgeSet.ncard+1 at hlo
    have hne : c.toSimpleGraph.edgeSet.ncard+1≠c.supp.ncard := by
      intro he
      have ht : c.toSimpleGraph.IsTree := isTree_iff_connected_and_card.mpr ⟨c.connected_toSimpleGraph,he⟩
      exact ha ht.isAcyclic
    have hi : cycleIndicator c=1 := by simp [cycleIndicator,ha]
    rw [hi]
    omega

/-- Exact cyclomatic accounting from native component sums. -/
theorem degree_two_rank_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v≤2) :
    G.edgeSet.ncard+Nat.card G.ConnectedComponent=
      Nat.card V+cyclicComponentCount G := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hsum : (∑ c : G.ConnectedComponent, (c.toSimpleGraph.edgeSet.ncard+1))=
      ∑ c : G.ConnectedComponent, (c.supp.ncard+cycleIndicator c) :=
    sum_congr rfl fun c _ => component_cycle_rank G hdeg c
  rw [sum_add_distrib,sum_add_distrib,
    G.sum_connectedComponent_ncard_edgeSet,G.sum_connectedComponent_ncard_supp] at hsum
  simpa [cyclicComponentCount,Nat.card_eq_fintype_card] using hsum

/-- Each cyclic connected component spends at least g vertices.
The bound is meaningful without assuming the graph is a forest. -/
theorem cyclic_count_le_girth_capacity {V : Type*} [Fintype V]
    (G : SimpleGraph V) (g : ℕ)
    (hg : ∀ (c : G.ConnectedComponent) (v : c) (w : c.toSimpleGraph.Walk v v),
      w.IsCycle → g≤w.length) :
    g*cyclicComponentCount G≤Nat.card V := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  change g*(∑ c : G.ConnectedComponent, cycleIndicator c)≤Nat.card V
  rw [mul_sum,← G.sum_connectedComponent_ncard_supp]
  apply sum_le_sum
  intro c _
  by_cases ha : c.toSimpleGraph.IsAcyclic
  · simp [cycleIndicator,ha]
  · obtain ⟨v,w,hw⟩ := not_isAcyclic_iff_exists_isCycle.mp ha
    have hv : g≤Nat.card c := le_trans (hg c v w hw) hw.length_le_natCard
    simpa [cycleIndicator,ha] using hv

/-- In any finite subset of upper-half labels, the native cyclomatic excess
costs at least g vertices per excess edge. Actual arithmetic supplies g. -/
theorem labelGraph_cycle_rank_bound {X n g : ℕ} {P : Finset ℕ}
    [DecidableRel (labelGraph X n P).Adj]
    (hx : 1300≤X) (hn : 2*X*X≤n ∧ n≤4*X*X)
    (hP : ∀ p∈P, High X p ∧ X<2*p) (hg : GirthTarget X g) :
    g*((labelGraph X n P).edgeSet.ncard+
      Nat.card (labelGraph X n P).ConnectedComponent-P.card)≤P.card := by
  classical
  let G := labelGraph X n P
  have hd : ∀ p, G.degree p≤2 := labelGraph_degree_le_two hx hn hP
  have heq := degree_two_rank_eq G hd
  have hcap := cyclic_count_le_girth_capacity G g (fun c v w hw =>
    walk_length_ge_target (fun a : c => a.val.val)
      (fun x y h => Subtype.ext (Subtype.ext h))
      hx hn (fun a => hP a.val.val a.val.property) (fun h => h) hg hw)
  have hV : Nat.card P = P.card := by simp [Nat.card_eq_fintype_card]
  rw [hV] at heq hcap
  have hrank : G.edgeSet.ncard+Nat.card G.ConnectedComponent-P.card=cyclicComponentCount G := by omega
  change g*(G.edgeSet.ncard+Nat.card G.ConnectedComponent-P.card)≤P.card
  rw [hrank]
  exact hcap

/-- Exact spanning-forest rebate loss bound in the actual finite induced
upper-half graph. The forest is reachability-preserving, not arbitrary. -/
theorem labelGraph_forest_rebate_bound {X n g : ℕ} {P : Finset ℕ}
    [DecidableRel (labelGraph X n P).Adj]
    (hx : 1300≤X) (hn : 2*X*X≤n ∧ n≤4*X*X)
    (hP : ∀ p∈P, High X p ∧ X<2*p) (hg : GirthTarget X g)
    (F : SimpleGraph P) (_hF : F≤labelGraph X n P)
    (ha : F.IsAcyclic) (hreach : F.Reachable=(labelGraph X n P).Reachable) :
    g*((labelGraph X n P).edgeSet.ncard-F.edgeSet.ncard)≤P.card := by
  let G := labelGraph X n P
  have he := ha.ncard_edgeSet_add_card_connectedComponent
  have hcomp : Nat.card F.ConnectedComponent=Nat.card G.ConnectedComponent := by
    unfold ConnectedComponent
    rw [show F.Reachable=G.Reachable from hreach]
  have hV : Nat.card P = P.card := by simp [Nat.card_eq_fintype_card]
  rw [hcomp,hV] at he
  have hrank : G.edgeSet.ncard-F.edgeSet.ncard=G.edgeSet.ncard+
      Nat.card G.ConnectedComponent-P.card := by omega
  change g*(G.edgeSet.ncard-F.edgeSet.ncard)≤P.card
  rw [hrank]
  exact labelGraph_cycle_rank_bound hx hn hP hg

end Upper
end HighBlockerCycle

#print axioms HighBlockerCycle.Upper.no_three_hits
#print axioms HighBlockerCycle.Upper.no_three_high_neighbors
#print axioms HighBlockerCycle.Upper.labelGraph_degree_le_two
#print axioms HighBlockerCycle.Upper.lower_half_degree_three_control
#print axioms HighBlockerCycle.Upper.raw_cycle_of_walk
#print axioms HighBlockerCycle.Upper.walk_length_ge_target
#print axioms HighBlockerCycle.Upper.target_eight
#print axioms HighBlockerCycle.Upper.component_edge_le_vertices
#print axioms HighBlockerCycle.Upper.component_cycle_rank
#print axioms HighBlockerCycle.Upper.degree_two_rank_eq
#print axioms HighBlockerCycle.Upper.cyclic_count_le_girth_capacity
#print axioms HighBlockerCycle.Upper.labelGraph_cycle_rank_bound
#print axioms HighBlockerCycle.Upper.labelGraph_forest_rebate_bound
