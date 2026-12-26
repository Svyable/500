import UpperGraph

/-! # Layered full high-label cycle rebate

In the original high-prime graph (X<3p), a center has at most three
neighbors, and an upper-half center has at most two. A connected
component containing lower-half labels pays its cycle excess directly
from the count of those labels. Components with no lower labels use
the already-certified upper-half girth. Native component sums give a
single bound on the actual full high-label graph, not a vertex deletion
bound and not a declaration that this graph is a forest.
-/

namespace HighBlockerCycle
namespace Upper

open Finset SimpleGraph
open scoped BigOperators

/-- Any positive gap between distinct shell offsets with the same high
label is at least the label itself. -/
theorem gap_le_of_common_label {n a b p : ℕ} (h : a<b) (hn : b≤n)
    (ha : p∣n-a) (hb : p∣n-b) : p≤b-a := by
  have hd := Nat.dvd_sub ha hb
  rw [show n-a-(n-b)=b-a by omega] at hd
  exact Nat.le_of_dvd (by omega) hd

/-- Four different occurrences of a prime with X<3p cannot fit in
the actual width-X shell. -/
theorem no_four_hits {X n p a b c d : ℕ} (hx : 1300≤X) (hn : 2*X*X≤n)
    (hp : X<3*p) (ha : Shell X a) (hb : Shell X b) (hc : Shell X c) (hd : Shell X d)
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d)
    (hpa : p∣n-a) (hpb : p∣n-b) (hpc : p∣n-c) (hpd : p∣n-d) : False := by
  have bound (x : ℕ) (h : Shell X x) : x≤n := by
    have := Nat.mul_le_mul_left (2*X) (show 1≤X by omega)
    unfold Shell at h
    omega
  have gap (x y : ℕ) (hsx : Shell X x) (hsy : Shell X y) (hne : x≠y)
      (hdx : p∣n-x) (hdy : p∣n-y) : x+p≤y ∨ y+p≤x := by
    rcases lt_or_gt_of_ne hne with h | h
    · have := gap_le_of_common_label h (bound y hsy) hdx hdy
      exact Or.inl (by omega)
    · have := gap_le_of_common_label h (bound x hsx) hdy hdx
      exact Or.inr (by omega)
  have g₁ := gap a b ha hb hab hpa hpb
  have g₂ := gap a c ha hc hac hpa hpc
  have g₃ := gap a d ha hd had hpa hpd
  have g₄ := gap b c hb hc hbc hpb hpc
  have g₅ := gap b d hb hd hbd hpb hpd
  have g₆ := gap c d hc hd hcd hpc hpd
  unfold Shell at ha hb hc hd
  rcases g₁ with h₁ | h₁ <;> rcases g₂ with h₂ | h₂ <;>
    rcases g₃ with h₃ | h₃ <;> rcases g₄ with h₄ | h₄ <;>
    rcases g₅ with h₅ | h₅ <;> rcases g₆ with h₆ | h₆ <;> omega

/-- Distinct high neighbors of one center have distinct actual shared
offsets, by the already-certified triple-label exclusion. -/
private theorem neighbor_offsets_distinct {X n p q r a b : ℕ}
    (hx : 1300≤X) (hn : 2*X*X≤n ∧ n≤4*X*X)
    (hp : High X p) (hq : High X q) (hr : High X r)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r)
    (ha : Shell X a) (hpa : p∣n-a) (hqa : q∣n-a) (hrb : r∣n-b) : a≠b := by
  intro h
  rw [← h] at hrb
  exact triple_labels_impossible hx hn ha hp hq hr hpq hpr hqr hpa hqa hrb

/-- Original high-label centers have at most three different high
neighbors, with no upper-half assumption. -/
theorem no_four_high_neighbors {X n p q₁ q₂ q₃ q₄ : ℕ}
    (hx : 1300≤X) (hn : 2*X*X≤n ∧ n≤4*X*X) (hp : High X p)
    (hq₁ : High X q₁) (hq₂ : High X q₂) (hq₃ : High X q₃) (hq₄ : High X q₄)
    (h₁₂ : q₁≠q₂) (h₁₃ : q₁≠q₃) (h₁₄ : q₁≠q₄)
    (h₂₃ : q₂≠q₃) (h₂₄ : q₂≠q₄) (h₃₄ : q₃≠q₄)
    (e₁ : Edge X n p q₁) (e₂ : Edge X n p q₂)
    (e₃ : Edge X n p q₃) (e₄ : Edge X n p q₄) : False := by
  obtain ⟨hp₁,a,ha,hpa,hqa⟩ := e₁
  obtain ⟨hp₂,b,hb,hpb,hqb⟩ := e₂
  obtain ⟨hp₃,c,hc,hpc,hqc⟩ := e₃
  obtain ⟨hp₄,d,hd,hpd,hqd⟩ := e₄
  exact no_four_hits hx hn.1 hp.2 ha hb hc hd
    (neighbor_offsets_distinct hx hn hp hq₁ hq₂ hp₁ hp₂ h₁₂ ha hpa hqa hqb)
    (neighbor_offsets_distinct hx hn hp hq₁ hq₃ hp₁ hp₃ h₁₃ ha hpa hqa hqc)
    (neighbor_offsets_distinct hx hn hp hq₁ hq₄ hp₁ hp₄ h₁₄ ha hpa hqa hqd)
    (neighbor_offsets_distinct hx hn hp hq₂ hq₃ hp₂ hp₃ h₂₃ hb hpb hqb hqc)
    (neighbor_offsets_distinct hx hn hp hq₂ hq₄ hp₂ hp₄ h₂₄ hb hpb hqb hqd)
    (neighbor_offsets_distinct hx hn hp hq₃ hq₄ hp₃ hp₄ h₃₄ hc hpc hqc hqd)
    hpa hpb hpc hpd

/-- Native degree at most three on any finite subset of the full high-label graph. -/
theorem full_label_degree_le_three {X n : ℕ} {P : Finset ℕ}
    [DecidableRel (labelGraph X n P).Adj]
    (hx : 1300≤X) (hn : 2*X*X≤n ∧ n≤4*X*X)
    (hP : ∀ p∈P, High X p) (p : P) : (labelGraph X n P).degree p≤3 := by
  by_contra! h
  rw [← card_neighborFinset_eq_degree] at h
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd⟩ := three_lt_card_iff.mp h
  exact no_four_high_neighbors hx hn (hP p.val p.property)
    (hP a.val a.property) (hP b.val b.property) (hP c.val c.property) (hP d.val d.property)
    (fun h => hab (Subtype.ext h)) (fun h => hac (Subtype.ext h)) (fun h => had (Subtype.ext h))
    (fun h => hbc (Subtype.ext h)) (fun h => hbd (Subtype.ext h)) (fun h => hcd (Subtype.ext h))
    ((mem_neighborFinset _ _ _).mp ha) ((mem_neighborFinset _ _ _).mp hb)
    ((mem_neighborFinset _ _ _).mp hc) ((mem_neighborFinset _ _ _).mp hd)

/-- Upper-half centers still have degree at most two when lower high
neighbors are present. -/
theorem full_label_upper_degree_le_two {X n : ℕ} {P : Finset ℕ}
    [DecidableRel (labelGraph X n P).Adj]
    (hx : 1300≤X) (hn : 2*X*X≤n ∧ n≤4*X*X)
    (hP : ∀ p∈P, High X p) (p : P) (hupper : X<2*p.val) :
    (labelGraph X n P).degree p≤2 := by
  by_contra! h
  rw [← card_neighborFinset_eq_degree] at h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h
  exact no_three_high_neighbors hx hn (hP p.val p.property) hupper
    (hP a.val a.property) (hP b.val b.property) (hP c.val c.property)
    (fun h => hab (Subtype.ext h)) (fun h => hac (Subtype.ext h)) (fun h => hbc (Subtype.ext h))
    ((mem_neighborFinset _ _ _).mp ha) ((mem_neighborFinset _ _ _).mp hb)
    ((mem_neighborFinset _ _ _).mp hc)

/-- Native component degree is bounded by the original vertex degree,
without identifying different decidability instances. -/
theorem component_degree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : G.ConnectedComponent)
    [Fintype c] [DecidableRel c.toSimpleGraph.Adj] (v : c) : c.toSimpleGraph.degree v≤G.degree v.val := by
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  apply card_le_card_of_injOn (fun u : c => u.val)
  · intro u hu
    exact (mem_neighborFinset G v.val u.val).mpr ((mem_neighborFinset c.toSimpleGraph v u).mp hu)
  · intro u _ w _ h
    exact Subtype.ext h

/-- A component sum on its actual vertex subtype. -/
noncomputable def componentSum {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.ConnectedComponent) (f : V→ℕ) : ℕ := by
  classical
  exact ∑ v : c, f v.val

/-- Native vertex-partition sums transport arbitrary vertex weights,
using the existing component equivalence rather than rebuilding it. -/
theorem sum_component_weights {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] (f : V→ℕ) :
    (∑ c : G.ConnectedComponent, componentSum c f)=∑ v : V, f v := by
  classical
  calc
    _ = ∑ x : Σ c : G.ConnectedComponent, c, f x.2.val :=
      (Fintype.sum_sigma (fun x : Σ c : G.ConnectedComponent, c => f x.2.val)).symm
    _ = _ := (Fintype.sum_equiv G.verticesEquivSigmaConnectedComponent f
      (fun x => f x.2.val) (fun _ => rfl)).symm

/-- Per-component charge. A lower label is marked by weight 1, an upper
label by 0. A mixed component pays its entire cycle excess from the
lower labels; an upper-only component pays at most one excess edge and,
if cyclic, consumes at least g labels. -/
theorem layered_component_charge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V→ℕ) (hw : ∀ v, w v≤1)
    (hdeg : ∀ v, G.degree v≤2+w v) (g : ℕ)
    (hg : ∀ (c : G.ConnectedComponent), (∀ v : c, w v.val=0) →
      ∀ (v : c) (p : c.toSimpleGraph.Walk v v), p.IsCycle → g≤p.length)
    (c : G.ConnectedComponent) :
    g*(c.toSimpleGraph.edgeSet.ncard+1)≤g*c.supp.ncard+
     g*(componentSum c w)+componentSum c (fun v => 1-w v) := by
  classical
  let H := c.toSimpleGraph
  let e := H.edgeSet.ncard
  let v := c.supp.ncard
  let l := ∑ u : c, w u.val
  let u := ∑ a : c, (1-w a.val)
  have hv : v=Fintype.card c := Nat.card_eq_fintype_card
  have hvlu : v=l+u := by
    calc
      v = ∑ _a : c, (1:ℕ) := by simp [hv]
      _ = ∑ a : c, (w a.val+(1-w a.val)) := by
        apply sum_congr rfl
        intro a _
        have := hw a.val
        omega
      _ = l+u := by rw [sum_add_distrib]
  have hcd (a : c) : H.degree a≤2+w a.val :=
    (component_degree_le G c a).trans (hdeg a.val)
  have hs : (∑ a : c, H.degree a)≤∑ a : c, (2+w a.val) :=
    sum_le_sum fun a _ => hcd a
  rw [H.sum_degrees_eq_twice_card_edges,sum_add_distrib] at hs
  have he : e=H.edgeFinset.card := by
    change Nat.card H.edgeSet=H.edgeFinset.card
    rw [Nat.card_eq_fintype_card,edgeFinset_card]
  have hhand : 2*e≤2*v+l := by
    simp only [sum_const,card_univ,nsmul_eq_mul] at hs
    rw [he,hv]
    dsimp [l]
    nlinarith only [hs]
  change g*(e+1)≤g*v+g*l+u
  by_cases hl : 0<l
  · have hmix : e+1≤v+l := by omega
    have hmul := Nat.mul_le_mul_left g hmix
    nlinarith only [hmul,Nat.zero_le u]
  · have hl0 : l=0 := by omega
    have hnol (a : c) : w a.val=0 := by
      have hle : w a.val≤l := by
        dsimp [l]
        exact single_le_sum (f := fun x : c => w x.val) (fun _ _ => Nat.zero_le _) (mem_univ a)
      omega
    have huv : u=v := by omega
    have hele : e≤v := by omega
    by_cases ha : H.IsAcyclic
    · have ht : H.IsTree := ⟨c.connected_toSimpleGraph,ha⟩
      have ht' : e+1=v := ht.ncard_edgeSet_add_one
      rw [ht',hl0,mul_zero,add_zero]
      omega
    · obtain ⟨a,p,hp⟩ := not_isAcyclic_iff_exists_isCycle.mp ha
      have hg' : g≤v := le_trans (hg c hnol a p hp) hp.length_le_natCard
      have hmul := Nat.mul_le_mul_left g (show e+1≤v+1 by omega)
      rw [hl0,mul_zero,add_zero,huv]
      nlinarith only [hmul,hg']

/-- Global layered excess bound via native exact component edge and
vertex sums. No graph is replaced by a deleted-vertex approximation. -/
theorem layered_rank_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V→ℕ) (hw : ∀ v, w v≤1)
    (hdeg : ∀ v, G.degree v≤2+w v) (g : ℕ)
    (hg : ∀ (c : G.ConnectedComponent), (∀ v : c, w v.val=0) →
      ∀ (v : c) (p : c.toSimpleGraph.Walk v v), p.IsCycle → g≤p.length) :
    g*(G.edgeSet.ncard+Nat.card G.ConnectedComponent-Nat.card V)≤
      g*(∑ v : V, w v)+∑ v : V, (1-w v) := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have htotal : g*(G.edgeSet.ncard+Nat.card G.ConnectedComponent)≤
      g*Nat.card V+g*(∑ v : V, w v)+∑ v : V, (1-w v) := by
    calc
      _ = ∑ c : G.ConnectedComponent, g*(c.toSimpleGraph.edgeSet.ncard+1) := by
        rw [← mul_sum,sum_add_distrib,G.sum_connectedComponent_ncard_edgeSet]
        simp [Nat.card_eq_fintype_card]
      _ ≤ ∑ c : G.ConnectedComponent, (g*c.supp.ncard+
          g*(componentSum c w)+componentSum c (fun v => 1-w v)) :=
        sum_le_sum fun c _ => layered_component_charge G w hw hdeg g hg c
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,
          G.sum_connectedComponent_ncard_supp,sum_component_weights G w,
          sum_component_weights G (fun v => 1-w v)]
  rw [Nat.mul_sub_left_distrib]
  omega

/-- One on lower-half labels, zero on upper-half labels. -/
def lowerMark (X p : ℕ) : ℕ := if 2*p≤X then 1 else 0

/-- The actual full high-label graph has cycle excess paid by lower-half
labels plus the girth-discounted upper-half population. -/
theorem full_label_rank_bound {X n g : ℕ} {P : Finset ℕ}
    [DecidableRel (labelGraph X n P).Adj]
    (hx : 1300≤X) (hn : 2*X*X≤n ∧ n≤4*X*X)
    (hP : ∀ p∈P, High X p) (hg : GirthTarget X g) :
    g*((labelGraph X n P).edgeSet.ncard+
      Nat.card (labelGraph X n P).ConnectedComponent-P.card)≤
      g*((univ : Finset P).filter (fun p => 2*p.val≤X)).card+
      ((univ : Finset P).filter (fun p => X<2*p.val)).card := by
  classical
  let G := labelGraph X n P
  let w (p : P) := lowerMark X p.val
  have hw : ∀ p, w p≤1 := by
    intro p
    by_cases h : 2*p.val≤X <;> simp [w,lowerMark,h]
  have hd : ∀ p, G.degree p≤2+w p := by
    intro p
    by_cases h : 2*p.val≤X
    · simpa [w,lowerMark,h] using full_label_degree_le_three hx hn hP p
    · simpa [w,lowerMark,h] using full_label_upper_degree_le_two hx hn hP p (by omega)
  have hg' (c : G.ConnectedComponent) (hu : ∀ p : c, w p.val=0)
      (v : c) (p : c.toSimpleGraph.Walk v v) (hc : p.IsCycle) : g≤p.length := by
    apply walk_length_ge_target (fun a : c => a.val.val)
      (fun x y h => Subtype.ext (Subtype.ext h)) hx hn _ (fun h => h) hg hc
    intro a
    refine ⟨hP a.val.val a.val.property,?_⟩
    have hm := hu a
    by_contra! h
    simp [w,lowerMark,h] at hm
  have h := layered_rank_bound G w hw hd g hg'
  have hV : Nat.card P=P.card := by simp [Nat.card_eq_fintype_card]
  have hL : (∑ p : P, w p)=((univ : Finset P).filter (fun p => 2*p.val≤X)).card := by
    simp [w,lowerMark]
  have hU : (∑ p : P, (1-w p))=((univ : Finset P).filter (fun p => X<2*p.val)).card := by
    calc
      _ = ∑ p : P, if X<2*p.val then (1:ℕ) else 0 := by
        apply sum_congr rfl
        intro p _
        by_cases hp : 2*p.val≤X
        · simp [w,lowerMark,hp,show ¬X<2*p.val by omega]
        · simp [w,lowerMark,hp,show X<2*p.val by omega]
      _ = _ := by simp
  rw [hV,hL,hU] at h
  exact h

/-- Actual reachability-preserving spanning-forest loss on the full high
graph, using natural subtraction in the nonnegative order. -/
theorem full_label_forest_rebate {X n g : ℕ} {P : Finset ℕ}
    [DecidableRel (labelGraph X n P).Adj]
    (hx : 1300≤X) (hn : 2*X*X≤n ∧ n≤4*X*X)
    (hP : ∀ p∈P, High X p) (hg : GirthTarget X g)
    (F : SimpleGraph P) (_hF : F≤labelGraph X n P)
    (ha : F.IsAcyclic) (hreach : F.Reachable=(labelGraph X n P).Reachable) :
    g*((labelGraph X n P).edgeSet.ncard-F.edgeSet.ncard)≤
      g*((univ : Finset P).filter (fun p => 2*p.val≤X)).card+
      ((univ : Finset P).filter (fun p => X<2*p.val)).card := by
  let G := labelGraph X n P
  have he := ha.ncard_edgeSet_add_card_connectedComponent
  have hcomp : Nat.card F.ConnectedComponent=Nat.card G.ConnectedComponent := by
    unfold ConnectedComponent
    rw [show F.Reachable=G.Reachable from hreach]
  have hV : Nat.card P=P.card := by simp [Nat.card_eq_fintype_card]
  rw [hcomp,hV] at he
  have hr : G.edgeSet.ncard-F.edgeSet.ncard=G.edgeSet.ncard+
      Nat.card G.ConnectedComponent-P.card := by omega
  change g*(G.edgeSet.ncard-F.edgeSet.ncard)≤_
  rw [hr]
  exact full_label_rank_bound hx hn hP hg

end Upper
end HighBlockerCycle

#print axioms HighBlockerCycle.Upper.gap_le_of_common_label
#print axioms HighBlockerCycle.Upper.no_four_hits
#print axioms HighBlockerCycle.Upper.no_four_high_neighbors
#print axioms HighBlockerCycle.Upper.full_label_degree_le_three
#print axioms HighBlockerCycle.Upper.full_label_upper_degree_le_two
#print axioms HighBlockerCycle.Upper.component_degree_le
#print axioms HighBlockerCycle.Upper.sum_component_weights
#print axioms HighBlockerCycle.Upper.layered_component_charge
#print axioms HighBlockerCycle.Upper.layered_rank_bound
#print axioms HighBlockerCycle.Upper.full_label_rank_bound
#print axioms HighBlockerCycle.Upper.full_label_forest_rebate
