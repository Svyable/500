import LayeredGraph

/-! # Long-label pruning of the actual high-prime rebate

A label at least the shell width occurs at most once. Triple-label
exclusion therefore makes every such vertex of degree at most one.
A refined component handshake deletes its charge: mixed components
still pay from lower labels, while a purely upper component with a
long label is a tree. The resulting cycle-rank tariff uses only
primes strictly below the shell width. -/

namespace HighBlockerCycle
namespace Upper

open Finset SimpleGraph
open scoped BigOperators

/-- Two genuinely different shell offsets cannot share a label at least
as large as the shell width. -/
theorem no_two_long_hits {X n p a b : ℕ} (hx : 1300≤X) (hn : 2*X*X≤n)
    (hp : X≤p) (ha : Shell X a) (hb : Shell X b) (hab : a≠b)
    (hpa : p∣n-a) (hpb : p∣n-b) : False := by
  have bound (x : ℕ) (h : Shell X x) : x≤n := by
    have := Nat.mul_le_mul_left (2*X) (show 1≤X by omega)
    unfold Shell at h
    omega
  rcases lt_or_gt_of_ne hab with h | h
  · have := gap_le_of_common_label h (bound b hb) hpa hpb
    unfold Shell at ha hb
    omega
  · have := gap_le_of_common_label h (bound a ha) hpb hpa
    unfold Shell at ha hb
    omega

/-- Long high labels have at most one distinct high neighbor. -/
theorem no_two_long_neighbors {X n p q r : ℕ}
    (hx : 1300≤X) (hn : 2*X*X≤n ∧ n≤4*X*X)
    (hp : High X p) (hl : X≤p) (hq : High X q) (hr : High X r)
    (hqr : q≠r) (e₁ : Edge X n p q) (e₂ : Edge X n p r) : False := by
  obtain ⟨hpq,a,ha,hpa,hqa⟩ := e₁
  obtain ⟨hpr,b,hb,hpb,hrb⟩ := e₂
  have hab : a≠b := by
    intro h
    rw [←h] at hrb
    exact triple_labels_impossible hx hn ha hp hq hr hpq hpr hqr hpa hqa hrb
  exact no_two_long_hits hx hn.1 hl ha hb hab hpa hpb

/-- The actual full graph has no branching at any long label. -/
theorem full_label_long_degree_le_one {X n : ℕ} {P : Finset ℕ}
    [DecidableRel (labelGraph X n P).Adj]
    (hx : 1300≤X) (hn : 2*X*X≤n ∧ n≤4*X*X)
    (hP : ∀ p∈P, High X p) (p : P) (hl : X≤p.val) :
    (labelGraph X n P).degree p≤1 := by
  by_contra! h
  rw [←card_neighborFinset_eq_degree] at h
  obtain ⟨a,b,ha,hb,hab⟩ := one_lt_card_iff.mp h
  exact no_two_long_neighbors hx hn (hP p.val p.property) hl
    (hP a.val a.property) (hP b.val b.property) (fun h => hab (Subtype.ext h))
    ((mem_neighborFinset _ _ _).mp ha) ((mem_neighborFinset _ _ _).mp hb)

/-- Refined component tariff: lower labels cost one whole excess edge,
short upper labels pay the girth budget, degree-at-most-one labels pay
nothing. The latter cannot belong to a cyclic purely upper component. -/
theorem short_component_charge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w z : V→ℕ) (hwz : ∀ v, w v+z v≤1)
    (hdeg : ∀ v, G.degree v≤1+2*w v+z v) (g : ℕ)
    (hg : ∀ (c : G.ConnectedComponent), (∀ v : c, w v.val=0) →
      ∀ (v : c) (p : c.toSimpleGraph.Walk v v), p.IsCycle → g≤p.length)
    (c : G.ConnectedComponent) :
    g*(c.toSimpleGraph.edgeSet.ncard+1)≤g*c.supp.ncard+
      g*(componentSum c w)+componentSum c z := by
  classical
  let H := c.toSimpleGraph
  let e := H.edgeSet.ncard
  let v := c.supp.ncard
  let l := ∑ a : c, w a.val
  let u := ∑ a : c, z a.val
  have hv : v=Fintype.card c := Nat.card_eq_fintype_card
  have hlu : l+u≤v := by
    calc
      l+u = ∑ a : c, (w a.val+z a.val) := by rw [sum_add_distrib]
      _ ≤ ∑ _a : c, (1:ℕ) := sum_le_sum fun a _ => hwz a.val
      _ = v := by simp [hv]
  have hs : (∑ a : c, H.degree a)≤∑ a : c, (1+2*w a.val+z a.val) :=
    sum_le_sum fun a _ => (component_degree_le G c a).trans (hdeg a.val)
  rw [H.sum_degrees_eq_twice_card_edges,sum_add_distrib,sum_add_distrib,←mul_sum] at hs
  have he : e=H.edgeFinset.card := by
    change Nat.card H.edgeSet=H.edgeFinset.card
    rw [Nat.card_eq_fintype_card,edgeFinset_card]
  have hhand : 2*e≤v+2*l+u := by
    simp only [sum_const,card_univ,nsmul_eq_mul] at hs
    rw [he,hv]
    dsimp [l,u]
    nlinarith only [hs]
  change g*(e+1)≤g*v+g*l+u
  by_cases hl : 0<l
  · have hmix : e+1≤v+l := by omega
    have hm := Nat.mul_le_mul_left g hmix
    nlinarith only [hm,Nat.zero_le u]
  · have hl0 : l=0 := by omega
    have hnol (a : c) : w a.val=0 := by
      have hle : w a.val≤l := by
        dsimp [l]
        exact single_le_sum (f := fun x : c => w x.val) (fun _ _ => Nat.zero_le _) (mem_univ a)
      omega
    have hconn := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    change v≤e+1 at hconn
    by_cases hu : u<v
    · have htree : e+1=v := by omega
      rw [htree,hl0,mul_zero,add_zero]
      omega
    · have huv : u=v := by omega
      by_cases ha : H.IsAcyclic
      · have ht : H.IsTree := ⟨c.connected_toSimpleGraph,ha⟩
        have ht' : e+1=v := ht.ncard_edgeSet_add_one
        rw [ht',hl0,mul_zero,add_zero]
        omega
      · obtain ⟨a,p,hp⟩ := not_isAcyclic_iff_exists_isCycle.mp ha
        have hg' : g≤v := le_trans (hg c hnol a p hp) hp.length_le_natCard
        have hm := Nat.mul_le_mul_left g (show e+1≤v+1 by omega)
        rw [hl0,mul_zero,add_zero,huv]
        nlinarith only [hm,hg']

/-- Sum the pruned tariff over native components, charging only the
two productive label classes. -/
theorem short_rank_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w z : V→ℕ) (hwz : ∀ v, w v+z v≤1)
    (hdeg : ∀ v, G.degree v≤1+2*w v+z v) (g : ℕ)
    (hg : ∀ (c : G.ConnectedComponent), (∀ v : c, w v.val=0) →
      ∀ (v : c) (p : c.toSimpleGraph.Walk v v), p.IsCycle → g≤p.length) :
    g*(G.edgeSet.ncard+Nat.card G.ConnectedComponent-Nat.card V)≤
      g*(∑ v : V, w v)+∑ v : V, z v := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have htotal : g*(G.edgeSet.ncard+Nat.card G.ConnectedComponent)≤
      g*Nat.card V+g*(∑ v : V, w v)+∑ v : V, z v := by
    calc
      _ = ∑ c : G.ConnectedComponent, g*(c.toSimpleGraph.edgeSet.ncard+1) := by
        rw [←mul_sum,sum_add_distrib,G.sum_connectedComponent_ncard_edgeSet]
        simp [Nat.card_eq_fintype_card]
      _ ≤ ∑ c : G.ConnectedComponent, (g*c.supp.ncard+
          g*(componentSum c w)+componentSum c z) :=
        sum_le_sum fun c _ => short_component_charge G w z hwz hdeg g hg c
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,
          G.sum_connectedComponent_ncard_supp,sum_component_weights G w,
          sum_component_weights G z]
  rw [Nat.mul_sub_left_distrib]
  omega

/-- Upper-half label strictly below shell width. -/
def shortUpperMark (X p : ℕ) : ℕ := if X<2*p ∧ p<X then 1 else 0

/-- Actual cycle rank charged only to labels below shell width. The
ambient label set may include arbitrarily large primes. -/
theorem full_label_short_rank_bound {X n g : ℕ} {P : Finset ℕ}
    [DecidableRel (labelGraph X n P).Adj]
    (hx : 1300≤X) (hn : 2*X*X≤n ∧ n≤4*X*X)
    (hP : ∀ p∈P, High X p) (hg : GirthTarget X g) :
    g*((labelGraph X n P).edgeSet.ncard+
      Nat.card (labelGraph X n P).ConnectedComponent-P.card)≤
      g*((univ : Finset P).filter (fun p => 2*p.val≤X)).card+
      ((univ : Finset P).filter (fun p => X<2*p.val ∧ p.val<X)).card := by
  classical
  let G := labelGraph X n P
  let w (p : P) := lowerMark X p.val
  let z (p : P) := shortUpperMark X p.val
  have hwz : ∀ p, w p+z p≤1 := by
    intro p
    by_cases h : 2*p.val≤X
    · simp [w,z,lowerMark,shortUpperMark,h,show ¬X<2*p.val by omega]
    · by_cases hs : p.val<X <;> simp [w,z,lowerMark,shortUpperMark,h,hs,show X<2*p.val by omega]
  have hd : ∀ p, G.degree p≤1+2*w p+z p := by
    intro p
    by_cases h : 2*p.val≤X
    · simpa [w,z,lowerMark,shortUpperMark,h,show ¬X<2*p.val by omega] using
        full_label_degree_le_three hx hn hP p
    · by_cases hs : p.val<X
      · simpa [w,z,lowerMark,shortUpperMark,h,hs,show X<2*p.val by omega] using
          full_label_upper_degree_le_two hx hn hP p (by omega)
      · simpa [w,z,lowerMark,shortUpperMark,h,hs] using
          full_label_long_degree_le_one hx hn hP p (by omega)
  have hg' (c : G.ConnectedComponent) (hu : ∀ p : c, w p.val=0)
      (v : c) (p : c.toSimpleGraph.Walk v v) (hc : p.IsCycle) : g≤p.length := by
    apply walk_length_ge_target (fun a : c => a.val.val)
      (fun x y h => Subtype.ext (Subtype.ext h)) hx hn _ (fun h => h) hg hc
    intro a
    refine ⟨hP a.val.val a.val.property,?_⟩
    have hm := hu a
    by_contra! h
    simp [w,lowerMark,h] at hm
  have h := short_rank_bound G w z hwz hd g hg'
  have hV : Nat.card P=P.card := by simp [Nat.card_eq_fintype_card]
  have hL : (∑ p : P, w p)=((univ : Finset P).filter (fun p => 2*p.val≤X)).card := by
    simp [w,lowerMark]
  have hU : (∑ p : P, z p)=((univ : Finset P).filter (fun p => X<2*p.val ∧ p.val<X)).card := by
    simp [z,shortUpperMark]
  rw [hV,hL,hU] at h
  exact h

/-- The actual finite population of lower-half high primes below X. -/
def lowerPrimeBand (X : ℕ) : Finset ℕ :=
  (range X).filter (fun p => High X p ∧ 2*p≤X)

/-- The actual finite population of short upper-half high primes. -/
def upperPrimeBand (X : ℕ) : Finset ℕ :=
  (range X).filter (fun p => High X p ∧ X<2*p)

/-- Prime-band cap independent of the number and magnitude of all long
labels, with no use of a prime counting asymptotic. -/
theorem full_label_prime_band_rank {X n g : ℕ} {P : Finset ℕ}
    [DecidableRel (labelGraph X n P).Adj]
    (hx : 1300≤X) (hn : 2*X*X≤n ∧ n≤4*X*X)
    (hP : ∀ p∈P, High X p) (hg : GirthTarget X g) :
    g*((labelGraph X n P).edgeSet.ncard+
      Nat.card (labelGraph X n P).ConnectedComponent-P.card)≤
      g*(lowerPrimeBand X).card+(upperPrimeBand X).card := by
  classical
  have hL : ((univ : Finset P).filter (fun p => 2*p.val≤X)).card≤(lowerPrimeBand X).card := by
    apply card_le_card_of_injOn (fun p : P => p.val)
    · intro p hp
      have hp' := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨mem_range.mpr (show p.val<X by omega),hP p.val p.property,hp'⟩
    · intro p _ q _ h
      exact Subtype.ext h
  have hU : ((univ : Finset P).filter (fun p => X<2*p.val ∧ p.val<X)).card≤(upperPrimeBand X).card := by
    apply card_le_card_of_injOn (fun p : P => p.val)
    · intro p hp
      have hp' := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨mem_range.mpr hp'.2,hP p.val p.property,hp'.1⟩
    · intro p _ q _ h
      exact Subtype.ext h
  exact (full_label_short_rank_bound hx hn hP hg).trans
    (Nat.add_le_add (Nat.mul_le_mul_left g hL) hU)

/-- The resulting rebate bound for any reachability-preserving spanning
forest of the full native graph, without deleting any represented vertex. -/
theorem full_label_prime_band_rebate {X n g : ℕ} {P : Finset ℕ}
    [DecidableRel (labelGraph X n P).Adj]
    (hx : 1300≤X) (hn : 2*X*X≤n ∧ n≤4*X*X)
    (hP : ∀ p∈P, High X p) (hg : GirthTarget X g)
    (F : SimpleGraph P) (_hF : F≤labelGraph X n P)
    (ha : F.IsAcyclic) (hreach : F.Reachable=(labelGraph X n P).Reachable) :
    g*((labelGraph X n P).edgeSet.ncard-F.edgeSet.ncard)≤
      g*(lowerPrimeBand X).card+(upperPrimeBand X).card := by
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
  exact full_label_prime_band_rank hx hn hP hg

/-- Long labels need not be isolated: the existing degree-three control
has a genuine long leaf, so zero degree would overstate the pruning. -/
theorem long_label_edge_control : High 1300 7717 ∧ 1300≤7717 ∧
    Edge 1300 3389063 7717 439 := by
  obtain ⟨_,_,_,_,_,hp,_,_,he,_,_⟩ := lower_half_degree_three_control
  obtain ⟨hne,a,ha,h₁,h₂⟩ := he
  exact ⟨hp,by decide,⟨hne.symm,a,ha,h₂,h₁⟩⟩

end Upper
end HighBlockerCycle

#print axioms HighBlockerCycle.Upper.no_two_long_hits
#print axioms HighBlockerCycle.Upper.no_two_long_neighbors
#print axioms HighBlockerCycle.Upper.full_label_long_degree_le_one
#print axioms HighBlockerCycle.Upper.short_component_charge
#print axioms HighBlockerCycle.Upper.short_rank_bound
#print axioms HighBlockerCycle.Upper.full_label_short_rank_bound
#print axioms HighBlockerCycle.Upper.full_label_prime_band_rank
#print axioms HighBlockerCycle.Upper.full_label_prime_band_rebate

#print axioms HighBlockerCycle.Upper.long_label_edge_control
