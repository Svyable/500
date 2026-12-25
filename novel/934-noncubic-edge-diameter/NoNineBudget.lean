/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Direct cubic specialization of CCJK, arXiv:2103.11898v2, Theorem 10.
This is a weighted root-layer proof rather than extremal edge splitting.
-/
import NoNineLabels

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A compact weight dominating both first-neighbor multiplicity
and incoming-edge multiplicity. -/
noncomputable def nineWeight (r : V) (k : ℕ) (x : V) : ℕ :=
  max (labels G r x).card (parents G r x (k-1)).card
noncomputable def nineW (r : V) (k : ℕ) : ℕ :=
  ∑ x∈layer G r k,nineWeight G r k x
noncomputable def nineE (r : V) (k : ℕ) : ℕ :=
  ∑ x∈layer G r (k+1),(parents G r x k).card
noncomputable def nineQ (r : V) (k : ℕ) : ℕ :=
  ∑ x∈layer G r k,(parents G r x k).card

theorem nine_weight_pos {r x : V} {k : ℕ} (hk : 0<k) (hx : x∈layer G r k) :
    1≤nineWeight G r k x := by
  have hd := ((mem_layer G).mp hx).2
  have hl := card_pos.mpr (label_nonempty G (by omega : 0<G.dist r x))
  exact (by omega : 1≤(labels G r x).card).trans (le_max_left _ _)

theorem nine_weight_one (hf : ¬HasFarEdges G 4) {r x : V} (hr : r∈active G)
    (hx : x∈layer G r 1) : nineWeight G r 1 x=1 := by
  have hxd := ((mem_layer G).mp hx).2
  have hrx := G.dist_eq_one_iff_adj.mp hxd
  have hP : parents G r x 0={r} := by
    rw [parents,vertex_zero G hf hr]
    ext y
    simp only [mem_inter,mem_singleton,G.mem_neighborFinset]
    constructor
    · tauto
    · rintro rfl
      exact ⟨hrx.symm,rfl⟩
  have hL : (labels G r x).card≤1 := by
    rw [card_le_one]
    intro u hu v hv
    obtain ⟨hru,hud⟩ := (mem_labels G).mp hu
    obtain ⟨hrv,hvd⟩ := (mem_labels G).mp hv
    have hur := active_reachable_any G hf (adj_active G hru) ((mem_layer G).mp hx).1
    have hvr := active_reachable_any G hf (adj_active G hrv) ((mem_layer G).mp hx).1
    have he1 := hur.dist_eq_zero_iff.mp (by omega : G.dist u x=0)
    have he2 := hvr.dist_eq_zero_iff.mp (by omega : G.dist v x=0)
    exact he1.trans he2.symm
  unfold nineWeight
  rw [show 1-1=0 by decide,hP,card_singleton,max_eq_right hL]

theorem nine_W_one (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    {r : V} (hr : r∈active G) : nineW G r 1=3 := by
  have h : ∀ x∈layer G r 1,nineWeight G r 1 x=1 := fun x hx=>nine_weight_one G hf hr hx
  rw [nineW,sum_congr rfl h,sum_const,nsmul_eq_mul,mul_one,level_one G,active_degree G hc hr]
  rfl

theorem nine_labels_union {r x : V} {k : ℕ} (hk : 0<k) (hx : x∈layer G r (k+1)) :
    labels G r x=(parents G r x k).biUnion (labels G r) := by
  ext b
  have hdx := ((mem_layer G).mp hx).2
  constructor
  · intro hb
    obtain ⟨hrb,hb3⟩ := (mem_labels G).mp hb
    obtain ⟨y,hxy,hy⟩ := predecessor G (by omega : 0<G.dist b x)
    have h1 := hxy.diff_dist_adj (u:=r)
    have h2 := hrb.diff_dist_adj (u:=y)
    rw [hdx] at h1
    rw [G.dist_comm (u:=y) (v:=b),G.dist_comm (u:=y) (v:=r)] at h2
    have hyk : G.dist r y=k := by omega
    exact mem_biUnion.mpr ⟨y,(mem_parents G).mpr ⟨hxy,(mem_layer G).mpr
      ⟨adj_active G hxy,hyk⟩⟩,(mem_labels G).mpr ⟨hrb,by omega⟩⟩
  · intro hb
    obtain ⟨y,hy,hl⟩ := mem_biUnion.mp hb
    obtain ⟨hxy,hy⟩ := (mem_parents G).mp hy
    have hyk := ((mem_layer G).mp hy).2
    obtain ⟨hrb,hb2⟩ := (mem_labels G).mp hl
    have h1 := hxy.diff_dist_adj (u:=b)
    have h2 := hrb.diff_dist_adj (u:=x)
    rw [G.dist_comm (u:=x) (v:=r),G.dist_comm (u:=x) (v:=b),hdx] at h2
    exact (mem_labels G).mpr ⟨hrb,by omega⟩

theorem nine_weight_incoming {r x : V} {k : ℕ} (hk : 0<k)
    (hx : x∈layer G r (k+1)) :
    nineWeight G r (k+1) x≤∑ y∈parents G r x k,nineWeight G r k y := by
  have hL : (labels G r x).card≤∑ y∈parents G r x k,(labels G r y).card := by
    rw [nine_labels_union G hk hx]
    exact card_biUnion_le
  have h1 : (∑ y∈parents G r x k,(labels G r y).card)≤∑ y∈parents G r x k,nineWeight G r k y :=
    sum_le_sum fun y _=>le_max_left _ _
  have h2 : (∑ y∈parents G r x k,(1:ℕ))≤∑ y∈parents G r x k,nineWeight G r k y :=
    sum_le_sum fun y hy=>nine_weight_pos G hk ((mem_parents G).mp hy).2
  rw [sum_const,nsmul_eq_mul,mul_one] at h2
  unfold nineWeight
  rw [show k+1-1=k by omega]
  exact max_le (hL.trans h1) h2

theorem nine_weight_step (hc : CubicOnSupport G) {r : V} {k : ℕ} (hk : 0<k) :
    nineW G r (k+1)+nineQ G r k≤2*nineW G r k := by
  classical
  have hincoming : nineW G r (k+1)≤∑ x∈layer G r (k+1),
      ∑ y∈parents G r x k,nineWeight G r k y :=
    sum_le_sum fun x hx=>nine_weight_incoming G hk hx
  have hInc := weighted_incidence G (layer G r (k+1)) (layer G r k) (nineWeight G r k)
  change (∑ x∈layer G r (k+1),∑ y∈parents G r x k,nineWeight G r k y)=
    ∑ y∈layer G r k,nineWeight G r k y*(parents G r y (k+1)).card at hInc
  rw [hInc] at hincoming
  have hpoint : ∀ x∈layer G r k,
      nineWeight G r k x*(parents G r x (k+1)).card+(parents G r x k).card≤2*nineWeight G r k x := by
    intro x hx
    have hd := parent_card_partition G hc hk hx
    have hp : 0<(parents G r x (k-1)).card := by
      apply card_pos.mpr
      have hx' : x∈layer G r ((k-1)+1) := by rwa [show k-1+1=k by omega]
      exact parent_nonempty G hx'
    have hw := nine_weight_pos G hk hx
    have hle := Nat.mul_le_mul_right (parents G r x k).card hw
    calc
      _ ≤ nineWeight G r k x*(parents G r x (k+1)).card+
          nineWeight G r k x*(parents G r x k).card := by omega
      _ = nineWeight G r k x*((parents G r x (k+1)).card+(parents G r x k).card) := by rw [Nat.mul_add]
      _ ≤ nineWeight G r k x*2 := Nat.mul_le_mul_left _ (by omega)
      _ = 2*nineWeight G r k x := Nat.mul_comm _ _
  have hsum := sum_le_sum hpoint
  rw [sum_add_distrib,←mul_sum] at hsum
  change (∑ x∈layer G r k,nineWeight G r k x*(parents G r x (k+1)).card)+nineQ G r k≤2*nineW G r k at hsum
  omega

theorem nine_E_le_W (r : V) (k : ℕ) : nineE G r k≤nineW G r (k+1) := by
  unfold nineE nineW
  apply sum_le_sum
  intro x _
  unfold nineWeight
  rw [show k+1-1=k by omega]
  exact le_max_right _ _

theorem nine_E0 (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4) {r : V} (hr : r∈active G) :
    nineE G r 0=3 := by
  have h := nine_W_one G hc hf hr
  have hP : ∀ x∈layer G r 1,(parents G r x 0).card=1 := by
    intro x hx
    have hrx := G.dist_eq_one_iff_adj.mp ((mem_layer G).mp hx).2
    have he : parents G r x 0={r} := by
      rw [parents,vertex_zero G hf hr]
      ext y
      simp only [mem_inter,mem_singleton,G.mem_neighborFinset]
      constructor
      · tauto
      · rintro rfl
        exact ⟨hrx.symm,rfl⟩
    rw [he,card_singleton]
  rw [nineE,sum_congr rfl hP,sum_const,nsmul_eq_mul,mul_one,level_one G,active_degree G hc hr]
  rfl

theorem nine_layer_degree (hc : CubicOnSupport G) {r : V} {k : ℕ} (hk : 0<k) :
    nineE G r (k-1)+nineQ G r k+nineE G r k=3*(layer G r k).card := by
  have h : ∀ x∈layer G r k,(parents G r x (k-1)).card+(parents G r x k).card+
      (parents G r x (k+1)).card=3 := fun x hx=>parent_card_partition G hc hk hx
  have hs := sum_congr rfl h
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at hs
  have hInc := incidence_symm G (layer G r k) (layer G r (k+1))
  change (∑ x∈layer G r k,(parents G r x (k+1)).card)=nineE G r k at hInc
  rw [hInc] at hs
  have hprev : (∑ x∈layer G r k,(parents G r x (k-1)).card)=nineE G r (k-1) := by
    rw [nineE,show k-1+1=k by omega]
  rw [hprev] at hs
  change nineE G r (k-1)+nineQ G r k+nineE G r k=(layer G r k).card*3 at hs
  omega

theorem nine_layer_five_edges (hf : ¬HasFarEdges G 4) {r : V} (hr : r∈active G) :
    nineQ G r 5=0 ∧ nineE G r 5=0 := by
  have hn : layer G r 6=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := active_dist_le_five G hf hr ((mem_layer G).mp hx).1
    have hd := ((mem_layer G).mp hx).2
    omega
  have hQ : ∀ x∈layer G r 5,parents G r x 5=∅ := by
    intro x hx
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hxy,hy⟩ := (mem_parents G).mp hy
    exact no_five_five G hf hr hx hy hxy
  have hQ' : ∀ x∈layer G r 5,(parents G r x 5).card=0 := by
    intro x hx
    rw [hQ x hx,card_empty]
  constructor
  · rw [nineQ,sum_congr rfl hQ',sum_const_zero]
  · rw [nineE,show 5+1=6 by decide,hn,sum_empty]

/-- All edges paid at the fourth layer are covered by its weight:
if a vertex has an internal or outward edge, its label set is
the entire three-neighbor root; otherwise all incidences are incoming. -/
theorem nine_outer_budget (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (h9 : NoNineCycle G) {r : V} (hr : r∈active G) :
    nineE G r 3+nineQ G r 4+nineE G r 4≤nineW G r 4 := by
  have hpoint : ∀ x∈layer G r 4,(parents G r x 3).card+(parents G r x 4).card+
      (parents G r x 5).card≤nineWeight G r 4 x := by
    intro x hx
    have hd := parent_card_partition G hc (by decide : 0<4) hx
    change (parents G r x 3).card+(parents G r x 4).card+(parents G r x 5).card=3 at hd
    by_cases h : 0<(parents G r x 4).card+(parents G r x 5).card
    · have hs : G.neighborFinset r⊆labels G r x := by
        by_cases h4 : 0<(parents G r x 4).card
        · obtain ⟨y,hy⟩ := card_pos.mp h4
          obtain ⟨hxy,hy⟩ := (mem_parents G).mp hy
          exact four_edge_all_labels G hf h9 hx hy hxy
        · obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0<(parents G r x 5).card)
          obtain ⟨hxy,hy⟩ := (mem_parents G).mp hy
          exact four_five_all_labels G hf hx hy hxy
      have hL := card_le_card hs
      rw [active_degree G hc hr] at hL
      have hW : (labels G r x).card≤nineWeight G r 4 x := le_max_left _ _
      omega
    · have hW : (parents G r x 3).card≤nineWeight G r 4 x := le_max_right _ _
      omega
  have hs := sum_le_sum hpoint
  rw [sum_add_distrib,sum_add_distrib] at hs
  have hInc := incidence_symm G (layer G r 4) (layer G r 5)
  change (∑ x∈layer G r 4,(parents G r x 5).card)=nineE G r 4 at hInc
  rw [hInc] at hs
  exact hs

theorem nine_vertex_partition (hf : ¬HasFarEdges G 4) {r : V} (hr : r∈active G) :
    1+(layer G r 1).card+(layer G r 2).card+(layer G r 3).card+
      (layer G r 4).card+(layer G r 5).card=(active G).card := by
  let A := layer G r 0
  let B := layer G r 1
  let C := layer G r 2
  let D := layer G r 3
  let E := layer G r 4
  let F := layer G r 5
  have hu : A∪B∪C∪D∪E∪F=active G := by
    ext x
    constructor
    · simp only [A,B,C,D,E,F,mem_union,mem_layer]
      tauto
    · intro hx
      have hh := active_dist_le_five G hf hr hx
      have h : G.dist r x=0 ∨ G.dist r x=1 ∨ G.dist r x=2 ∨ G.dist r x=3 ∨
        G.dist r x=4 ∨ G.dist r x=5 := by omega
      simp only [A,B,C,D,E,F,mem_union,mem_layer]
      tauto
  have hab : Disjoint A B := layer_disjoint G r (by decide)
  have habc : Disjoint (A∪B) C := Finset.disjoint_union_left.mpr
    ⟨layer_disjoint G r (by decide),layer_disjoint G r (by decide)⟩
  have habcd : Disjoint (A∪B∪C) D := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨layer_disjoint G r (by decide),layer_disjoint G r (by decide)⟩,
      layer_disjoint G r (by decide)⟩
  have habcde : Disjoint (A∪B∪C∪D) E := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨layer_disjoint G r (by decide),layer_disjoint G r (by decide)⟩,
        layer_disjoint G r (by decide)⟩,layer_disjoint G r (by decide)⟩
  have habcdef : Disjoint (A∪B∪C∪D∪E) F := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨layer_disjoint G r (by decide),layer_disjoint G r (by decide)⟩,
          layer_disjoint G r (by decide)⟩,layer_disjoint G r (by decide)⟩,layer_disjoint G r (by decide)⟩
  have hh := congrArg Finset.card hu
  rw [card_union_of_disjoint habcdef,card_union_of_disjoint habcde,card_union_of_disjoint habcd,
    card_union_of_disjoint habc,card_union_of_disjoint hab] at hh
  have hA : A.card=1 := by
    change (layer G r 0).card=1
    rw [vertex_zero G hf hr,card_singleton]
  rw [hA] at hh
  exact hh

/-- Actual simple cubic graph C9-free edge bound, independent of
any girth assumption or finite search. Classical mathematical
content (CCJK22); direct root-weight Lean proof. -/
theorem cubic_no_nine_le45 (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (h9 : NoNineCycle G) : G.edgeFinset.card≤45 := by
  by_contra! hlarge
  have hcount := active_degree_sum G hc
  obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0<(active G).card)
  have hW1 := nine_W_one G hc hf hr
  have hW2 := nine_weight_step G hc (r:=r) (by decide : 0<1)
  have hW3 := nine_weight_step G hc (r:=r) (by decide : 0<2)
  have hW4 := nine_weight_step G hc (r:=r) (by decide : 0<3)
  have hE0 := nine_E0 G hc hf hr
  have hE1 := nine_E_le_W G r 1
  have hE2 := nine_E_le_W G r 2
  have hD1 := nine_layer_degree G hc (r:=r) (by decide : 0<1)
  have hD2 := nine_layer_degree G hc (r:=r) (by decide : 0<2)
  have hD3 := nine_layer_degree G hc (r:=r) (by decide : 0<3)
  have hD4 := nine_layer_degree G hc (r:=r) (by decide : 0<4)
  have hD5 := nine_layer_degree G hc (r:=r) (by decide : 0<5)
  have h5 := nine_layer_five_edges G hf hr
  have hout := nine_outer_budget G hc hf h9 hr
  have hpart := nine_vertex_partition G hf hr
  change nineW G r 2+nineQ G r 1≤2*nineW G r 1 at hW2
  change nineW G r 3+nineQ G r 2≤2*nineW G r 2 at hW3
  change nineW G r 4+nineQ G r 3≤2*nineW G r 3 at hW4
  change nineE G r 1≤nineW G r 2 at hE1
  change nineE G r 2≤nineW G r 3 at hE2
  change nineE G r 0+nineQ G r 1+nineE G r 1=3*(layer G r 1).card at hD1
  change nineE G r 1+nineQ G r 2+nineE G r 2=3*(layer G r 2).card at hD2
  change nineE G r 2+nineQ G r 3+nineE G r 3=3*(layer G r 3).card at hD3
  change nineE G r 3+nineQ G r 4+nineE G r 4=3*(layer G r 4).card at hD4
  change nineE G r 4+nineQ G r 5+nineE G r 5=3*(layer G r 5).card at hD5
  omega

#print axioms nine_labels_union
#print axioms nine_weight_incoming
#print axioms nine_weight_step
#print axioms nine_outer_budget
#print axioms nine_vertex_partition
#print axioms cubic_no_nine_le45
end Erdos934Subcubic
