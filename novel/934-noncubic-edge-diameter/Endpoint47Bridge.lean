/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleFourTokens
import CycleFiveStarBad
import Witness

/-! Endpoint reduction for Erdős 934. The remaining finite exclusion is
an explicit premise, not an asserted SAT verdict. -/
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The sole possible size of an obstruction to the proposed 47 threshold. -/
theorem obstruction_shape_47 (hd : ∀ v, (G.neighborFinset v).card ≤ 3)
    (hm : 47 ≤ G.edgeFinset.card) (hf : ¬ HasFarEdges G 4) :
    CubicOnSupport G ∧ G.edgeFinset.card = 48 ∧ (active G).card = 32 := by
  have hc : CubicOnSupport G := by
    intro x y hxy
    have hy := hd y
    by_contra hne
    have hlo : (G.neighborFinset y).card ≤ 2 := by omega
    have hbad := edge_card_four_low_le G hd hf x y hxy hlo
    omega
  have hcap : G.edgeFinset.card ≤ 48 := by
    by_contra! hh
    exact hf (far_edges_of_49 G hd (by omega))
  have hcount := active_degree_sum G hc
  exact ⟨hc, by omega, by omega⟩

/-- All vertices on a walk starting at an active vertex are active. -/
theorem walk_mem_graph_support {u v : V} (p : G.Walk u v) (hu : u ∈ G.support) :
    ∀ x ∈ p.support, x ∈ G.support := by
  induction p with
  | nil =>
    intro x hx
    simp only [Walk.support_nil, List.mem_singleton] at hx
    subst x
    exact hu
  | cons h p ih =>
    intro x hx
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.mem_support_left
    · exact ih h.mem_support_right x hx

/-- Deleting isolated vertices preserves the actual extended endpoint distance,
not merely graph adjacency. -/
theorem support_edist_eq (u v : G.support) :
    (G.induce G.support).edist u v = G.edist u v := by
  apply le_antisymm
  · by_cases htop : G.edist (u : V) v = ⊤
    · rw [htop]
      exact le_top
    · obtain ⟨p,hp⟩ := G.exists_walk_of_edist_ne_top htop
      let q := p.induce G.support (walk_mem_graph_support G p u.property)
      have hq : q.length = p.length := Walk.length_induce _
      calc
        (G.induce G.support).edist u v ≤ (q.length : ℕ∞) := q.edist_le
        _ = G.edist u v := by rw [hq, hp]
  · exact (SimpleGraph.Embedding.induce (G := G) G.support).toHom.edist_le u v

/-- A no-far obstruction survives deletion of isolated vertices. -/
theorem support_no_far (hf : ¬ HasFarEdges G 4) :
    ¬ HasFarEdges (G.induce G.support) 4 := by
  rintro ⟨u,v,w,x,huv,hwx,hfar⟩
  apply hf
  refine ⟨u,v,w,x,huv,hwx,?_⟩
  intro a ha b hb
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · rw [← support_edist_eq G u w]; exact hfar u (by simp) w (by simp)
  · rw [← support_edist_eq G u x]; exact hfar u (by simp) x (by simp)
  · rw [← support_edist_eq G v w]; exact hfar v (by simp) w (by simp)
  · rw [← support_edist_eq G v x]; exact hfar v (by simp) x (by simp)

/-- The native active vertex count is exactly the support subtype cardinal. -/
theorem support_card_eq_active : Fintype.card G.support = (active G).card := by
  classical
  have he : G.support.toFinset = active G := by
    ext v
    simp only [Set.mem_toFinset, mem_support, active, mem_filter, mem_univ, true_and]
    rw [card_pos]
    exact ⟨fun ⟨w,hw⟩ => ⟨w,(G.mem_neighborFinset v w).mpr hw⟩,
      fun ⟨w,hw⟩ => ⟨w,(G.mem_neighborFinset v w).mp hw⟩⟩
  rw [← he, Set.toFinset_card]

/-- Reindexing preserves the native far-edge property. -/
theorem iso_far_iff {W : Type*} {H : SimpleGraph W} (e : G ≃g H) :
    HasFarEdges G 4 ↔ HasFarEdges H 4 := by
  constructor
  · rintro ⟨u,v,w,x,huv,hwx,hfar⟩
    refine ⟨e u,e v,e w,e x,e.map_adj_iff.mpr huv,e.map_adj_iff.mpr hwx,?_⟩
    intro a ha b hb
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      rw [e.edist_eq] <;> exact hfar _ (by simp) _ (by simp)
  · rintro ⟨u,v,w,x,huv,hwx,hfar⟩
    refine ⟨e.symm u,e.symm v,e.symm w,e.symm x,
      e.symm.map_adj_iff.mpr huv,e.symm.map_adj_iff.mpr hwx,?_⟩
    intro a ha b hb
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      rw [e.symm.edist_eq] <;> exact hfar _ (by simp) _ (by simp)

theorem cycle_len_ge_five_of_48 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) {a : V} (w : G.Walk a a) (hw : w.IsCycle) :
    5≤w.length := by
  by_contra! h
  have hmin := hw.three_le_length
  have he : w.length=3 ∨ w.length=4 := by omega
  rcases he with hlen | hlen
  · let v : Fin 3 → V := fun i => w.getVert i.val
    have hv : Function.Injective v := by
      intro i j he
      apply Fin.ext
      exact hw.getVert_injOn' (by change i.val≤w.length-1; omega)
        (by change j.val≤w.length-1; omega) he
    have ha0 : G.Adj (v 0) (v 1) := by
      change G.Adj (w.getVert 0) (w.getVert 1)
      exact w.adj_getVert_succ (by omega : 0<w.length)
    have ha1 : G.Adj (v 1) (v 2) := by
      change G.Adj (w.getVert 1) (w.getVert 2)
      exact w.adj_getVert_succ (by omega : 1<w.length)
    have ha2 : G.Adj (v 2) (v 0) := by
      change G.Adj (w.getVert 2) (w.getVert 0)
      have ha : w.getVert 3=a := w.getVert_of_length_le (by omega)
      simpa only [ha,Walk.getVert_zero] using w.adj_getVert_succ (by omega : 2<w.length)
    have hball := cycle_3_ball_bound G hc v hv ha0 ha1 ha2
    have hcard := card_le_card (edge_subset_ball_four G hfar (v 0) (v 1) ha0)
    omega
  · let v : Fin 4 → V := fun i => w.getVert i.val
    have hv : Function.Injective v := by
      intro i j he
      apply Fin.ext
      exact hw.getVert_injOn' (by change i.val≤w.length-1; omega)
        (by change j.val≤w.length-1; omega) he
    have ha0 : G.Adj (v 0) (v 1) := by
      change G.Adj (w.getVert 0) (w.getVert 1)
      exact w.adj_getVert_succ (by omega : 0<w.length)
    have ha1 : G.Adj (v 1) (v 2) := by
      change G.Adj (w.getVert 1) (w.getVert 2)
      exact w.adj_getVert_succ (by omega : 1<w.length)
    have ha2 : G.Adj (v 2) (v 3) := by
      change G.Adj (w.getVert 2) (w.getVert 3)
      exact w.adj_getVert_succ (by omega : 2<w.length)
    have ha3 : G.Adj (v 3) (v 0) := by
      change G.Adj (w.getVert 3) (w.getVert 0)
      have ha : w.getVert 4=a := w.getVert_of_length_le (by omega)
      simpa only [ha,Walk.getVert_zero] using w.adj_getVert_succ (by omega : 3<w.length)
    have ha : ∀ i : Fin 4,G.Adj (v i) (v (i+1)) := by
      intro i
      fin_cases i <;> assumption
    let C : Fin 4 ↪ V := ⟨v,hv⟩
    obtain ⟨T⟩ := cycle4_frame_exists G hc C ha
    exact T.no_four_cycle_48 hc hfar hm
theorem cycle_len_ge_six_of_48 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) {a : V} (w : G.Walk a a) (hw : w.IsCycle) :
    6≤w.length := by
  have hg : GirthFive G := fun p hp => cycle_len_ge_five_of_48 G hc hfar hm p hp
  by_contra! h
  have hlen : w.length=5 := by have hh := hg w hw; omega
  let v : Fin 5 → V := fun i => w.getVert i.val
  have hv : Function.Injective v := by
    intro i j he
    apply Fin.ext
    exact hw.getVert_injOn' (by change i.val≤w.length-1; omega)
      (by change j.val≤w.length-1; omega) he
  have ha0 : G.Adj (v 0) (v 1) := by
    change G.Adj (w.getVert 0) (w.getVert 1)
    exact w.adj_getVert_succ (by omega : 0<w.length)
  have ha1 : G.Adj (v 1) (v 2) := by
    change G.Adj (w.getVert 1) (w.getVert 2)
    exact w.adj_getVert_succ (by omega : 1<w.length)
  have ha2 : G.Adj (v 2) (v 3) := by
    change G.Adj (w.getVert 2) (w.getVert 3)
    exact w.adj_getVert_succ (by omega : 2<w.length)
  have ha3 : G.Adj (v 3) (v 4) := by
    change G.Adj (w.getVert 3) (w.getVert 4)
    exact w.adj_getVert_succ (by omega : 3<w.length)
  have ha4 : G.Adj (v 4) (v 0) := by
    change G.Adj (w.getVert 4) (w.getVert 0)
    have ha : w.getVert 5=a := w.getVert_of_length_le (by omega)
    simpa only [ha,Walk.getVert_zero] using w.adj_getVert_succ (by omega : 4<w.length)
  have ha : ∀ i : Fin 5,G.Adj (v i) (v (i+1)) := by
    intro i
    fin_cases i <;> assumption
  let C : Fin 5 ↪ V := ⟨v,hv⟩
  obtain ⟨T⟩ := cycle5_frame_exists G hc C ha
  exact T.no_five_cycle_48 hc hfar hm hg


/-- Pure finite search goal after the native structural cuts.
This is not a claim that any finite certificate has been checked. -/
def Fin32GirthSixGoal : Prop :=
  ∀ (H : SimpleGraph (Fin 32)) [DecidableRel H.Adj],
    (∀ v, (H.neighborFinset v).card = 3) →
    (∀ {a : Fin 32} (p : H.Walk a a), p.IsCycle → 6 ≤ p.length) →
    HasFarEdges H 4

/-- A cubic graph on 32 vertices has exactly 48 edges. -/
theorem cubic_fin32_edges (H : SimpleGraph (Fin 32)) [DecidableRel H.Adj]
    (hd : ∀ v, (H.neighborFinset v).card = 3) : H.edgeFinset.card = 48 := by
  have h := H.sum_degrees_eq_twice_card_edges
  have he : ∀ v, H.degree v = 3 := hd
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  omega

/-- The 47 upper endpoint follows from only the finite high-girth goal. -/
theorem far_edges_of_47_of_fin32 (hfinite : Fin32GirthSixGoal)
    (hd : ∀ v, (G.neighborFinset v).card ≤ 3) (hm : 47 ≤ G.edgeFinset.card) :
    HasFarEdges G 4 := by
  classical
  by_contra hf
  obtain ⟨hc,_,ha⟩ := obstruction_shape_47 G hd hm hf
  let e : Fin 32 ≃ G.support :=
    (Fintype.equivFinOfCardEq ((support_card_eq_active G).trans ha)).symm
  let H := (G.induce G.support).comap e
  let _ : DecidableRel H.Adj := Classical.decRel _
  let f : H ≃g G.induce G.support := SimpleGraph.Iso.comap e _
  have Hd : ∀ v, (H.neighborFinset v).card = 3 := by
    intro v
    change H.degree v = 3
    have he := Fintype.card_congr (f.mapNeighborSet v)
    rw [H.card_neighborSet_eq_degree, (G.induce G.support).card_neighborSet_eq_degree,
      G.degree_induce_support] at he
    have hmem : ∃ w : V, G.Adj (f v) w := (f v).property
    obtain ⟨w,hw⟩ := hmem
    exact he.trans (hc w (f v) hw.symm)
  have Hf : ¬ HasFarEdges H 4 :=
    fun hh => support_no_far G hf ((iso_far_iff H f).mp hh)
  have Hc : CubicOnSupport H := fun _ b _ => Hd b
  have Hm := cubic_fin32_edges H Hd
  exact Hf (hfinite H Hd (fun p hp => cycle_len_ge_six_of_48 H Hc Hf Hm p hp))

/-- Same threshold set as the FC definition at t=4, d=3, but in this
standalone research project (no import of the FC conjecture). -/
def Threshold934 (m : ℕ) : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
    (∀ v, (H.neighborSet v).ncard ≤ 3) →
    m ≤ H.edgeSet.ncard → HasFarEdges H 4

/-- The proposed numerical endpoint is logically equivalent to the remaining
finite high-girth problem. -/
theorem threshold_47_iff_fin32 : Threshold934 47 ↔ Fin32GirthSixGoal := by
  classical
  constructor
  · intro h H _ hd _
    apply h 32 H
    · intro v
      rw [H.ncard_neighborSet]; exact le_of_eq (hd v)
    · rw [← Set.fintypeCard_eq_ncard, H.card_edgeSet, cubic_fin32_edges H hd]
      decide
  · intro h n H hd hm
    apply far_edges_of_47_of_fin32 H h
    · intro v
      change H.degree v ≤ 3
      rw [← H.ncard_neighborSet]
      exact hd v
    · rw [← Set.fintypeCard_eq_ncard, H.card_edgeSet] at hm
      exact hm

/-- Every smaller threshold fails by the already verified 46-edge witness. -/
theorem threshold_lt_47_fails {m : ℕ} (hm : m < 47) : ¬ Threshold934 m := by
  intro h
  apply witness_no_far
  apply h 31 witnessGraph
  · intro v
    rw [witnessGraph.ncard_neighborSet]
    exact witness_degree v
  · rw [← Set.fintypeCard_eq_ncard, witnessGraph.card_edgeSet, witness_card]
    omega

/-- Exact endpoint conditional only on the finite high-girth exclusion. -/
theorem threshold_47_least (h : Fin32GirthSixGoal) :
    IsLeast {m : ℕ | Threshold934 m} 47 := by
  refine ⟨threshold_47_iff_fin32.mpr h, ?_⟩
  intro m hm
  by_contra! hlt
  exact threshold_lt_47_fails hlt hm

#print axioms obstruction_shape_47
#print axioms walk_mem_graph_support
#print axioms support_edist_eq
#print axioms support_no_far
#print axioms support_card_eq_active
#print axioms iso_far_iff
#print axioms cycle_len_ge_five_of_48
#print axioms cycle_len_ge_six_of_48
#print axioms cubic_fin32_edges
#print axioms far_edges_of_47_of_fin32
#print axioms threshold_47_iff_fin32
#print axioms threshold_lt_47_fails
#print axioms threshold_47_least
end Erdos934Subcubic
