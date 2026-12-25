/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleFiveTokens
import TubeClosure
import GirthSevenParity

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cycle_len_ge_six_of_51 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=51) {a : V} (w : G.Walk a a) (hw : w.IsCycle) :
    6≤w.length := by
  by_contra! h
  have hmin := hw.three_le_length
  have he : w.length=3 ∨ w.length=4 ∨ w.length=5 := by omega
  rcases he with hlen | hlen | hlen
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
    have hball := cycle_4_ball_bound G hc v hv ha0 ha1 ha2 ha3
    have hcard := card_le_card (edge_subset_ball_four G hfar (v 0) (v 1) ha0)
    omega
  · let v : Fin 5 → V := fun i => w.getVert i.val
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
    exact T.no_five_cycle_51 hc hfar hm

theorem cycle_len_ge_seven_of_51 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=51) {a : V} (w : G.Walk a a) (hw : w.IsCycle) :
    7≤w.length := by
  have hg : GirthSix G := fun p hp=>cycle_len_ge_six_of_51 G hc hfar hm p hp
  by_contra! h
  have hlen : w.length=6 := by have hh:=hg w hw; omega
  let v : Fin 6→V := fun i=>w.getVert i.val
  have hv : Function.Injective v := by
    intro i j he
    apply Fin.ext
    exact hw.getVert_injOn' (by change i.val≤w.length-1; omega)
      (by change j.val≤w.length-1; omega) he
  have ha : ∀ i : Fin 6,G.Adj (v i) (v (i+1)) := by
    intro i
    fin_cases i
    · change G.Adj (w.getVert 0) (w.getVert 1)
      exact w.adj_getVert_succ (by omega : 0<w.length)
    · change G.Adj (w.getVert 1) (w.getVert 2)
      exact w.adj_getVert_succ (by omega : 1<w.length)
    · change G.Adj (w.getVert 2) (w.getVert 3)
      exact w.adj_getVert_succ (by omega : 2<w.length)
    · change G.Adj (w.getVert 3) (w.getVert 4)
      exact w.adj_getVert_succ (by omega : 3<w.length)
    · change G.Adj (w.getVert 4) (w.getVert 5)
      exact w.adj_getVert_succ (by omega : 4<w.length)
    · change G.Adj (w.getVert 5) (w.getVert 0)
      have ha : w.getVert 6=a := w.getVert_of_length_le (by omega)
      simpa only [ha,Walk.getVert_zero] using w.adj_getVert_succ (by omega : 5<w.length)
  exact no_six_cycle_51 (G:=G) hc hfar hg hm ⟨⟨v,hv⟩,ha⟩

/-- The 51-edge cubic obstruction cannot occur at any girth. -/
theorem cubic_fiftyone_impossible (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=51) : False := by
  exact no_girth_seven_51 G hc hfar (fun w hw=>cycle_len_ge_seven_of_51 G hc hfar hm w hw) hm

/-- Erdős #934 finite h₄(3): any subcubic graph with at least 49
edges contains two edges at distance at least four. This lowers
the earlier unconditional upper endpoint 52 to 49. -/
theorem far_edges_of_49 (hdeg : ∀ v,(G.neighborFinset v).card≤3)
    (hm : 49≤G.edgeFinset.card) : HasFarEdges G 4 := by
  by_contra hfar
  have hc : CubicOnSupport G := by
    intro x y hxy
    have hh := hdeg y
    by_contra hne
    have hlo : (G.neighborFinset y).card≤2 := by omega
    have hbad := edge_card_four_low_le G hdeg hfar x y hxy hlo
    omega
  have hcount := active_degree_sum G hc
  have hcap : G.edgeFinset.card≤51 := by
    by_contra! h
    exact hfar (far_edges_of_52 G hdeg (by omega))
  have he : G.edgeFinset.card=51 := by omega
  exact cubic_fiftyone_impossible G hc hfar he

#print axioms cycle_len_ge_six_of_51
#print axioms cycle_len_ge_seven_of_51
#print axioms cubic_fiftyone_impossible
#print axioms far_edges_of_49
end Erdos934Subcubic
