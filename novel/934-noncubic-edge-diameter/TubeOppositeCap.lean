/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TubeLabelCounts

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace TubeFrame
variable (T : TubeFrame G)

/-- An opposite-label pair cannot touch a matched child of the
corresponding branches: doing so would create a triangle or a
five-cycle. -/
theorem opp_pair_avoids_match (hg : GirthSix G)
    {i j : Fin 6} {a b c d : Fin 2} {z : V}
    (hij : i≠j) (hz : z∈T.Zs)
    (hm : G.Adj (T.Y i a) (T.Y j b))
    (h1 : G.Adj (T.Y i c) z) (h2 : G.Adj (T.Y j d) z) : c≠a := by
  intro he
  subst c
  have hzY : ∀ i a,z≠T.Y i a := fun i a h=>(T.mem_Zs.mp hz).2.2 ⟨i,a,h⟩
  have hYY : T.Y i a≠T.Y j d := fun h=>by
    have hh : (i,a)=(j,d) := T.Yinj h
    exact hij (congrArg Prod.fst hh)
  let p := Walk.cons h1 (Walk.cons h2.symm Walk.nil)
  have hp : p.IsPath := by simp [p,Walk.isPath_def,(hzY i a).symm,hzY j d,hYY]
  by_cases hdb : d=b
  · subst d
    let q := Walk.cons hm Walk.nil
    have hq : q.IsPath := by simp [q,Walk.isPath_def,hm.ne]
    have hh := congrArg Walk.length (short_paths_unique_g6 G hg hp hq (by simp [p,q]))
    simp [p,q] at hh
  · have hbd : T.Y j b≠T.Y j d := fun h=>by
      have hh : (j,b)=(j,d) := T.Yinj h
      exact hdb (congrArg Prod.snd hh).symm
    let q := Walk.cons hm (Walk.cons (T.XY j b).symm (Walk.cons (T.XY j d) Walk.nil))
    have hq : q.IsPath := by simp [q,Walk.isPath_def,hm.ne,hYY,
      T.YXne i a j,T.YXne j b j,(T.YXne j d j).symm,hbd]
    have hh := congrArg Walk.length (short_paths_unique_g6 G hg hp hq (by simp [p,q]))
    simp [p,q] at hh

/-- A branch with a positive matching count can have at most one
opposite two-label vertex. -/
theorem opposite_count_cap (hg : GirthSix G) (i : Fin 6) :
    0<(T.AM i).card → (T.OppSet i).card≤1 := by
  intro hi
  obtain ⟨y,hy⟩ := card_pos.mp hi
  obtain ⟨a,rfl⟩ := T.mem_Branch.mp (mem_filter.mp hy).1
  obtain ⟨x,hx⟩ := card_pos.mp ((mem_filter.mp hy).2)
  obtain ⟨j,b,rfl⟩ := T.mem_Ys.mp (mem_inter.mp hx).2
  have hm := (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1
  have he := T.Opp i a j b hm
  subst j
  have hne : i≠i+3 := (by decide : ∀ i : Fin 6,i≠i+3) i
  have hattach : ∀ z∈T.OppSet i,G.Adj (T.Y i a.rev) z ∧ G.Adj (T.Y (i+3) b.rev) z := by
    intro z hz
    obtain ⟨hz0,hi,hj⟩ := mem_filter.mp hz
    have hz' := (mem_filter.mp hz0).1
    obtain ⟨c,hc⟩ := T.mem_labels.mp hi
    obtain ⟨d,hd⟩ := T.mem_labels.mp hj
    have hca := T.opp_pair_avoids_match hg hne hz' hm hc hd
    have hdb := T.opp_pair_avoids_match hg hne.symm hz' hm.symm hd hc
    have hc' := FinalTube.other_child a c hca
    have hd' := FinalTube.other_child b d hdb
    rw [hc'] at hc
    rw [hd'] at hd
    exact ⟨hc,hd⟩
  rw [card_le_one]
  intro z hz z' hz'
  obtain ⟨hza,hzb⟩ := hattach z hz
  obtain ⟨hz'a,hz'b⟩ := hattach z' hz'
  let p := Walk.cons hza (Walk.cons hzb.symm Walk.nil)
  let q := Walk.cons hz'a (Walk.cons hz'b.symm Walk.nil)
  have hYY : T.Y i a.rev≠T.Y (i+3) b.rev := fun h=>by
    have hh : (i,a.rev)=(i+3,b.rev) := T.Yinj h
    exact hne (congrArg Prod.fst hh)
  have hp : p.IsPath := by simp [p,Walk.isPath_def,hza.ne,hzb.ne.symm,hYY]
  have hq : q.IsPath := by simp [q,Walk.isPath_def,hz'a.ne,hz'b.ne.symm,hYY]
  exact congrArg (fun w : G.Walk (T.Y i a.rev) (T.Y (i+3) b.rev)=>w.getVert 1)
    (short_paths_unique_g6 G hg hp hq (by simp [p,q]))

end TubeFrame

#print axioms TubeFrame.opposite_count_cap
end Erdos934Subcubic
