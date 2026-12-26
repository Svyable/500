/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AdjacentRoot
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

structure Cycle9Frame where
  C : Fin 9 ↪ V
  adj : ∀ i : Fin 9,G.Adj (C i) (C (i+1))
  X : Fin 9→V
  CX : ∀ i,G.Adj (C i) (X i)
  nbr : ∀ i,G.neighborFinset (C i)={C (i-1),C (i+1),X i}

theorem cycle9_frame_exists (hc : CubicOnSupport G) (C : Fin 9 ↪ V)
    (ha : ∀ i : Fin 9,G.Adj (C i) (C (i+1))) : Nonempty (Cycle9Frame G) := by
  have h : ∀ i : Fin 9,∃ x,G.Adj (C i) x ∧
      G.neighborFinset (C i)={C (i-1),C (i+1),x} := by
    intro i
    have hp : G.Adj (C (i-1)) (C i) := by
      have he := (by decide : ∀ i : Fin 9,i-1+1=i) i
      simpa only [he] using ha (i-1)
    have hn : C (i-1)≠C (i+1) := fun he=>(by decide : ∀ i : Fin 9,i-1≠i+1) i (C.injective he)
    obtain ⟨x,hx,_,_,hn⟩ := third_neighbor G hc hp (ha i) hn
    exact ⟨x,hx,hn⟩
  choose X hX using h
  exact ⟨⟨C,ha,X,fun i=>(hX i).1,fun i=>(hX i).2⟩⟩

theorem cycle9_frame_of_walk (hc : CubicOnSupport G) {a : V} (p : G.Walk a a)
    (hp : p.IsCycle) (hlen : p.length=9) : Nonempty (Cycle9Frame G) := by
  let v : Fin 9→V := fun i=>p.getVert i.val
  have hv : Function.Injective v := by
    intro i j he
    apply Fin.ext
    exact hp.getVert_injOn' (by change i.val≤p.length-1; omega)
      (by change j.val≤p.length-1; omega) he
  have ha : ∀ i : Fin 9,G.Adj (v i) (v (i+1)) := by
    intro i
    fin_cases i
    · change G.Adj (p.getVert 0) (p.getVert 1)
      exact p.adj_getVert_succ (by omega : 0<p.length)
    · change G.Adj (p.getVert 1) (p.getVert 2)
      exact p.adj_getVert_succ (by omega : 1<p.length)
    · change G.Adj (p.getVert 2) (p.getVert 3)
      exact p.adj_getVert_succ (by omega : 2<p.length)
    · change G.Adj (p.getVert 3) (p.getVert 4)
      exact p.adj_getVert_succ (by omega : 3<p.length)
    · change G.Adj (p.getVert 4) (p.getVert 5)
      exact p.adj_getVert_succ (by omega : 4<p.length)
    · change G.Adj (p.getVert 5) (p.getVert 6)
      exact p.adj_getVert_succ (by omega : 5<p.length)
    · change G.Adj (p.getVert 6) (p.getVert 7)
      exact p.adj_getVert_succ (by omega : 6<p.length)
    · change G.Adj (p.getVert 7) (p.getVert 8)
      exact p.adj_getVert_succ (by omega : 7<p.length)
    · change G.Adj (p.getVert 8) (p.getVert 0)
      have he : p.getVert 9=a := p.getVert_of_length_le (by omega)
      simpa only [he,Walk.getVert_zero] using p.adj_getVert_succ (by omega : 8<p.length)
  exact cycle9_frame_exists G hc ⟨v,hv⟩ ha

namespace Cycle9Frame
variable {G} (T : Cycle9Frame G)

def cyclicDist9 (i j : Fin 9) : ℕ := min (j-i).val (i-j).val

theorem cyc_next (i : Fin 9) : G.Adj (T.C i) (T.C (i+1)) := T.adj i
theorem cyc_prev (i : Fin 9) : G.Adj (T.C i) (T.C (i-1)) := by
  have he := (by decide : ∀ i : Fin 9,i-1+1=i) i
  simpa only [he] using (T.adj (i-1)).symm

/-- The real short arc, with its first cycle neighbor recorded. -/
theorem short_arc {i j : Fin 9} (hne : i≠j) :
    ∃ p : G.Walk (T.C i) (T.C j),p.IsPath ∧ p.length=cyclicDist9 i j ∧
      (p.getVert 1=T.C (i-1) ∨ p.getVert 1=T.C (i+1)) := by
  have h := (by decide : ∀ i j : Fin 9,i≠j→
      j=i+1 ∨ j=i+2 ∨ j=i+3 ∨ j=i+4 ∨ j=i-1 ∨ j=i-2 ∨ j=i-3 ∨ j=i-4) i j hne
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h0 := T.cyc_next i
    have hn01 : T.C i≠T.C (i+1) := fun h=>
      (by decide : ∀ i : Fin 9,i≠i+1) i (T.C.injective h)
    let p : G.Walk (T.C i) (T.C (i+1)) := Walk.cons h0 (Walk.nil)
    have hp : p.IsPath := by simp [p,Walk.isPath_def,hn01]
    have hl : cyclicDist9 i (i+1)=1 := (by decide : ∀ i : Fin 9,cyclicDist9 i (i+1)=1) i
    exact ⟨p,hp,by simp [p,hl],Or.inr rfl⟩
  · have h0 := T.cyc_next i
    have h1 : G.Adj (T.C (i+1)) (T.C (i+2)) := by
      have he := (by decide : ∀ i : Fin 9,i+1+1=i+2) i
      simpa only [he] using T.cyc_next (i+1)
    have hn01 : T.C i≠T.C (i+1) := fun h=>
      (by decide : ∀ i : Fin 9,i≠i+1) i (T.C.injective h)
    have hn02 : T.C i≠T.C (i+2) := fun h=>
      (by decide : ∀ i : Fin 9,i≠i+2) i (T.C.injective h)
    have hn12 : T.C (i+1)≠T.C (i+2) := fun h=>
      (by decide : ∀ i : Fin 9,i+1≠i+2) i (T.C.injective h)
    let p : G.Walk (T.C i) (T.C (i+2)) := Walk.cons h0 (Walk.cons h1 (Walk.nil))
    have hp : p.IsPath := by simp [p,Walk.isPath_def,hn01,hn02,hn12]
    have hl : cyclicDist9 i (i+2)=2 := (by decide : ∀ i : Fin 9,cyclicDist9 i (i+2)=2) i
    exact ⟨p,hp,by simp [p,hl],Or.inr rfl⟩
  · have h0 := T.cyc_next i
    have h1 : G.Adj (T.C (i+1)) (T.C (i+2)) := by
      have he := (by decide : ∀ i : Fin 9,i+1+1=i+2) i
      simpa only [he] using T.cyc_next (i+1)
    have h2 : G.Adj (T.C (i+2)) (T.C (i+3)) := by
      have he := (by decide : ∀ i : Fin 9,i+2+1=i+3) i
      simpa only [he] using T.cyc_next (i+2)
    have hn01 : T.C i≠T.C (i+1) := fun h=>
      (by decide : ∀ i : Fin 9,i≠i+1) i (T.C.injective h)
    have hn02 : T.C i≠T.C (i+2) := fun h=>
      (by decide : ∀ i : Fin 9,i≠i+2) i (T.C.injective h)
    have hn03 : T.C i≠T.C (i+3) := fun h=>
      (by decide : ∀ i : Fin 9,i≠i+3) i (T.C.injective h)
    have hn12 : T.C (i+1)≠T.C (i+2) := fun h=>
      (by decide : ∀ i : Fin 9,i+1≠i+2) i (T.C.injective h)
    have hn13 : T.C (i+1)≠T.C (i+3) := fun h=>
      (by decide : ∀ i : Fin 9,i+1≠i+3) i (T.C.injective h)
    have hn23 : T.C (i+2)≠T.C (i+3) := fun h=>
      (by decide : ∀ i : Fin 9,i+2≠i+3) i (T.C.injective h)
    let p : G.Walk (T.C i) (T.C (i+3)) := Walk.cons h0 (Walk.cons h1 (Walk.cons h2 (Walk.nil)))
    have hp : p.IsPath := by simp [p,Walk.isPath_def,hn01,hn02,hn03,hn12,hn13,hn23]
    have hl : cyclicDist9 i (i+3)=3 := (by decide : ∀ i : Fin 9,cyclicDist9 i (i+3)=3) i
    exact ⟨p,hp,by simp [p,hl],Or.inr rfl⟩
  · have h0 := T.cyc_next i
    have h1 : G.Adj (T.C (i+1)) (T.C (i+2)) := by
      have he := (by decide : ∀ i : Fin 9,i+1+1=i+2) i
      simpa only [he] using T.cyc_next (i+1)
    have h2 : G.Adj (T.C (i+2)) (T.C (i+3)) := by
      have he := (by decide : ∀ i : Fin 9,i+2+1=i+3) i
      simpa only [he] using T.cyc_next (i+2)
    have h3 : G.Adj (T.C (i+3)) (T.C (i+4)) := by
      have he := (by decide : ∀ i : Fin 9,i+3+1=i+4) i
      simpa only [he] using T.cyc_next (i+3)
    have hn01 : T.C i≠T.C (i+1) := fun h=>
      (by decide : ∀ i : Fin 9,i≠i+1) i (T.C.injective h)
    have hn02 : T.C i≠T.C (i+2) := fun h=>
      (by decide : ∀ i : Fin 9,i≠i+2) i (T.C.injective h)
    have hn03 : T.C i≠T.C (i+3) := fun h=>
      (by decide : ∀ i : Fin 9,i≠i+3) i (T.C.injective h)
    have hn04 : T.C i≠T.C (i+4) := fun h=>
      (by decide : ∀ i : Fin 9,i≠i+4) i (T.C.injective h)
    have hn12 : T.C (i+1)≠T.C (i+2) := fun h=>
      (by decide : ∀ i : Fin 9,i+1≠i+2) i (T.C.injective h)
    have hn13 : T.C (i+1)≠T.C (i+3) := fun h=>
      (by decide : ∀ i : Fin 9,i+1≠i+3) i (T.C.injective h)
    have hn14 : T.C (i+1)≠T.C (i+4) := fun h=>
      (by decide : ∀ i : Fin 9,i+1≠i+4) i (T.C.injective h)
    have hn23 : T.C (i+2)≠T.C (i+3) := fun h=>
      (by decide : ∀ i : Fin 9,i+2≠i+3) i (T.C.injective h)
    have hn24 : T.C (i+2)≠T.C (i+4) := fun h=>
      (by decide : ∀ i : Fin 9,i+2≠i+4) i (T.C.injective h)
    have hn34 : T.C (i+3)≠T.C (i+4) := fun h=>
      (by decide : ∀ i : Fin 9,i+3≠i+4) i (T.C.injective h)
    let p : G.Walk (T.C i) (T.C (i+4)) := Walk.cons h0 (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.nil))))
    have hp : p.IsPath := by simp [p,Walk.isPath_def,hn01,hn02,hn03,hn04,hn12,hn13,hn14,hn23,hn24,hn34]
    have hl : cyclicDist9 i (i+4)=4 := (by decide : ∀ i : Fin 9,cyclicDist9 i (i+4)=4) i
    exact ⟨p,hp,by simp [p,hl],Or.inr rfl⟩
  · have h0 := T.cyc_prev i
    have hn01 : T.C i≠T.C (i-1) := fun h=>
      (by decide : ∀ i : Fin 9,i≠i-1) i (T.C.injective h)
    let p : G.Walk (T.C i) (T.C (i-1)) := Walk.cons h0 (Walk.nil)
    have hp : p.IsPath := by simp [p,Walk.isPath_def,hn01]
    have hl : cyclicDist9 i (i-1)=1 := (by decide : ∀ i : Fin 9,cyclicDist9 i (i-1)=1) i
    exact ⟨p,hp,by simp [p,hl],Or.inl rfl⟩
  · have h0 := T.cyc_prev i
    have h1 : G.Adj (T.C (i-1)) (T.C (i-2)) := by
      have he := (by decide : ∀ i : Fin 9,i-1-1=i-2) i
      simpa only [he] using T.cyc_prev (i-1)
    have hn01 : T.C i≠T.C (i-1) := fun h=>
      (by decide : ∀ i : Fin 9,i≠i-1) i (T.C.injective h)
    have hn02 : T.C i≠T.C (i-2) := fun h=>
      (by decide : ∀ i : Fin 9,i≠i-2) i (T.C.injective h)
    have hn12 : T.C (i-1)≠T.C (i-2) := fun h=>
      (by decide : ∀ i : Fin 9,i-1≠i-2) i (T.C.injective h)
    let p : G.Walk (T.C i) (T.C (i-2)) := Walk.cons h0 (Walk.cons h1 (Walk.nil))
    have hp : p.IsPath := by simp [p,Walk.isPath_def,hn01,hn02,hn12]
    have hl : cyclicDist9 i (i-2)=2 := (by decide : ∀ i : Fin 9,cyclicDist9 i (i-2)=2) i
    exact ⟨p,hp,by simp [p,hl],Or.inl rfl⟩
  · have h0 := T.cyc_prev i
    have h1 : G.Adj (T.C (i-1)) (T.C (i-2)) := by
      have he := (by decide : ∀ i : Fin 9,i-1-1=i-2) i
      simpa only [he] using T.cyc_prev (i-1)
    have h2 : G.Adj (T.C (i-2)) (T.C (i-3)) := by
      have he := (by decide : ∀ i : Fin 9,i-2-1=i-3) i
      simpa only [he] using T.cyc_prev (i-2)
    have hn01 : T.C i≠T.C (i-1) := fun h=>
      (by decide : ∀ i : Fin 9,i≠i-1) i (T.C.injective h)
    have hn02 : T.C i≠T.C (i-2) := fun h=>
      (by decide : ∀ i : Fin 9,i≠i-2) i (T.C.injective h)
    have hn03 : T.C i≠T.C (i-3) := fun h=>
      (by decide : ∀ i : Fin 9,i≠i-3) i (T.C.injective h)
    have hn12 : T.C (i-1)≠T.C (i-2) := fun h=>
      (by decide : ∀ i : Fin 9,i-1≠i-2) i (T.C.injective h)
    have hn13 : T.C (i-1)≠T.C (i-3) := fun h=>
      (by decide : ∀ i : Fin 9,i-1≠i-3) i (T.C.injective h)
    have hn23 : T.C (i-2)≠T.C (i-3) := fun h=>
      (by decide : ∀ i : Fin 9,i-2≠i-3) i (T.C.injective h)
    let p : G.Walk (T.C i) (T.C (i-3)) := Walk.cons h0 (Walk.cons h1 (Walk.cons h2 (Walk.nil)))
    have hp : p.IsPath := by simp [p,Walk.isPath_def,hn01,hn02,hn03,hn12,hn13,hn23]
    have hl : cyclicDist9 i (i-3)=3 := (by decide : ∀ i : Fin 9,cyclicDist9 i (i-3)=3) i
    exact ⟨p,hp,by simp [p,hl],Or.inl rfl⟩
  · have h0 := T.cyc_prev i
    have h1 : G.Adj (T.C (i-1)) (T.C (i-2)) := by
      have he := (by decide : ∀ i : Fin 9,i-1-1=i-2) i
      simpa only [he] using T.cyc_prev (i-1)
    have h2 : G.Adj (T.C (i-2)) (T.C (i-3)) := by
      have he := (by decide : ∀ i : Fin 9,i-2-1=i-3) i
      simpa only [he] using T.cyc_prev (i-2)
    have h3 : G.Adj (T.C (i-3)) (T.C (i-4)) := by
      have he := (by decide : ∀ i : Fin 9,i-3-1=i-4) i
      simpa only [he] using T.cyc_prev (i-3)
    have hn01 : T.C i≠T.C (i-1) := fun h=>
      (by decide : ∀ i : Fin 9,i≠i-1) i (T.C.injective h)
    have hn02 : T.C i≠T.C (i-2) := fun h=>
      (by decide : ∀ i : Fin 9,i≠i-2) i (T.C.injective h)
    have hn03 : T.C i≠T.C (i-3) := fun h=>
      (by decide : ∀ i : Fin 9,i≠i-3) i (T.C.injective h)
    have hn04 : T.C i≠T.C (i-4) := fun h=>
      (by decide : ∀ i : Fin 9,i≠i-4) i (T.C.injective h)
    have hn12 : T.C (i-1)≠T.C (i-2) := fun h=>
      (by decide : ∀ i : Fin 9,i-1≠i-2) i (T.C.injective h)
    have hn13 : T.C (i-1)≠T.C (i-3) := fun h=>
      (by decide : ∀ i : Fin 9,i-1≠i-3) i (T.C.injective h)
    have hn14 : T.C (i-1)≠T.C (i-4) := fun h=>
      (by decide : ∀ i : Fin 9,i-1≠i-4) i (T.C.injective h)
    have hn23 : T.C (i-2)≠T.C (i-3) := fun h=>
      (by decide : ∀ i : Fin 9,i-2≠i-3) i (T.C.injective h)
    have hn24 : T.C (i-2)≠T.C (i-4) := fun h=>
      (by decide : ∀ i : Fin 9,i-2≠i-4) i (T.C.injective h)
    have hn34 : T.C (i-3)≠T.C (i-4) := fun h=>
      (by decide : ∀ i : Fin 9,i-3≠i-4) i (T.C.injective h)
    let p : G.Walk (T.C i) (T.C (i-4)) := Walk.cons h0 (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.nil))))
    have hp : p.IsPath := by simp [p,Walk.isPath_def,hn01,hn02,hn03,hn04,hn12,hn13,hn14,hn23,hn24,hn34]
    have hl : cyclicDist9 i (i-4)=4 := (by decide : ∀ i : Fin 9,cyclicDist9 i (i-4)=4) i
    exact ⟨p,hp,by simp [p,hl],Or.inl rfl⟩

theorem spoke9_off_cycle (hc : CubicOnSupport G) (hg : GirthSix G) (i j : Fin 9) :
    T.X i≠T.C j := by
  intro he
  have hne : i≠j := by
    intro hij
    subst j
    exact (T.CX i).ne he.symm
  have hcur := hc _ _ (T.CX i).symm
  rw [T.nbr] at hcur
  have hnn : T.C (i-1)≠T.C (i+1) :=
    fun e=>(by decide : ∀ i : Fin 9,i-1≠i+1) i (T.C.injective e)
  have hprev : T.X i≠T.C (i-1) := by
    intro h
    simp [h,hnn,hnn.symm] at hcur
  have hnext : T.X i≠T.C (i+1) := by
    intro h
    simp [h,hnn] at hcur
  obtain ⟨p,hp,hpl,hfirst⟩ := T.short_arc hne
  have hcd : cyclicDist9 i j≤4 := (by decide : ∀ i j : Fin 9,cyclicDist9 i j≤4) i j
  have ha : G.Adj (T.C i) (T.C j) := he ▸ T.CX i
  let q := Walk.cons ha Walk.nil
  have hq : q.IsPath := by simp [q,Walk.isPath_def,ha.ne]
  have hlen : p.length+q.length≤5 := by change p.length+1≤5; omega
  have h := congrArg (fun w : G.Walk (T.C i) (T.C j)=>w.getVert 1)
    (short_paths_unique_g6 G hg hp hq hlen)
  change p.getVert 1=T.C j at h
  rcases hfirst with h'|h'
  · exact hprev (he.trans (h.symm.trans h'))
  · exact hnext (he.trans (h.symm.trans h'))

/-- Shared spokes can join only cyclic separation four. -/
theorem shared_spoke_distance_four (hc : CubicOnSupport G) (hg : GirthSix G)
    {i j : Fin 9} (hne : i≠j) (he : T.X i=T.X j) : cyclicDist9 i j=4 := by
  have hcd : cyclicDist9 i j≤4 := (by decide : ∀ i j : Fin 9,cyclicDist9 i j≤4) i j
  by_contra h
  obtain ⟨p,hp,hpl,hfirst⟩ := T.short_arc hne
  have hXj : G.Adj (T.X i) (T.C j) := by rw [he]; exact (T.CX j).symm
  let q := Walk.cons (T.CX i) (Walk.cons hXj Walk.nil)
  have hCne : T.C i≠T.C j := fun e=>hne (T.C.injective e)
  have hq : q.IsPath := by
    simp [q,Walk.isPath_def,(T.CX i).ne,hXj.ne,hCne]
  have hlen : p.length+q.length≤5 := by change p.length+2≤5; omega
  have hh := congrArg (fun w : G.Walk (T.C i) (T.C j)=>w.getVert 1)
    (short_paths_unique_g6 G hg hp hq hlen)
  change p.getVert 1=T.X i at hh
  rcases hfirst with h'|h'
  · exact T.spoke9_off_cycle hc hg i _ (hh.symm.trans h')
  · exact T.spoke9_off_cycle hc hg i _ (hh.symm.trans h')

theorem no_three_shared_spokes (hc : CubicOnSupport G) (hg : GirthSix G)
    {i j k : Fin 9} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (he1 : T.X i=T.X j) (he2 : T.X i=T.X k) : False := by
  have h1 := T.shared_spoke_distance_four hc hg hij he1
  have h2 := T.shared_spoke_distance_four hc hg hik he2
  have h3 := T.shared_spoke_distance_four hc hg hjk (he1.symm.trans he2)
  exact (by decide : ∀ i j k : Fin 9,cyclicDist9 i j=4→cyclicDist9 i k=4→cyclicDist9 j k=4→False)
    i j k h1 h2 h3

/-- Every direct spoke link has cyclic label separation at least three.
This holds for each pair of labels on its two actual endpoints. -/
theorem direct_spoke_distance (hc : CubicOnSupport G) (hg : GirthSix G)
    {i j : Fin 9} (hij : G.Adj (T.X i) (T.X j)) : 3≤cyclicDist9 i j := by
  have hne : i≠j := fun e=>hij.ne (congrArg T.X e)
  by_contra! h
  obtain ⟨p,hp,hpl,_⟩ := T.short_arc hne
  let q := Walk.cons (T.CX i) (Walk.cons hij (Walk.cons (T.CX j).symm Walk.nil))
  have hcne : T.C i≠T.C j := fun e=>hne (T.C.injective e)
  have hq : q.IsPath := by
    simp [q,Walk.isPath_def,(T.spoke9_off_cycle hc hg i i).symm,
      (T.spoke9_off_cycle hc hg j i).symm,hcne,hij.ne,T.spoke9_off_cycle hc hg i j,
      T.spoke9_off_cycle hc hg j j]
  have hlen : p.length+q.length≤5 := by change p.length+3≤5; omega
  have he := congrArg Walk.length (short_paths_unique_g6 G hg hp hq hlen)
  change p.length=3 at he
  omega

/-- The oriented index i represents the possible double spoke
{ i, i+4 }. This is the exact partition code, not a projection
which forgets the assignment of cycle labels to actual spokes. -/
def DoubleSet : Finset (Fin 9) := univ.filter fun i=>T.X i=T.X (i+4)
theorem mem_DoubleSet {i : Fin 9} : i∈T.DoubleSet ↔ T.X i=T.X (i+4) := by
  simp [DoubleSet]

def Sparse9 (D : Finset (Fin 9)) : Prop :=
  ∀ i∈D,i+4∉D ∧ i-4∉D
instance (D : Finset (Fin 9)) : Decidable (Sparse9 D) := by unfold Sparse9; infer_instance

theorem doubleSet_sparse (hc : CubicOnSupport G) (hg : GirthSix G) : Sparse9 T.DoubleSet := by
  intro i hi
  have hi' := T.mem_DoubleSet.mp hi
  constructor
  · intro h
    have h' := T.mem_DoubleSet.mp h
    have h1 := (by decide : ∀ i : Fin 9,i≠i+4) i
    have h2 := (by decide : ∀ i : Fin 9,i≠i+4+4) i
    have h3 := (by decide : ∀ i : Fin 9,i+4≠i+4+4) i
    exact T.no_three_shared_spokes hc hg h1 h2 h3 hi' (hi'.trans h')
  · intro h
    have h' := T.mem_DoubleSet.mp h
    have he := (by decide : ∀ i : Fin 9,i-4+4=i) i
    rw [he] at h'
    exact T.no_three_shared_spokes hc hg
      ((by decide : ∀ i : Fin 9,i≠i+4) i)
      ((by decide : ∀ i : Fin 9,i≠i-4) i)
      ((by decide : ∀ i : Fin 9,i+4≠i-4) i) hi' h'.symm

/-- Exact reverse lift: the double set recovers every shared-spoke
fiber, including all singleton fibers. -/
theorem shared_spoke_iff (hc : CubicOnSupport G) (hg : GirthSix G) {i j : Fin 9} :
    T.X i=T.X j ↔ i=j ∨ (j=i+4 ∧ i∈T.DoubleSet) ∨ (i=j+4 ∧ j∈T.DoubleSet) := by
  constructor
  · intro he
    by_cases h : i=j
    · exact Or.inl h
    · have hdist := T.shared_spoke_distance_four hc hg h he
      have h' := (by decide : ∀ i j : Fin 9,cyclicDist9 i j=4→j=i+4 ∨ i=j+4) i j hdist
      rcases h' with h'|h'
      · exact Or.inr (Or.inl ⟨h',T.mem_DoubleSet.mpr (by rwa [←h'])⟩)
      · exact Or.inr (Or.inr ⟨h',T.mem_DoubleSet.mpr (by rw [←h']; exact he.symm)⟩)
  · rintro (rfl|⟨rfl,h⟩|⟨rfl,h⟩)
    · rfl
    · exact T.mem_DoubleSet.mp h
    · exact (T.mem_DoubleSet.mp h).symm

def mask9 (D : Finset (Fin 9)) : ℕ := ∑ i∈D,2^i.val
def reps9 : Finset ℕ := {0,1,3,5,7,9,11,15,73}
def dihedral9 (r : Fin 9) (b : Bool) (i : Fin 9) : Fin 9 :=
  if b then r-i else r+i

theorem sparse9_count :
    ((univ : Finset (Finset (Fin 9))).filter Sparse9).card=76 := by decide +kernel
theorem dihedral9_canonical :
    ∀ D : Finset (Fin 9),Sparse9 D→∃ r : Fin 9,∃ b : Bool,
      mask9 (D.image (dihedral9 r b))∈reps9 := by decide +kernel

/-- Actual root rotation and reflection of coordinate names. -/
def rotate9 (r : Fin 9) : Cycle9Frame G where
  C := ⟨fun i=>T.C (i+r),fun _ _ h=>add_right_cancel (T.C.injective h)⟩
  adj := fun i=>by
    have h := (by decide : ∀ i r : Fin 9,i+1+r=i+r+1) i r
    change G.Adj (T.C (i+r)) (T.C (i+1+r))
    rw [h]
    exact T.adj _
  X := fun i=>T.X (i+r)
  CX := fun i=>T.CX (i+r)
  nbr := fun i=>by
    have h1 := (by decide : ∀ i r : Fin 9,i-1+r=i+r-1) i r
    have h2 := (by decide : ∀ i r : Fin 9,i+1+r=i+r+1) i r
    change G.neighborFinset (T.C (i+r))={T.C (i-1+r),T.C (i+1+r),T.X (i+r)}
    rw [h1,h2]
    exact T.nbr _

def reflect9 (r : Fin 9) : Cycle9Frame G where
  C := ⟨fun i=>T.C (r-i),fun i j h=>
    (by decide : ∀ r i j : Fin 9,r-i=r-j→i=j) r i j (T.C.injective h)⟩
  adj := fun i=>by
    have h := (by decide : ∀ r i : Fin 9,r-(i+1)=r-i-1) r i
    change G.Adj (T.C (r-i)) (T.C (r-(i+1)))
    rw [h]
    exact T.cyc_prev _
  X := fun i=>T.X (r-i)
  CX := fun i=>T.CX (r-i)
  nbr := fun i=>by
    have h1 := (by decide : ∀ r i : Fin 9,r-(i-1)=r-i+1) r i
    have h2 := (by decide : ∀ r i : Fin 9,r-(i+1)=r-i-1) r i
    change G.neighborFinset (T.C (r-i))={T.C (r-(i-1)),T.C (r-(i+1)),T.X (r-i)}
    rw [h1,h2,T.nbr]
    ext z
    simp only [mem_insert,mem_singleton]
    tauto

theorem rotate9_double (r : Fin 9) :
    (T.rotate9 r).DoubleSet=T.DoubleSet.image (dihedral9 (-r) false) := by
  ext i
  rw [mem_DoubleSet,mem_image]
  change T.X (i+r)=T.X (i+4+r) ↔ ∃ j∈T.DoubleSet, -r+j=i
  have he := (by decide : ∀ i r : Fin 9,i+4+r=i+r+4) i r
  rw [he]
  constructor
  · intro h
    exact ⟨i+r,T.mem_DoubleSet.mpr h,(by decide : ∀ i r : Fin 9,-r+(i+r)=i) i r⟩
  · rintro ⟨j,hj,h⟩
    have hj' := (by decide : ∀ r i j : Fin 9,-r+j=i→j=i+r) r i j h
    subst j
    exact T.mem_DoubleSet.mp hj

theorem reflect9_double (r : Fin 9) :
    (T.reflect9 r).DoubleSet=T.DoubleSet.image (dihedral9 (r-4) true) := by
  ext i
  rw [mem_DoubleSet,mem_image]
  change T.X (r-i)=T.X (r-(i+4)) ↔ ∃ j∈T.DoubleSet, r-4-j=i
  have he := (by decide : ∀ i r : Fin 9,r-(i+4)+4=r-i) i r
  constructor
  · intro h
    exact ⟨r-(i+4),T.mem_DoubleSet.mpr (by rw [he]; exact h.symm),
      (by decide : ∀ i r : Fin 9,r-4-(r-(i+4))=i) i r⟩
  · rintro ⟨j,hj,h⟩
    have hj' := (by decide : ∀ r i j : Fin 9,r-4-j=i→j=r-(i+4)) r i j h
    subst j
    have hh := T.mem_DoubleSet.mp hj
    rw [he] at hh
    exact hh.symm

/-- Actual C9 geometry can always be rerooted to one of exactly
nine canonical spoke-partition codes. -/
theorem canonical_spoke_frame (T : Cycle9Frame G) (hc : CubicOnSupport G) (hg : GirthSix G) :
    ∃ T' : Cycle9Frame G,mask9 T'.DoubleSet∈reps9 := by
  obtain ⟨r,b,h⟩ := dihedral9_canonical T.DoubleSet (T.doubleSet_sparse hc hg)
  cases b
  · refine ⟨T.rotate9 (-r),?_⟩
    rw [T.rotate9_double,(by decide : ∀ r : Fin 9,-(-r)=r) r]
    exact h
  · refine ⟨T.reflect9 (r+4),?_⟩
    rw [T.reflect9_double,(by decide : ∀ r : Fin 9,r+4-4=r) r]
    exact h


/-- A concrete inverse for the spoke partition: take the smaller
cycle index of a double pair, or the singleton index. -/
def spokeRep9 (D : Finset (Fin 9)) (i : Fin 9) : Fin 9 :=
  if i∈D then min i (i+4) else if i-4∈D then min i (i-4) else i
def spokeReps9 (D : Finset (Fin 9)) : Finset (Fin 9) :=
  univ.filter fun i=>spokeRep9 D i=i

theorem spokeRep9_fiber :
    ∀ D : Finset (Fin 9),Sparse9 D→∀ i j : Fin 9,
      spokeRep9 D i=spokeRep9 D j ↔
        i=j ∨ (j=i+4 ∧ i∈D) ∨ (i=j+4 ∧ j∈D) := by decide +kernel
theorem spokeRep9_idem :
    ∀ D : Finset (Fin 9),Sparse9 D→∀ i : Fin 9,
      spokeRep9 D (spokeRep9 D i)=spokeRep9 D i := by decide +kernel
theorem spokeReps9_card :
    ∀ D : Finset (Fin 9),Sparse9 D→(spokeReps9 D).card+D.card=9 := by decide +kernel

theorem actual_spoke_rep (hc : CubicOnSupport G) (hg : GirthSix G) (i : Fin 9) :
    T.X (spokeRep9 T.DoubleSet i)=T.X i := by
  have hs := T.doubleSet_sparse hc hg
  have he := spokeRep9_idem T.DoubleSet hs i
  exact (T.shared_spoke_iff hc hg).mpr ((spokeRep9_fiber T.DoubleSet hs _ _).mp he)

theorem actual_spoke_reps_inj (hc : CubicOnSupport G) (hg : GirthSix G) :
    Set.InjOn T.X (spokeReps9 T.DoubleSet : Set (Fin 9)) := by
  intro i hi j hj he
  have hs := T.doubleSet_sparse hc hg
  have hi' : spokeRep9 T.DoubleSet i=i := (mem_filter.mp hi).2
  have hj' : spokeRep9 T.DoubleSet j=j := (mem_filter.mp hj).2
  have h := (spokeRep9_fiber T.DoubleSet hs i j).mpr ((T.shared_spoke_iff hc hg).mp he)
  rwa [hi',hj'] at h

theorem actual_spoke_reps_image (hc : CubicOnSupport G) (hg : GirthSix G) :
    (spokeReps9 T.DoubleSet).image T.X=(univ : Finset (Fin 9)).image T.X := by
  classical
  ext x
  rw [mem_image,mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact ⟨i,mem_univ _,rfl⟩
  · rintro ⟨i,_,rfl⟩
    have h : spokeRep9 T.DoubleSet i∈spokeReps9 T.DoubleSet :=
      mem_filter.mpr ⟨mem_univ _,spokeRep9_idem _ (T.doubleSet_sparse hc hg) i⟩
    exact ⟨_,h,T.actual_spoke_rep hc hg i⟩

theorem actual_spoke_count (hc : CubicOnSupport G) (hg : GirthSix G) :
    ((univ : Finset (Fin 9)).image T.X).card+T.DoubleSet.card=9 := by
  rw [←T.actual_spoke_reps_image hc hg,card_image_iff.mpr (T.actual_spoke_reps_inj hc hg)]
  exact spokeReps9_card _ (T.doubleSet_sparse hc hg)


end Cycle9Frame

#print axioms cycle9_frame_of_walk
#print axioms Cycle9Frame.short_arc
#print axioms Cycle9Frame.spoke9_off_cycle
#print axioms Cycle9Frame.shared_spoke_distance_four
#print axioms Cycle9Frame.no_three_shared_spokes
#print axioms Cycle9Frame.direct_spoke_distance
#print axioms Cycle9Frame.shared_spoke_iff
#print axioms Cycle9Frame.sparse9_count
#print axioms Cycle9Frame.canonical_spoke_frame
#print axioms Cycle9Frame.spokeRep9_fiber
#print axioms Cycle9Frame.actual_spoke_count
end Erdos934Subcubic
