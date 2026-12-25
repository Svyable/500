/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleDetour

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

namespace Cycle6
variable {G} (T : Cycle6 G)

theorem cyclicDist_bound {i j : Fin 6} (hne : i≠j) :
    1≤cyclicDist i j ∧ cyclicDist i j≤3 :=
  (by decide : ∀ i j : Fin 6,i≠j → 1≤cyclicDist i j ∧ cyclicDist i j≤3) i j hne

theorem cycle_prev (i : Fin 6) : G.Adj (T.emb (i-1)) (T.emb i) := by
  have h := (by decide : ∀ i : Fin 6,i-1+1=i) i
  simpa only [h] using T.adj (i-1)

/-- Distinct cycle vertices cannot be joined by an off-cycle chord. -/
theorem cycle_no_chord (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51) {i j : Fin 6}
    (h : G.Adj (T.emb i) (T.emb j)) : j=i-1 ∨ j=i+1 := by
  by_contra! hn
  have hij : i≠j := fun he=>h.ne (congrArg T.emb he)
  have hd := (by decide : ∀ i j : Fin 6,i≠j → j≠i-1 → j≠i+1 →
    2≤cyclicDist i j ∧ cyclicDist i j≤3) i j hij hn.1 hn.2
  let p := Walk.cons h Walk.nil
  have hp : p.IsPath := by simp [p,Walk.isPath_def,h.ne]
  exact T.no_external_detour hc hfar hg hm hij p hp (by simp [p]; omega)
    (by simp [p]; omega) (by intro k hk hkl; simp [p] at hkl; omega)

/-- Cycle-neighbor lists have exactly one off-cycle spoke. -/
theorem spoke_exists (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51) :
    ∃ X : Fin 6→V,
      (∀ i,G.Adj (T.emb i) (X i)) ∧
      (∀ i j,X i≠T.emb j) ∧
      (∀ i,G.neighborFinset (T.emb i)={T.emb (i-1),T.emb (i+1),X i}) := by
  have hchoose : ∀ i : Fin 6,∃ X : V,G.Adj (T.emb i) X ∧
      X≠T.emb (i-1) ∧ X≠T.emb (i+1) ∧
      G.neighborFinset (T.emb i)={T.emb (i-1),T.emb (i+1),X} := by
    intro i
    exact third_neighbor G hc (T.cycle_prev i) (T.adj i)
      (T.ne ((by decide : ∀ i : Fin 6,i-1≠i+1) i))
  choose X hX using hchoose
  refine ⟨X,fun i=>(hX i).1,?_,fun i=>(hX i).2.2.2⟩
  intro i j he
  have h : G.Adj (T.emb i) (T.emb j) := by rw [←he]; exact (hX i).1
  rcases T.cycle_no_chord hc hfar hg hm h with h|h
  · exact (hX i).2.1 (he.trans (congrArg T.emb h))
  · exact (hX i).2.2.1 (he.trans (congrArg T.emb h))

/-- The six off-cycle spokes are all distinct. -/
theorem spokes_injective (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51) (X : Fin 6→V)
    (hX : ∀ i,G.Adj (T.emb i) (X i)) (hOut : ∀ i j,X i≠T.emb j) :
    Function.Injective X := by
  intro i j he
  by_contra hne
  have h2 : G.Adj (X i) (T.emb j) := by rw [he]; exact (hX j).symm
  let p := Walk.cons (hX i) (Walk.cons h2 Walk.nil)
  have hp : p.IsPath := by simp [p,Walk.isPath_def,(hOut i i).symm,hOut i j,T.ne hne]
  have hd := cyclicDist_bound hne
  exact T.no_external_detour hc hfar hg hm hne p hp (by simp [p]; omega)
    (by simp [p]; omega) (by
      intro k hk hkl l
      have h : k=1 := by simp [p] at hkl; omega
      subst k
      simpa [p] using hOut i l)

/-- No edge joins two spokes. -/
theorem spokes_independent (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51) (X : Fin 6→V)
    (hX : ∀ i,G.Adj (T.emb i) (X i)) (hOut : ∀ i j,X i≠T.emb j)
    {i j : Fin 6} (h : G.Adj (X i) (X j)) : False := by
  have hne : i≠j := fun he=>h.ne (congrArg X he)
  let p := Walk.cons (hX i) (Walk.cons h (Walk.cons (hX j).symm Walk.nil))
  have hp : p.IsPath := by
    simp [p,Walk.isPath_def,(hOut i i).symm,(hOut j i).symm,T.ne hne,hOut i j,hOut j j,h.ne]
  have hd := cyclicDist_bound hne
  exact T.no_external_detour hc hfar hg hm hne p hp (by simp [p])
    (by simp [p]; omega) (by
      intro k hk hkl l
      have h : k=1 ∨ k=2 := by simp [p] at hkl; omega
      rcases h with rfl|rfl
      · simpa [p] using hOut i l
      · simpa [p] using hOut j l)

/-- The twelve second-generation vertices are actual neighbors, with
the six spokes saturated by one cycle vertex and two children. -/
theorem children_exists (hc : CubicOnSupport G) (X : Fin 6→V)
    (hX : ∀ i,G.Adj (T.emb i) (X i)) :
    ∃ Y : Fin 6→Fin 2→V,
      (∀ i a,G.Adj (X i) (Y i a)) ∧
      (∀ i a,Y i a≠T.emb i) ∧
      (∀ i,Y i 0≠Y i 1) ∧
      (∀ i,G.neighborFinset (X i)={T.emb i,Y i 0,Y i 1}) := by
  have hex : ∀ i,∃ y z : V,G.Adj (X i) y ∧ G.Adj (X i) z ∧
      y≠T.emb i ∧ z≠T.emb i ∧ y≠z ∧ G.neighborFinset (X i)={T.emb i,y,z} := by
    intro i
    let S := (G.neighborFinset (X i)).erase (T.emb i)
    have hmem : T.emb i∈G.neighborFinset (X i) := (G.mem_neighborFinset _ _).mpr (hX i).symm
    have hS : S.card=2 := by dsimp [S]; rw [card_erase_of_mem hmem,hc _ _ (hX i)]
    obtain ⟨a,b,hab,hS'⟩ := card_eq_two.mp hS
    have ha : a∈S := by rw [hS']; simp
    have hb : b∈S := by rw [hS']; simp
    obtain ⟨ha',ha⟩ := mem_erase.mp ha
    obtain ⟨hb',hb⟩ := mem_erase.mp hb
    obtain ⟨c,hc',hcne,hcne',he⟩ := third_neighbor G hc (hX i) ((G.mem_neighborFinset _ _).mp ha) ha'.symm
    have hcS : c∈S := mem_erase.mpr ⟨hcne,(G.mem_neighborFinset _ _).mpr hc'⟩
    rw [hS',mem_insert,mem_singleton] at hcS
    have he' : c=b := hcS.elim (fun h=>(hcne' h).elim) id
    exact ⟨a,b,(G.mem_neighborFinset _ _).mp ha,(G.mem_neighborFinset _ _).mp hb,
      ha',hb',hab,by rwa [he'] at he⟩
  choose y z h using hex
  let Y := fun i (a : Fin 2)=>if a=0 then y i else z i
  refine ⟨Y,?_,?_,?_,?_⟩
  · intro i a
    fin_cases a <;> simp [Y,(h i).1,(h i).2.1]
  · intro i a
    fin_cases a <;> simp [Y,(h i).2.2.1,(h i).2.2.2.1]
  · intro i; simpa [Y] using (h i).2.2.2.2.1
  · intro i; simpa [Y] using (h i).2.2.2.2.2

/-- Children neither meet the cycle nor coincide with a spoke. -/
theorem children_outside (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51)
    (X : Fin 6→V) (hX : ∀ i,G.Adj (T.emb i) (X i)) (hOut : ∀ i j,X i≠T.emb j)
    (Y : Fin 6→Fin 2→V) (hY : ∀ i a,G.Adj (X i) (Y i a))
    (hOwn : ∀ i a,Y i a≠T.emb i) :
    (∀ i a j,Y i a≠T.emb j) ∧ (∀ i a j,Y i a≠X j) := by
  constructor
  · intro i a j he
    have hne : i≠j := fun h=>hOwn i a (he.trans (congrArg T.emb h).symm)
    have h2 : G.Adj (X i) (T.emb j) := by rw [←he]; exact hY i a
    let p := Walk.cons (hX i) (Walk.cons h2 Walk.nil)
    have hp : p.IsPath := by simp [p,Walk.isPath_def,(hOut i i).symm,hOut i j,T.ne hne]
    have hd := cyclicDist_bound hne
    exact T.no_external_detour hc hfar hg hm hne p hp (by simp [p]; omega)
      (by simp [p]; omega) (by
        intro k hk hkl l
        have h : k=1 := by simp [p] at hkl; omega
        subst k
        simpa [p] using hOut i l)
  · intro i a j he
    have h := hY i a
    rw [he] at h
    exact T.spokes_independent hc hfar hg hm X hX hOut h

/-- The twelve children are genuinely distinct, not merely a list of
twelve slots. -/
theorem children_injective (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51)
    (X : Fin 6→V) (hX : ∀ i,G.Adj (T.emb i) (X i)) (hOut : ∀ i j,X i≠T.emb j)
    (Y : Fin 6→Fin 2→V) (hY : ∀ i a,G.Adj (X i) (Y i a))
    (hDiff : ∀ i,Y i 0≠Y i 1)
    (hYC : ∀ i a j,Y i a≠T.emb j) (hYX : ∀ i a j,Y i a≠X j) :
    Function.Injective (fun p : Fin 6×Fin 2=>Y p.1 p.2) := by
  intro p q h
  rcases p with ⟨i,a⟩
  rcases q with ⟨j,b⟩
  change Y i a=Y j b at h
  by_cases hij : i=j
  · subst j
    have hab : a=b := by fin_cases a <;> fin_cases b <;> simp_all [hDiff i,(hDiff i).symm]
    simp [hab]
  · have hXX : X i≠X j := fun he=>hij (T.spokes_injective hc hfar hg hm X hX hOut he)
    have hjY : G.Adj (X j) (Y i a) := by rw [h]; exact hY j b
    let p := Walk.cons (hX i) (Walk.cons (hY i a) (Walk.cons hjY.symm (Walk.cons (hX j).symm Walk.nil)))
    have hp : p.IsPath := by
      simp [p,Walk.isPath_def,(hOut i i).symm,(hOut j i).symm,T.ne hij,
        (hYC i a i).symm,hOut i j,hOut j j,(hYX i a i).symm,hYX i a j,hXX,hYC i a j]
    have hd := cyclicDist_bound hij
    exact (T.no_external_detour hc hfar hg hm hij p hp (by simp [p]; omega)
      (by simp [p]; omega) (by
        intro k hk hkl l
        have hh : k=1 ∨ k=2 ∨ k=3 := by simp [p] at hkl; omega
        rcases hh with rfl|rfl|rfl
        · simpa [p] using hOut i l
        · simpa [p] using hYC i a l
        · simpa [p] using hOut j l)).elim

/-- Child-to-child edges can only join opposite branches. -/
theorem children_opposite (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51)
    (X : Fin 6→V) (hX : ∀ i,G.Adj (T.emb i) (X i)) (hOut : ∀ i j,X i≠T.emb j)
    (Y : Fin 6→Fin 2→V) (hY : ∀ i a,G.Adj (X i) (Y i a))
    (hYC : ∀ i a j,Y i a≠T.emb j) (hYX : ∀ i a j,Y i a≠X j)
    {i j : Fin 6} {a b : Fin 2} (h : G.Adj (Y i a) (Y j b)) :
    j=i+3 := by
  by_cases hij : i=j
  · subst j
    let p := Walk.cons h Walk.nil
    let q := Walk.cons (hY i a).symm (Walk.cons (hY i b) Walk.nil)
    have hp : p.IsPath := by simp [p,Walk.isPath_def,h.ne]
    have hq : q.IsPath := by simp [q,Walk.isPath_def,hYX i a i,(hYX i b i).symm,h.ne]
    have he := congrArg Walk.length (short_paths_unique_g6 G hg hp hq (by simp [p,q]))
    simp [p,q] at he
  · by_contra hn
    have hd := (by decide : ∀ i j : Fin 6,i≠j → j≠i+3 → 1≤cyclicDist i j ∧ cyclicDist i j≤2) i j hij hn
    have hXX : X i≠X j := fun he=>hij (T.spokes_injective hc hfar hg hm X hX hOut he)
    let p := Walk.cons (hX i) (Walk.cons (hY i a)
      (Walk.cons h (Walk.cons (hY j b).symm (Walk.cons (hX j).symm Walk.nil))))
    have hp : p.IsPath := by
      simp [p,Walk.isPath_def,(hOut i i).symm,(hOut j i).symm,T.ne hij,
        (hYC i a i).symm,(hYC j b i).symm,hOut i j,hOut j j,hXX,
        (hYX i a i).symm,(hYX j b i).symm,hYX i a j,hYX j b j,hYC i a j,hYC j b j,h.ne]
    exact T.no_external_detour hc hfar hg hm hij p hp (by simp [p]; omega)
      (by simp [p]; omega) (by
        intro k hk hkl l
        have hh : k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by simp [p] at hkl; omega
        rcases hh with rfl|rfl|rfl|rfl
        · simpa [p] using hOut i l
        · simpa [p] using hYC i a l
        · simpa [p] using hYC j b l
        · simpa [p] using hOut j l)

/-- Each child has at most one child neighbor: two opposite children
share their spoke, immediately yielding a forbidden four-cycle. -/
theorem children_matching (hg : GirthSix G)
    (X : Fin 6→V) (Y : Fin 6→Fin 2→V)
    (hY : ∀ i a,G.Adj (X i) (Y i a))
    (hYX : ∀ i a j,Y i a≠X j)
    (hDiff : ∀ i,Y i 0≠Y i 1)
    (hOpp : ∀ i a j b,G.Adj (Y i a) (Y j b) → j=i+3)
    {i j k : Fin 6} {a b c : Fin 2}
    (h1 : G.Adj (Y i a) (Y j b)) (h2 : G.Adj (Y i a) (Y k c)) : j=k ∧ b=c := by
  have he : j=k := (hOpp i a j b h1).trans (hOpp i a k c h2).symm
  subst k
  refine ⟨rfl,?_⟩
  by_contra hbc
  let p := Walk.cons h1 (Walk.cons (hY j b).symm Walk.nil)
  let q := Walk.cons h2 (Walk.cons (hY j c).symm Walk.nil)
  have hp : p.IsPath := by simp [p,Walk.isPath_def,h1.ne,hYX i a j,hYX j b j]
  have hq : q.IsPath := by simp [q,Walk.isPath_def,h2.ne,hYX i a j,hYX j c j]
  have hh := congrArg (fun w : G.Walk (Y i a) (X j)=>w.getVert 1)
    (short_paths_unique_g6 G hg hp hq (by simp [p,q]))
  have hh' : Y j b=Y j c := hh
  fin_cases b <;> fin_cases c <;> simp_all [hDiff j,(hDiff j).symm]

/-- Two children of one branch cannot share any outside neighbor,
again by girth alone. -/
theorem outside_single_child (hg : GirthSix G)
    (X : Fin 6→V) (Y : Fin 6→Fin 2→V)
    (hY : ∀ i a,G.Adj (X i) (Y i a))
    (hYX : ∀ i a j,Y i a≠X j)
    (hDiff : ∀ i,Y i 0≠Y i 1) {z : V} (hz : ∀ i,z≠X i)
    {i : Fin 6} {a b : Fin 2}
    (ha : G.Adj z (Y i a)) (hb : G.Adj z (Y i b)) : a=b := by
  by_contra hne
  let p := Walk.cons ha (Walk.cons (hY i a).symm Walk.nil)
  let q := Walk.cons hb (Walk.cons (hY i b).symm Walk.nil)
  have hp : p.IsPath := by simp [p,Walk.isPath_def,ha.ne,hz i,hYX i a i]
  have hq : q.IsPath := by simp [q,Walk.isPath_def,hb.ne,hz i,hYX i b i]
  have hh := congrArg (fun w : G.Walk z (X i)=>w.getVert 1)
    (short_paths_unique_g6 G hg hp hq (by simp [p,q]))
  have hh' : Y i a=Y i b := hh
  fin_cases a <;> fin_cases b <;> simp_all [hDiff i,(hDiff i).symm]

/-- Outside branch labels cannot be adjacent on the cycle. -/
theorem outside_nonadjacent_labels (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51)
    (X : Fin 6→V) (hX : ∀ i,G.Adj (T.emb i) (X i)) (hOut : ∀ i j,X i≠T.emb j)
    (Y : Fin 6→Fin 2→V) (hY : ∀ i a,G.Adj (X i) (Y i a))
    (hYC : ∀ i a j,Y i a≠T.emb j) (hYX : ∀ i a j,Y i a≠X j)
    (hInj : Function.Injective (fun p : Fin 6×Fin 2=>Y p.1 p.2))
    {z : V} (hzC : ∀ i,z≠T.emb i) (hzX : ∀ i,z≠X i)
    (hzY : ∀ i a,z≠Y i a)
    {i j : Fin 6} {a b : Fin 2} (hij : i≠j)
    (ha : G.Adj z (Y i a)) (hb : G.Adj z (Y j b)) :
    2≤cyclicDist i j := by
  by_contra! hd
  have hXX : X i≠X j := fun he=>hij (T.spokes_injective hc hfar hg hm X hX hOut he)
  have hYY : Y i a≠Y j b := by
    intro he
    have hh : (i,a)=(j,b) := hInj he
    exact hij (congrArg Prod.fst hh)
  let p := Walk.cons (hX i) (Walk.cons (hY i a) (Walk.cons ha.symm
    (Walk.cons hb (Walk.cons (hY j b).symm (Walk.cons (hX j).symm Walk.nil)))))
  have hp : p.IsPath := by
    simp [p,Walk.isPath_def,(hOut i i).symm,(hOut j i).symm,T.ne hij,
      (hYC i a i).symm,(hYC j b i).symm,hOut i j,hOut j j,hXX,
      (hYX i a i).symm,(hYX j b i).symm,hYX i a j,hYX j b j,hYC i a j,hYC j b j,
      (hzC i).symm,hzC j,(hzX i).symm,hzX j,(hzY i a).symm,hzY j b,hYY]
  exact T.no_external_detour hc hfar hg hm hij p hp (by simp [p]; omega)
    (by simp [p]; omega) (by
      intro k hk hkl l
      have hh : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by simp [p] at hkl; omega
      rcases hh with rfl|rfl|rfl|rfl|rfl
      · simpa [p] using hOut i l
      · simpa [p] using hYC i a l
      · simpa [p] using hzC l
      · simpa [p] using hYC j b l
      · simpa [p] using hOut j l)

end Cycle6

#print axioms Cycle6.spoke_exists
#print axioms Cycle6.spokes_injective
#print axioms Cycle6.children_exists
#print axioms Cycle6.children_injective
#print axioms Cycle6.children_opposite
#print axioms Cycle6.children_matching
#print axioms Cycle6.outside_nonadjacent_labels
end Erdos934Subcubic
