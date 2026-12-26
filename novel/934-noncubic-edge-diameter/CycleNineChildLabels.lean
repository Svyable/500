/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Actual spoke-incidence labels used by the C9 extension search.
-/
import CycleNineFrame
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
variable (T : Cycle9Frame G)

def childLabels9 (y : V) : Finset (Fin 9) :=
  (spokeReps9 T.DoubleSet).filter fun r=>G.Adj (T.X r) y

theorem childLabels9_card (hc : CubicOnSupport G) (hg : GirthSix G)
    (y : V) : (T.childLabels9 y).card≤3 := by
  classical
  by_cases h : (T.childLabels9 y).Nonempty
  · obtain ⟨r,hr⟩ := h
    have he := (mem_filter.mp hr).2
    have hcard : ((T.childLabels9 y).image T.X).card=(T.childLabels9 y).card := by
      apply card_image_iff.mpr
      intro i hi j hj hij
      exact T.actual_spoke_reps_inj hc hg (mem_filter.mp hi).1 (mem_filter.mp hj).1 hij
    have hsub : (T.childLabels9 y).image T.X⊆G.neighborFinset y := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hi).2.symm
    have hb := card_le_card hsub
    rw [hcard,hc _ _ he] at hb
    exact hb
  · have he : T.childLabels9 y=∅ := not_nonempty_iff_eq_empty.mp h
    simp [he]

/-- A two-spoke label cannot repeat on two distinct actual children:
otherwise two distinct length-two paths join the same endpoints. -/
theorem childLabels9_pair_unique (hc : CubicOnSupport G) (hg : GirthSix G)
    {y z : V} {r s : Fin 9} (hrs : r≠s)
    (hyr : r∈T.childLabels9 y) (hys : s∈T.childLabels9 y)
    (hzr : r∈T.childLabels9 z) (hzs : s∈T.childLabels9 z) : y=z := by
  have hr := (mem_filter.mp hyr).2
  have hs := (mem_filter.mp hys).2
  have hr' := (mem_filter.mp hzr).2
  have hs' := (mem_filter.mp hzs).2
  have hne : T.X r≠T.X s := by
    intro he
    exact hrs (T.actual_spoke_reps_inj hc hg (mem_filter.mp hyr).1 (mem_filter.mp hys).1 he)
  let p : G.Walk (T.X r) (T.X s) := .cons hr (.cons hs.symm .nil)
  let q : G.Walk (T.X r) (T.X s) := .cons hr' (.cons hs'.symm .nil)
  have hp : p.IsPath := by simp [p,Walk.isPath_def,hr.ne,hs.ne.symm,hne]
  have hq : q.IsPath := by simp [q,Walk.isPath_def,hr'.ne,hs'.ne.symm,hne]
  have he := short_paths_unique_g6 G hg hp hq (by change 2+2≤5; decide)
  have hsup := congrArg Walk.support he
  simpa [p,q] using hsup


/-- The actual core (cycle plus all spoke vertices; repeated spokes
are collapsed as Finset elements). -/
def CX9 : Finset V := (univ.image T.C)∪(univ.image T.X)

theorem C_mem_CX9 (i : Fin 9) : T.C i∈T.CX9 :=
  mem_union.mpr (Or.inl (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
theorem X_mem_CX9 (i : Fin 9) : T.X i∈T.CX9 :=
  mem_union.mpr (Or.inr (mem_image.mpr ⟨i,mem_univ _,rfl⟩))

theorem C9_next {i : Fin 9} {y : V} (h : G.Adj (T.C i) y) :
    y=T.C (i-1) ∨ y=T.C (i+1) ∨ y=T.X i := by
  have he := (G.mem_neighborFinset _ _).mpr h
  rwa [T.nbr,mem_insert,mem_insert,mem_singleton] at he

theorem C9_step_core {i : Fin 9} {y : V} (h : G.Adj (T.C i) y) : y∈T.CX9 := by
  rcases T.C9_next h with rfl|rfl|rfl
  · exact T.C_mem_CX9 _
  · exact T.C_mem_CX9 _
  · exact T.X_mem_CX9 _

theorem core_adj_outside9 {x y : V}
    (hx : x∈T.CX9) (hy : y∉T.CX9) (he : G.Adj x y) :
    ∃ j : Fin 9, x=T.X j := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (hy (T.C9_step_core he)).elim
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨i,rfl⟩

def CoreNear9 (a b : V) : Prop :=
  ∃ w : G.Walk a b,w.length<4 ∧ ∀ z∈w.support,z∈T.CX9

/-- Every short core-to-cycle walk either already lives in
the core or uses one new common child between two spokes.
This is the demand-mask pruning rule of the finite search. -/
theorem walk9_core_or_child {i : Fin 9} {a : V} (ha : a∈T.CX9)
    (w : G.Walk (T.C i) a) (hw : w.length<4) :
    T.CoreNear9 (T.C i) a ∨
      ∃ y j,y∉T.CX9 ∧ a=T.X j ∧ G.Adj (T.X i) y ∧ G.Adj y (T.X j) := by
  cases w with
  | nil =>
    refine Or.inl ⟨.nil,by simp,?_⟩
    intro z hz
    have he : z=T.C i := by simpa using hz
    subst z
    exact T.C_mem_CX9 _
  | @cons _ x a e p =>
    have hx := T.C9_step_core e
    simp only [Walk.length_cons] at hw
    cases p with
    | nil =>
      refine Or.inl ⟨.cons e .nil,by simp,?_⟩
      simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false]
      intro z hz
      rcases hz with rfl|rfl
      · exact T.C_mem_CX9 _
      · exact ha
    | @cons _ y a f q =>
      simp only [Walk.length_cons] at hw
      cases q with
      | nil =>
        refine Or.inl ⟨.cons e (.cons f .nil),by simp,?_⟩
        simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false]
        intro z hz
        rcases hz with rfl|rfl|rfl
        · exact T.C_mem_CX9 _
        · exact hx
        · exact ha
      | @cons _ z a g r =>
        simp only [Walk.length_cons] at hw
        cases r with
        | nil =>
          by_cases hy : y∈T.CX9
          · refine Or.inl ⟨.cons e (.cons f (.cons g .nil)),by simp,?_⟩
            simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false]
            intro z hz
            rcases hz with rfl|rfl|rfl|rfl
            · exact T.C_mem_CX9 _
            · exact hx
            · exact hy
            · exact ha
          · obtain ⟨j,hj⟩ := T.core_adj_outside9 ha hy g.symm
            rcases T.C9_next e with h₁|h₂|h₃
            · exact (hy (T.C9_step_core (h₁ ▸ f))).elim
            · exact (hy (T.C9_step_core (h₂ ▸ f))).elim
            · exact Or.inr ⟨y,j,hy,hj,h₃ ▸ f,hj ▸ g⟩
        | cons h r => simp only [Walk.length_cons] at hw; omega

/-- A core edge that is not already close to a C9 edge has
an actual outer child meeting the endpoint-spoke groups of
both edges. No path with two outer vertices can pay this demand. -/
theorem core_edge_demand9 (hf : ¬HasFarEdges G 4) {u v : V}
    (hu : u∈T.CX9) (hv : v∈T.CX9) (he : G.Adj u v) (i : Fin 9)
    (hfar : ∀ a∈({u,v}:Set V),∀ k∈({i,i+1}:Set (Fin 9)),
      ¬T.CoreNear9 (T.C k) a) :
    ∃ a∈({u,v}:Set V),∃ k∈({i,i+1}:Set (Fin 9)),∃ y j,
      y∉T.CX9 ∧ a=T.X j ∧ G.Adj (T.X k) y ∧ G.Adj y (T.X j) := by
  obtain ⟨b,hb,a,ha,w,hw⟩ := near_edges G hf (T.adj i) he
  have ha' : a∈T.CX9 := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl
    · exact hu
    · exact hv
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hb
  rcases hb with rfl|rfl
  · rcases T.walk9_core_or_child ha' w hw with h|⟨y,j,hy,hj,h1,h2⟩
    · exact (hfar a ha i (by simp) h).elim
    · exact ⟨a,ha,i,by simp,y,j,hy,hj,h1,h2⟩
  · rcases T.walk9_core_or_child ha' w hw with h|⟨y,j,hy,hj,h1,h2⟩
    · exact (hfar a ha (i+1) (by simp) h).elim
    · exact ⟨a,ha,i+1,by simp,y,j,hy,hj,h1,h2⟩

#print axioms walk9_core_or_child
#print axioms core_edge_demand9
#print axioms childLabels9_card
#print axioms childLabels9_pair_unique
end Cycle9Frame
end Erdos934Subcubic
