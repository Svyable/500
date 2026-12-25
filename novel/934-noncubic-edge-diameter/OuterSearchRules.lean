/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Sound finite-search rules for the actual #934 edge-distance predicate.
The completion search is external until all branches are kernel checked.
-/
import AdjacentRoot
namespace Erdos934Subcubic.OuterSearch
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordered edge records avoid hidden quotient/canonicalization
assumptions. Both directions of an actual adjacency must be possible. -/
structure State (V : Type*) where
  known : Finset (V×V)
  possible : Finset (V×V)

def Completion (S : State V) (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∀ u v,(u,v)∈S.known→G.Adj u v) ∧
  (∀ u v,G.Adj u v→(u,v)∈S.possible) ∧
  (∀ u,(G.neighborFinset u).card=3) ∧
  GirthSix G ∧ ¬HasFarEdges G 4

def NoCompletion (S : State V) : Prop :=
  ∀ G : SimpleGraph V,∀ inst : DecidableRel G.Adj,¬ @Completion V _ S G inst

/-- Optimistic reachability. Every actual short walk is included;
the converse is not used for far-pruning. -/
def advance (P : Finset (V×V)) (A : Finset V) : Finset V :=
  A∪univ.filter fun y=>∃ x∈A,(x,y)∈P

def reach (P : Finset (V×V)) (A : Finset V) : ℕ→Finset V
  | 0=>A
  | k+1=>reach P (advance P A) k

theorem advance_keep (P : Finset (V×V)) (A : Finset V) : A⊆advance P A :=
  subset_union_left

theorem reach_keep (P : Finset (V×V)) (A : Finset V) (k : ℕ) : A⊆reach P A k := by
  induction k generalizing A with
  | zero => exact fun _ h=>h
  | succ k ih => exact (advance_keep P A).trans (ih (advance P A))

theorem walk_in_reach {P : Finset (V×V)} {G : SimpleGraph V}
    (hP : ∀ u v,G.Adj u v→(u,v)∈P) {A : Finset V} {u v : V}
    (w : G.Walk u v) (hu : u∈A) {k : ℕ} (hk : w.length≤k) : v∈reach P A k := by
  induction k generalizing A u v with
  | zero =>
    cases w with
    | nil => exact hu
    | cons h p => simp at hk
  | succ k ih =>
    cases w with
    | nil => exact reach_keep P A _ hu
    | @cons _ x v h p =>
      have hx : x∈advance P A :=
        mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,u,hu,hP _ _ h⟩))
      change v∈reach P (advance P A) k
      exact ih p hx (by simp only [Walk.length_cons] at hk; omega)

/-- Exact reason for an optimistic far prune. -/
theorem far_prune {S : State V} {u v x y : V}
    (huv : (u,v)∈S.known) (hxy : (x,y)∈S.known)
    (hx : x∉reach S.possible {u,v} 3) (hy : y∉reach S.possible {u,v} 3) :
    NoCompletion S := by
  intro G inst hG
  letI := inst
  obtain ⟨a,ha,b,hb,w,hw⟩ := near_edges G hG.2.2.2.2 (hG.1 u v huv) (hG.1 x y hxy)
  have ha' : a∈({u,v}:Finset V) := by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,mem_insert,mem_singleton] using ha
  have hreach := walk_in_reach hG.2.1 w ha' (by omega : w.length≤3)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hb
  rcases hb with rfl|rfl
  · exact hx hreach
  · exact hy hreach

def possibleNbr (S : State V) (u : V) : Finset V :=
  univ.filter fun v=>(u,v)∈S.possible
def knownNbr (S : State V) (u : V) : Finset V :=
  univ.filter fun v=>(u,v)∈S.known

theorem degree_prune {S : State V} {u : V} (h : (possibleNbr S u).card<3) :
    NoCompletion S := by
  intro G inst hG
  letI := inst
  have hs : G.neighborFinset u⊆possibleNbr S u := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,hG.2.1 u v ((G.mem_neighborFinset _ _).mp hv)⟩
  have hc := card_le_card hs
  rw [hG.2.2.1 u] at hc
  omega

/-- Both orientations are removed; deleting an impossible candidate
does not lose any completion of the original state. -/
def erasePair (S : State V) (u v : V) : State V :=
  ⟨S.known,(S.possible.erase (u,v)).erase (v,u)⟩

theorem erase_preserves {S : State V} {u v : V} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : Completion S G) (h : ¬G.Adj u v) : Completion (erasePair S u v) G := by
  refine ⟨hG.1,?_,hG.2.2⟩
  intro x y he
  have hn1 : (x,y)≠(u,v) := by
    intro hh
    cases hh
    exact h he
  have hn2 : (x,y)≠(v,u) := by
    intro hh
    cases hh
    exact h he.symm
  exact mem_erase.mpr ⟨hn2,mem_erase.mpr ⟨hn1,hG.2.1 x y he⟩⟩

theorem far_delete {S : State V} {u v x y : V}
    (hxy : (x,y)∈S.known) (hx : u∉reach S.possible {x,y} 3)
    (hy : v∉reach S.possible {x,y} 3)
    (hnext : NoCompletion (erasePair S u v)) : NoCompletion S := by
  intro G inst hG
  letI := inst
  have hn : ¬G.Adj u v := by
    intro huv
    obtain ⟨a,ha,b,hb,w,hw⟩ := near_edges G hG.2.2.2.2 (hG.1 x y hxy) huv
    have ha' : a∈({x,y}:Finset V) := by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,mem_insert,mem_singleton] using ha
    have hr := walk_in_reach hG.2.1 w ha' (by omega : w.length≤3)
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hb
    rcases hb with rfl|rfl
    · exact hx hr
    · exact hy hr
  exact hnext G inst (erase_preserves hG hn)

/-- The known subgraph contains exactly the symmetric nonloop
records. A path in this graph is a path in every completion. -/
def knownGraph (S : State V) : SimpleGraph V where
  Adj u v := (u,v)∈S.known ∧ (v,u)∈S.known ∧ u≠v
  symm := by constructor; intro u v h; exact ⟨h.2.1,h.1,h.2.2.symm⟩
  loopless := by constructor; intro u h; exact h.2.2 rfl

instance (S : State V) : DecidableRel (knownGraph S).Adj :=
  fun u v=>inferInstanceAs (Decidable ((u,v)∈S.known ∧ (v,u)∈S.known ∧ u≠v))

theorem known_le_completion {S : State V} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : Completion S G) : knownGraph S≤G := by
  intro u v h
  exact hG.1 u v h.1

/-- Adding an edge joining a known simple path of length 2,3,4
would violate girth six; thus this candidate is absent. -/
theorem girth_delete {S : State V} {u v : V} (p : (knownGraph S).Walk u v)
    (hp : p.IsPath) (hlo : 2≤p.length) (hhi : p.length≤4)
    (hnext : NoCompletion (erasePair S u v)) : NoCompletion S := by
  intro G inst hG
  letI := inst
  have hn : ¬G.Adj u v := by
    intro he
    let q : G.Walk u v := p.mapLe (known_le_completion hG)
    let z : G.Walk u v := Walk.cons he Walk.nil
    have hq : q.IsPath := (Walk.isPath_mapLe _).mpr hp
    have hz : z.IsPath := by simp [z,Walk.isPath_def,he.ne]
    have hlen : q.length+z.length≤5 := by simp [q,z]; omega
    have heq := congrArg Walk.length (short_paths_unique_g6 G hG.2.2.2.1 hq hz hlen)
    simp [q,z] at heq
    omega
  exact hnext G inst (erase_preserves hG hn)

def pendingNbr (S : State V) (u : V) : Finset V :=
  possibleNbr S u \ knownNbr S u

def branchState (S : State V) (u : V) (N : Finset V) : State V :=
  let add := N.image (fun v=>(u,v)) ∪ N.image (fun v=>(v,u))
  let del := (pendingNbr S u \ N).image (fun v=>(u,v)) ∪
    (pendingNbr S u \ N).image (fun v=>(v,u))
  ⟨S.known∪add,S.possible\del⟩

/-- Exact remaining-neighbor branching. This is the reversible
step behind the outer-completion search, not a guessed bound on
the number of remaining neighbors. -/
theorem branch_complete {S : State V} (u : V)
    (h : ∀ N∈(pendingNbr S u).powersetCard (3-(knownNbr S u).card),
      NoCompletion (branchState S u N)) : NoCompletion S := by
  classical
  intro G inst hG
  letI := inst
  let K := knownNbr S u
  let N := G.neighborFinset u\K
  have hK : K⊆G.neighborFinset u := by
    intro v hv
    exact (G.mem_neighborFinset _ _).mpr (hG.1 u v (mem_filter.mp hv).2)
  have hN : N⊆pendingNbr S u := by
    intro v hv
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hG.2.1 u v ((G.mem_neighborFinset _ _).mp h1)⟩,h2⟩
  have hcard : N.card=3-K.card := by
    dsimp [N]
    rw [card_sdiff_of_subset hK,hG.2.2.1 u]
  have hN' : N∈(pendingNbr S u).powersetCard (3-(knownNbr S u).card) :=
    mem_powersetCard.mpr ⟨hN,hcard⟩
  apply h N hN' G inst
  refine ⟨?_,?_,hG.2.2⟩
  · intro x y he
    change (x,y)∈S.known∪(N.image (fun v=>(u,v))∪N.image (fun v=>(v,u))) at he
    rcases mem_union.mp he with hk|hn
    · exact hG.1 x y hk
    · rcases mem_union.mp hn with hn|hn
      · obtain ⟨v,hv,hv'⟩ := mem_image.mp hn
        have hx : u=x := congrArg Prod.fst hv'
        have hy : v=y := congrArg Prod.snd hv'
        subst x; subst y
        exact (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hv).1
      · obtain ⟨v,hv,hv'⟩ := mem_image.mp hn
        have hx : v=x := congrArg Prod.fst hv'
        have hy : u=y := congrArg Prod.snd hv'
        subst x; subst y
        exact ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hv).1).symm
  · intro x y he
    change (x,y)∈S.possible\((pendingNbr S u\N).image (fun v=>(u,v))∪
      (pendingNbr S u\N).image (fun v=>(v,u)))
    refine mem_sdiff.mpr ⟨hG.2.1 x y he,?_⟩
    intro hp
    rcases mem_union.mp hp with hp|hp
    · obtain ⟨v,hv,hv'⟩ := mem_image.mp hp
      have hx : u=x := congrArg Prod.fst hv'
      have hy : v=y := congrArg Prod.snd hv'
      subst x; subst y
      have hv' := mem_sdiff.mp hv
      exact hv'.2 (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr he,(mem_sdiff.mp hv'.1).2⟩)
    · obtain ⟨v,hv,hv'⟩ := mem_image.mp hp
      have hx : v=x := congrArg Prod.fst hv'
      have hy : u=y := congrArg Prod.snd hv'
      subst x; subst y
      have hv' := mem_sdiff.mp hv
      exact hv'.2 (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,(mem_sdiff.mp hv'.1).2⟩)

#print axioms walk_in_reach
#print axioms far_prune
#print axioms degree_prune
#print axioms far_delete
#print axioms girth_delete
#print axioms branch_complete
end Erdos934Subcubic.OuterSearch
