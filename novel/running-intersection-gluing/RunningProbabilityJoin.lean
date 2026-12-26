/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the repository LICENSE.
Classical acyclic marginal problem / junction-tree probability gluing.
-/
import ProbabilityGluing

/-!
# Native probability gluing along running-intersection orders

A finite family of actual scope laws is glued by successively joining an
old union-scope law with the next scope law. The running-intersection
parent contains the whole new/old separator, so parent marginal agreement
implies the separator equality needed by the two-scope PMF theorem.
-/

open scoped ENNReal BigOperators Classical
open Finset

namespace ProbabilityGluing

noncomputable section

variable {V A : Type*} [DecidableEq V]

/-- One actual normalized probability law on tuples of a finite scope. -/
structure ScopeLaw (V A : Type*) where
  scope : Finset V
  law : PMF (↥scope → A)

/-- The cumulative scope of a finite family of local laws. -/
def unionScopes : List (ScopeLaw V A) → Finset V
  | [] => ∅
  | r::L => r.scope ∪ unionScopes L

theorem mem_unionScopes (L : List (ScopeLaw V A)) (x : V) :
    x ∈ unionScopes L ↔ ∃ r ∈ L, x ∈ r.scope := by
  induction L with
  | nil => simp [unionScopes]
  | cons r L ih =>
    rw [unionScopes, mem_union,ih]
    constructor
    · rintro (hr|⟨s,hs,hx⟩)
      · exact ⟨r,List.mem_cons_self,hr⟩
      · exact ⟨s,List.mem_cons_of_mem r hs,hx⟩
    · rintro ⟨s,hs,hx⟩
      rcases List.mem_cons.1 hs with h|h
      · subst s; exact Or.inl hx
      · exact Or.inr ⟨s,h,hx⟩

theorem scope_subset_union {L : List (ScopeLaw V A)} {r : ScopeLaw V A} (hr : r ∈ L) :
    r.scope ⊆ unionScopes L := by
  intro x hx
  exact (mem_unionScopes L x).2 ⟨r,hr,hx⟩

/-- A list stores scopes in reverse insertion order. Every inserted scope
has a previous parent containing all its variables shared with the old
union. Parent and child have equal full separator probability laws. -/
inductive RunningProbabilityJoin : List (ScopeLaw V A) → Prop
  | nil : RunningProbabilityJoin []
  | singleton (r : ScopeLaw V A) : RunningProbabilityJoin [r]
  | insert {r p : ScopeLaw V A} {L : List (ScopeLaw V A)}
      (old : RunningProbabilityJoin L) (parent : p ∈ L)
      (edge : r.law.map (restrictTuple (r.scope∩p.scope) r.scope inter_subset_left) =
        p.law.map (restrictTuple (r.scope∩p.scope) p.scope inter_subset_right))
      (running : ∀ x ∈ r.scope, (∃ s ∈ L, x ∈ s.scope) → x ∈ p.scope) :
      RunningProbabilityJoin (r::L)

/-- All original laws are exactly the restrictions of a cumulative law. -/
def ExactMarginals (L : List (ScopeLaw V A)) (q : PMF (↥(unionScopes L) → A)) : Prop :=
  ∀ r (hr : r ∈ L), q.map (restrictTuple r.scope (unionScopes L) (scope_subset_union hr)) = r.law

omit [DecidableEq V] in
/-- Restriction through an intermediate scope equals direct restriction. -/
theorem restrictTuple_comp (S T U : Finset V) (hST : S ⊆ T) (hTU : T ⊆ U) :
    restrictTuple S T hST (A := A) ∘ restrictTuple T U hTU =
      restrictTuple S U (hST.trans hTU) := rfl

/-- The new/old separator is contained in the parent, even if the union
contains many other scopes. This is the running-intersection bridge. -/
theorem separator_subset_parent (r p : ScopeLaw V A) (L : List (ScopeLaw V A))
    (hrun : ∀ x ∈ r.scope, (∃ s ∈ L, x ∈ s.scope) → x ∈ p.scope) :
    r.scope ∩ unionScopes L ⊆ p.scope := by
  intro x hx
  obtain ⟨hr,hu⟩ := mem_inter.1 hx
  exact hrun x hr ((mem_unionScopes L x).1 hu)

/-- The old union law and the next local law agree on their entire
separator, by transporting the parent separator marginal equality along
restriction maps. No positivity of separator atoms is required. -/
theorem cumulative_separator_agrees (r p : ScopeLaw V A) (L : List (ScopeLaw V A))
    (q : PMF (↥(unionScopes L) → A)) (hq : ExactMarginals L q) (hp : p ∈ L)
    (he : r.law.map (restrictTuple (r.scope∩p.scope) r.scope inter_subset_left) =
      p.law.map (restrictTuple (r.scope∩p.scope) p.scope inter_subset_right))
    (hrun : ∀ x ∈ r.scope, (∃ s ∈ L, x ∈ s.scope) → x ∈ p.scope) :
    r.law.map (restrictTuple (r.scope∩unionScopes L) r.scope inter_subset_left) =
      q.map (restrictTuple (r.scope∩unionScopes L) (unionScopes L) inter_subset_right) := by
  let C := r.scope ∩ unionScopes L
  have hCp : C ⊆ p.scope := separator_subset_parent r p L hrun
  have hsep : C ⊆ r.scope∩p.scope := by
    intro x hx
    exact mem_inter.2 ⟨(mem_inter.1 hx).1,hCp hx⟩
  have hm := congrArg (fun d : PMF (↥(r.scope∩p.scope) → A) =>
    d.map (restrictTuple C (r.scope∩p.scope) hsep)) he
  rw [PMF.map_comp,PMF.map_comp] at hm
  change r.law.map (restrictTuple C r.scope inter_subset_left) =
    p.law.map (restrictTuple C p.scope hCp) at hm
  rw [← hq p hp,PMF.map_comp] at hm
  exact hm

variable [Fintype A]

/-- Actual cumulative union law: every original local probability law is
preserved exactly on a finite running-intersection order. This is not
just consistency of supports or equality of one-coordinate marginals. -/
theorem running_probability_join (L : List (ScopeLaw V A)) (h : RunningProbabilityJoin L) :
    ∃ q : PMF (↥(unionScopes L) → A), ExactMarginals L q := by
  classical
  induction h with
  | nil =>
    let u : ↥(unionScopes ([] : List (ScopeLaw V A))) → A := fun x =>
      False.elim (by simpa [unionScopes] using x.property)
    exact ⟨PMF.pure u,by simp [ExactMarginals]⟩
  | singleton r =>
    have hu : unionScopes [r] ⊆ r.scope := by simp [unionScopes]
    refine ⟨r.law.map (restrictTuple (unionScopes [r]) r.scope hu),?_⟩
    intro s hs
    have he : s=r := by simpa using hs
    subst s
    rw [PMF.map_comp]
    exact (show r.law.map id = r.law from PMF.map_id _)
  | @insert r p L old hp hedge hrun ih =>
    obtain ⟨q,hq⟩ := ih
    have ha := cumulative_separator_agrees r p L q hq hp hedge hrun
    obtain ⟨w,hwR,hwL⟩ := scope_probability_gluing r.scope (unionScopes L) r.law q ha
    refine ⟨w,?_⟩
    intro s hs
    rcases List.mem_cons.1 hs with he|hs
    · subst s
      exact hwR
    · calc
        _ = (w.map (restrictTuple (unionScopes L) (r.scope∪unionScopes L) subset_union_right)).map
            (restrictTuple s.scope (unionScopes L) (scope_subset_union hs)) := by
          rw [PMF.map_comp]
          rfl
        _ = q.map (restrictTuple s.scope (unionScopes L) (scope_subset_union hs)) := by rw [hwL]
        _ = s.law := hq s hs


/-- A truly normalized fair binary law, not an unnormalized relation. -/
def fairBool : PMF Bool := PMF.ofFintype (fun _ => (1 : ℝ≥0∞)/2) (by
  rw [Fintype.sum_bool]
  exact ENNReal.add_halves 1)

/-- Complementation preserves the fair binary law. -/
theorem fairBool_map_not : fairBool.map Bool.not = fairBool := by
  classical
  ext b
  rw [PMF.map_apply,tsum_fintype,Fintype.sum_bool]
  cases b <;> simp [fairBool]

/-- Both deterministic equality and disequality pair laws have fair single
coordinate marginals. -/
def equalPairLaw : PMF (Bool × Bool) := fairBool.map fun b => (b,b)
def unequalPairLaw : PMF (Bool × Bool) := fairBool.map fun b => (b,!b)

theorem binary_pair_laws_agree :
    equalPairLaw.map Prod.fst = fairBool ∧ equalPairLaw.map Prod.snd = fairBool ∧
      unequalPairLaw.map Prod.fst = fairBool ∧ unequalPairLaw.map Prod.snd = fairBool := by
  unfold equalPairLaw unequalPairLaw
  simp only [PMF.map_comp,Function.comp_def]
  exact ⟨PMF.map_id _,PMF.map_id _,PMF.map_id _,fairBool_map_not⟩

private theorem equalPair_support (xy : Bool × Bool) (h : xy ∈ equalPairLaw.support) :
    xy.1=xy.2 := by
  obtain ⟨b,_,he⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact (congrArg Prod.fst he).symm.trans (congrArg Prod.snd he)

private theorem unequalPair_support (xy : Bool × Bool) (h : xy ∈ unequalPairLaw.support) :
    xy.2= !xy.1 := by
  obtain ⟨b,_,he⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  rw [← he]

/-- The three prescribed pair laws agree on the one-coordinate separator
marginals, but the equality/equality/disequality cycle has no normalized
joint law on three actual Boolean variables. -/
theorem cyclic_binary_law_impossible :
    ¬ ∃ r : PMF (Bool × Bool × Bool),
      r.map (fun x => (x.1,x.2.1)) = equalPairLaw ∧
      r.map (fun x => (x.2.1,x.2.2)) = equalPairLaw ∧
      r.map (fun x => (x.2.2,x.1)) = unequalPairLaw := by
  rintro ⟨r,h01,h12,h20⟩
  obtain ⟨x,hx⟩ := r.support_nonempty
  have h01' : (x.1,x.2.1) ∈ equalPairLaw.support := by
    rw [← h01]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨x,hx,rfl⟩
  have h12' : (x.2.1,x.2.2) ∈ equalPairLaw.support := by
    rw [← h12]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨x,hx,rfl⟩
  have h20' : (x.2.2,x.1) ∈ unequalPairLaw.support := by
    rw [← h20]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨x,hx,rfl⟩
  have ha := equalPair_support _ h01'
  have hb := equalPair_support _ h12'
  have hc := unequalPair_support _ h20'
  change x.1=x.2.1 at ha
  change x.2.1=x.2.2 at hb
  change x.1= !x.2.2 at hc
  rw [← hb,← ha] at hc
  cases h : x.1 <;> simp [h] at hc

/-- The two equality edges alone have a normalized joint law, so adding
the closing incompatible edge is the genuine obstruction. -/
theorem equality_probability_path :
    ∃ r : PMF (Bool × Bool × Bool),
      r.map (fun x => (x.1,x.2.1)) = equalPairLaw ∧
      r.map (fun x => (x.2.1,x.2.2)) = equalPairLaw := by
  refine ⟨fairBool.map (fun b => (b,b,b)),?_,?_⟩
  · rw [PMF.map_comp]; rfl
  · rw [PMF.map_comp]; rfl

end
end ProbabilityGluing


#print axioms ProbabilityGluing.mem_unionScopes
#print axioms ProbabilityGluing.scope_subset_union
#print axioms ProbabilityGluing.restrictTuple_comp
#print axioms ProbabilityGluing.separator_subset_parent
#print axioms ProbabilityGluing.cumulative_separator_agrees
#print axioms ProbabilityGluing.running_probability_join
#print axioms ProbabilityGluing.fairBool_map_not
#print axioms ProbabilityGluing.binary_pair_laws_agree
#print axioms ProbabilityGluing.cyclic_binary_law_impossible
#print axioms ProbabilityGluing.equality_probability_path
