/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import GuardedPathCNF
import OrderedQuartetCNF
import Mathlib.Order.Fin.Basic

/-! # Cup/cap chain CNF composition

The previously certified guarded-path rank clauses and real quartet sign clauses
are composed on the same ordered triple variables. Auxiliary ranks for the two
polarities are disjoint. A walk of K pair-state transitions is an increasing
vertex chain of exactly K+2 points with the prescribed consecutive signs.
Semantic completeness is only for sign tables; no global realization theorem or
numerical Erdős–Szekeres bound is claimed.
-/

namespace CupCapCNF

open Std.Sat

abbrev Pair (n : Nat) := Fin n × Fin n
abbrev Triple (n : Nat) := Fin n × Fin n × Fin n
abbrev Quad (n : Nat) := Fin n × Fin n × Fin n × Fin n
abbrev Edge (n : Nat) := GuardedPathCNF.Edge (Pair n) (Triple n)

def pairStates (n : Nat) : List (Pair n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i < j)).map fun j => (i, j)

theorem mem_pairStates {n : Nat} (i j : Fin n) :
    (i, j) ∈ pairStates n ↔ i < j := by
  unfold pairStates
  constructor
  · intro h
    obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hv, he⟩ := List.mem_map.mp hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact of_decide_eq_true (List.mem_filter.mp hv).2
  · intro h
    exact List.mem_flatMap.mpr ⟨i, by simp, List.mem_map.mpr
      ⟨j, List.mem_filter.mpr ⟨by simp, decide_eq_true h⟩, rfl⟩⟩

def edge {n : Nat} (pol : Bool) (i j k : Fin n) : Edge n :=
  ⟨(i, j), (j, k), (i, j, k), pol⟩

def edges (n : Nat) (pol : Bool) : List (Edge n) :=
  (pairStates n).flatMap fun p =>
    ((List.finRange n).filter fun k => decide (p.2 < k)).map fun k =>
      edge pol p.1 p.2 k

theorem mem_edges {n : Nat} {pol : Bool} (e : Edge n) :
    e ∈ edges n pol ↔ ∃ i j k : Fin n, i < j ∧ j < k ∧ e = edge pol i j k := by
  unfold edges
  constructor
  · intro h
    obtain ⟨⟨i, j⟩, hp, hq⟩ := List.mem_flatMap.mp h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    exact ⟨i, j, k, (mem_pairStates i j).mp hp,
      of_decide_eq_true (List.mem_filter.mp hk).2, rfl⟩
  · rintro ⟨i, j, k, hij, hjk, rfl⟩
    exact List.mem_flatMap.mpr ⟨(i, j), (mem_pairStates i j).mpr hij,
      List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨by simp, decide_eq_true hjk⟩, rfl⟩⟩

theorem edges_closed {n : Nat} (pol : Bool) :
    ∀ e ∈ edges n pol, e.dst ∈ pairStates n := by
  intro e he
  obtain ⟨i, j, k, _, hjk, rfl⟩ := (mem_edges e).mp he
  exact (mem_pairStates j k).mpr hjk

/-- The actual vertex chain is stored in reverse order. Its first two labels
are the terminal pair, and a transition prepends precisely one vertex. -/
inductive ChainEnd {n : Nat} (a : Triple n → Bool) (pol : Bool) :
    Nat → Fin n → Fin n → List (Fin n) → Prop
  | pair {i j} : i < j → ChainEnd a pol 0 i j [j, i]
  | step {k i j l xs} : ChainEnd a pol k i j xs → j < l →
      a (i, j, l) = pol → ChainEnd a pol (k + 1) j l (l :: xs)

theorem chain_order {n : Nat} {a : Triple n → Bool} {pol k i j xs}
    (h : ChainEnd a pol k i j xs) : i < j := by
  cases h with
  | pair h => exact h
  | step _ h _ => exact h

theorem chain_shape {n : Nat} {a : Triple n → Bool} {pol k i j xs}
    (h : ChainEnd a pol k i j xs) : ∃ tail, xs = j :: i :: tail := by
  induction h with
  | pair h => exact ⟨[], rfl⟩
  | step _ _ _ ih =>
    obtain ⟨tail, rfl⟩ := ih
    exact ⟨_ :: tail, rfl⟩

theorem chain_length {n : Nat} {a : Triple n → Bool} {pol k i j xs}
    (h : ChainEnd a pol k i j xs) : xs.length = k + 2 := by
  induction h with
  | pair _ => rfl
  | step _ _ _ ih => simp [ih]

theorem chain_max {n : Nat} {a : Triple n → Bool} {pol k i j xs}
    (h : ChainEnd a pol k i j xs) : ∀ v ∈ xs, v ≤ j := by
  induction h with
  | pair hij =>
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact le_rfl
    · exact hij.le
  | step _ hjl _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact le_rfl
    · exact (ih v hv).trans hjl.le

theorem chain_strict {n : Nat} {a : Triple n → Bool} {pol k i j xs}
    (h : ChainEnd a pol k i j xs) : xs.Pairwise (· > ·) := by
  induction h with
  | pair hij => simp [List.pairwise_cons, hij]
  | step hprev hjl _ ih =>
    exact List.pairwise_cons.mpr ⟨fun v hv => lt_of_le_of_lt (chain_max hprev v hv) hjl, ih⟩

theorem chain_nodup {n : Nat} {a : Triple n → Bool} {pol k i j xs}
    (h : ChainEnd a pol k i j xs) : xs.Nodup :=
  (chain_strict h).imp fun hv => ne_of_gt hv

/-- All consecutive triples of the reversed list have the requested sign in
their forward vertex order. -/
def adjacentSigns {n : Nat} (a : Triple n → Bool) (pol : Bool) : List (Fin n) → Prop
  | l :: j :: i :: tail => a (i, j, l) = pol ∧ adjacentSigns a pol (j :: i :: tail)
  | _ => True

theorem chain_adjacent {n : Nat} {a : Triple n → Bool} {pol k i j xs}
    (h : ChainEnd a pol k i j xs) : adjacentSigns a pol xs := by
  induction h with
  | pair _ => trivial
  | step hprev _ hs ih =>
    obtain ⟨tail, hshape⟩ := chain_shape hprev
    rw [hshape] at ih ⊢
    exact ⟨hs, ih⟩

/-- The ordinary list condition is also sufficient for the inductively
generated chain; there is no unrecorded restart of the path. -/
theorem chain_of_list {n : Nat} (a : Triple n → Bool) (pol : Bool) :
    ∀ (tail : List (Fin n)) (i j : Fin n),
      (j :: i :: tail).Pairwise (· > ·) → adjacentSigns a pol (j :: i :: tail) →
      ChainEnd a pol tail.length i j (j :: i :: tail) := by
  intro tail
  induction tail with
  | nil =>
    intro i j h _
    exact .pair ((List.pairwise_cons.mp h).1 i (by simp))
  | cons u tail ih =>
    intro i j h ha
    obtain ⟨hij, hrest⟩ := List.pairwise_cons.mp h
    exact .step (ih u i hrest ha.2) (hij i (by simp)) ha.1

theorem chain_reach {n : Nat} {a : Triple n → Bool} {pol k i j xs}
    (h : ChainEnd a pol k i j xs) :
    GuardedPathCNF.Reach (pairStates n) (edges n pol) a k (i, j) := by
  induction h with
  | pair hij => exact (mem_pairStates _ _).mpr hij
  | @step k i j l xs hp hjl hs ih =>
    exact ⟨edge pol i j l, (mem_edges _).mpr ⟨i, j, l, chain_order hp, hjl, rfl⟩,
      rfl, hs, ih⟩

theorem reach_chain {n : Nat} (a : Triple n → Bool) (pol : Bool) :
    ∀ k i j, GuardedPathCNF.Reach (pairStates n) (edges n pol) a k (i, j) →
      ∃ xs, ChainEnd a pol k i j xs := by
  intro k
  induction k with
  | zero =>
    intro i j h
    exact ⟨[j, i], .pair ((mem_pairStates i j).mp h)⟩
  | succ k ih =>
    intro i j h
    obtain ⟨e, he, hd, hs, hr⟩ := h
    obtain ⟨u, v, w, _, hvw, rfl⟩ := (mem_edges e).mp he
    change (v, w) = (i, j) at hd
    obtain ⟨hv, hw⟩ := Prod.mk.inj hd
    subst i
    subst j
    obtain ⟨xs, hx⟩ := ih u v hr
    exact ⟨w :: xs, .step hx hvw hs⟩

theorem reach_iff_chain {n : Nat} (a : Triple n → Bool) (pol : Bool) (k : Nat) (i j : Fin n) :
    GuardedPathCNF.Reach (pairStates n) (edges n pol) a k (i, j) ↔
      ∃ xs, ChainEnd a pol k i j xs :=
  ⟨reach_chain a pol k i j, fun ⟨_, h⟩ => chain_reach h⟩

theorem reach_iff_ordered_list {n : Nat} (a : Triple n → Bool) (pol : Bool)
    (k : Nat) (i j : Fin n) :
    GuardedPathCNF.Reach (pairStates n) (edges n pol) a k (i,j) ↔
      ∃ tail : List (Fin n), tail.length = k ∧
        (j :: i :: tail).Pairwise (· > ·) ∧ adjacentSigns a pol (j :: i :: tail) := by
  rw [reach_iff_chain]
  constructor
  · rintro ⟨xs, h⟩
    obtain ⟨tail, hshape⟩ := chain_shape h
    have hlen := chain_length h
    have horder := chain_strict h
    have hsign := chain_adjacent h
    rw [hshape] at hlen horder hsign
    refine ⟨tail, ?_, horder, hsign⟩
    simp at hlen
    omega
  · rintro ⟨tail, rfl, horder, hsign⟩
    exact ⟨_, chain_of_list a pol tail i j horder hsign⟩

def NoChain {n : Nat} (a : Triple n → Bool) (pol : Bool) (k : Nat) : Prop :=
  ∀ i j xs, ¬ ChainEnd a pol k i j xs

theorem rank_projection {n : Nat} (a : Triple n → Bool) (pol : Bool) (k : Nat) :
    (∃ r : Pair n → Nat → Bool,
      (GuardedPathCNF.formula (pairStates n) (edges n pol) k).Sat
        (GuardedPathCNF.assignment a r)) ↔ NoChain a pol k := by
  rw [GuardedPathCNF.rank_projection _ _ _ _ (edges_closed pol)]
  constructor
  · intro h i j xs hc
    exact h (i, j) (chain_reach hc)
  · intro h p hp
    obtain ⟨i, j⟩ := p
    obtain ⟨xs, hc⟩ := reach_chain a pol k i j hp
    exact h i j xs hc

abbrev Atom (n : Nat) := Sum (Triple n) (Bool × Pair n × Nat)

def rankRelabel {n : Nat} (pol : Bool) :
    GuardedPathCNF.Atom (Pair n) (Triple n) → Atom n
  | .inl t => .inl t
  | .inr (p, k) => .inr (pol, p, k)

def assignment {n : Nat} (a : Triple n → Bool) (r : Bool → Pair n → Nat → Bool) :
    Atom n → Bool
  | .inl t => a t
  | .inr (pol, p, k) => r pol p k

theorem rank_assignment {n : Nat} (a : Triple n → Bool) (r : Bool → Pair n → Nat → Bool)
    (pol : Bool) :
    assignment a r ∘ rankRelabel pol = GuardedPathCNF.assignment a (r pol) := by
  funext x
  rcases x with t | ⟨p, k⟩ <;> rfl

def rankBlock (n : Nat) (pol : Bool) (k : Nat) : CNF (Atom n) :=
  (GuardedPathCNF.formula (pairStates n) (edges n pol) k).relabel (rankRelabel pol)

theorem rankBlock_sat {n : Nat} (a : Triple n → Bool) (r : Bool → Pair n → Nat → Bool)
    (pol : Bool) (k : Nat) :
    (rankBlock n pol k).Sat (assignment a r) ↔
      (GuardedPathCNF.formula (pairStates n) (edges n pol) k).Sat
        (GuardedPathCNF.assignment a (r pol)) := by
  simp [rankBlock, CNF.sat_def, rank_assignment]

def quadRelabel {n : Nat} (q : Quad n) : OrderedQuartetCNF.Var → Atom n
  | .t012 => .inl (q.1, q.2.1, q.2.2.1)
  | .t013 => .inl (q.1, q.2.1, q.2.2.2)
  | .t023 => .inl (q.1, q.2.2.1, q.2.2.2)
  | .t123 => .inl (q.2.1, q.2.2.1, q.2.2.2)

def quadBlock {n : Nat} (q : Quad n) : CNF (Atom n) :=
  OrderedQuartetCNF.formula.relabel (quadRelabel q)

def quads (n : Nat) : List (Quad n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j =>
      (List.finRange n).flatMap fun k =>
        ((List.finRange n).filter fun l => decide (i < j ∧ j < k ∧ k < l)).map
          fun l => (i, j, k, l)

theorem mem_quads {n : Nat} (i j k l : Fin n) :
    (i, j, k, l) ∈ quads n ↔ i < j ∧ j < k ∧ k < l := by
  unfold quads
  simp [List.mem_flatMap, List.mem_map, List.mem_filter]

def allCNF {A : Type} (fs : List (CNF A)) : CNF A :=
  fs.foldr (· ++ ·) CNF.empty

theorem allCNF_sat {A : Type} (a : A → Bool) (fs : List (CNF A)) :
    (allCNF fs).Sat a ↔ ∀ f ∈ fs, f.Sat a := by
  induction fs with
  | nil => simp [allCNF]
  | cons f fs ih =>
    change (f ++ allCNF fs).Sat a ↔ _
    rw [CNF.sat_append, ih]
    simp

def quartetBlock (n : Nat) : CNF (Atom n) := allCNF ((quads n).map quadBlock)

def QuartetRules {n : Nat} (a : Triple n → Bool) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l →
    OrderedQuartetCNF.oneChange (a (i,j,k)) (a (i,j,l)) (a (i,k,l)) (a (j,k,l))

theorem quad_assignment {n : Nat} (a : Triple n → Bool) (r : Bool → Pair n → Nat → Bool)
    (i j k l : Fin n) :
    assignment a r ∘ quadRelabel (i,j,k,l) =
      OrderedQuartetCNF.assignment (a (i,j,k)) (a (i,j,l)) (a (i,k,l)) (a (j,k,l)) := by
  funext v
  cases v <;> rfl

theorem quadBlock_sat {n : Nat} (a : Triple n → Bool) (r : Bool → Pair n → Nat → Bool)
    (i j k l : Fin n) :
    (quadBlock (i,j,k,l)).Sat (assignment a r) ↔
      OrderedQuartetCNF.oneChange (a (i,j,k)) (a (i,j,l)) (a (i,k,l)) (a (j,k,l)) := by
  rw [← OrderedQuartetCNF.sat_iff_oneChange, CNF.sat_def, CNF.sat_def]
  simp [quadBlock, quad_assignment]

theorem quartetBlock_sat {n : Nat} (a : Triple n → Bool) (r : Bool → Pair n → Nat → Bool) :
    (quartetBlock n).Sat (assignment a r) ↔ QuartetRules a := by
  rw [quartetBlock, allCNF_sat]
  constructor
  · intro h i j k l hij hjk hkl
    have hs := h (quadBlock (i,j,k,l)) (List.mem_map.mpr
      ⟨(i,j,k,l), (mem_quads i j k l).mpr ⟨hij,hjk,hkl⟩, rfl⟩)
    exact (quadBlock_sat a r i j k l).mp hs
  · intro h f hf
    obtain ⟨⟨i,j,k,l⟩, hq, rfl⟩ := List.mem_map.mp hf
    obtain ⟨hij,hjk,hkl⟩ := (mem_quads i j k l).mp hq
    exact (quadBlock_sat a r i j k l).mpr (h i j k l hij hjk hkl)

/-- Separate auxiliary namespaces prevent cup ranks from being mistaken for cap ranks. -/
def combined (n Kcup Kcap : Nat) : CNF (Atom n) :=
  rankBlock n true Kcup ++ rankBlock n false Kcap ++ quartetBlock n

/-- Exact CNF projection on abstract sign tables, not on geometric realizations. -/
theorem combined_projection {n : Nat} (a : Triple n → Bool) (Kcup Kcap : Nat) :
    (∃ r : Bool → Pair n → Nat → Bool, (combined n Kcup Kcap).Sat (assignment a r)) ↔
      NoChain a true Kcup ∧ NoChain a false Kcap ∧ QuartetRules a := by
  constructor
  · rintro ⟨r, hs⟩
    change (rankBlock n true Kcup ++ rankBlock n false Kcap ++ quartetBlock n).Sat
      (assignment a r) at hs
    obtain ⟨hcd, hq⟩ := CNF.sat_append.mp hs
    obtain ⟨hc, hd⟩ := CNF.sat_append.mp hcd
    exact ⟨(rank_projection a true Kcup).mp ⟨r true, (rankBlock_sat _ _ _ _).mp hc⟩,
      (rank_projection a false Kcap).mp ⟨r false, (rankBlock_sat _ _ _ _).mp hd⟩,
      (quartetBlock_sat _ _).mp hq⟩
  · rintro ⟨hc, hd, hq⟩
    obtain ⟨rc, hc⟩ := (rank_projection a true Kcup).mpr hc
    obtain ⟨rd, hd⟩ := (rank_projection a false Kcap).mpr hd
    let r : Bool → Pair n → Nat → Bool := fun pol => if pol then rc else rd
    refine ⟨r, ?_⟩
    change (rankBlock n true Kcup ++ rankBlock n false Kcap ++ quartetBlock n).Sat (assignment a r)
    refine CNF.sat_append.mpr ⟨CNF.sat_append.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (rankBlock_sat a r true Kcup).mpr hc
    · exact (rankBlock_sat a r false Kcap).mpr hd
    · exact (quartetBlock_sat a r).mpr hq

noncomputable def actualSigns {n : Nat} (p : Fin n → OrderedQuartetCNF.Point) :
    Triple n → Bool := fun t => OrderedQuartetCNF.sign
      (OrderedQuartetCNF.orient (p t.1) (p t.2.1) (p t.2.2))

theorem geometric_quartetRules {n : Nat} (p : Fin n → OrderedQuartetCNF.Point)
    (ho : ∀ i j, i < j → (p i).1 < (p j).1)
    (hg : ∀ i j k, i < j → j < k → OrderedQuartetCNF.orient (p i) (p j) (p k) ≠ 0) :
    QuartetRules (actualSigns p) := by
  intro i j k l hij hjk hkl
  exact (OrderedQuartetCNF.sat_iff_oneChange _ _ _ _).mp
    (OrderedQuartetCNF.geometry_sat (p i) (p j) (p k) (p l)
      ⟨ho i j hij, ho j k hjk, ho k l hkl⟩
      ⟨hg i j k hij hjk, hg i j l hij (hjk.trans hkl),
        hg i k l (hij.trans hjk) hkl, hg j k l hjk hkl⟩)

/-- An actual ordered general-position quartet-compatible point configuration
avoiding both forbidden adjacent-sign chains induces a native CNF model. -/
theorem geometric_counterexample_sat {n : Nat} (p : Fin n → OrderedQuartetCNF.Point)
    (ho : ∀ i j, i < j → (p i).1 < (p j).1)
    (hg : ∀ i j k, i < j → j < k → OrderedQuartetCNF.orient (p i) (p j) (p k) ≠ 0)
    (Kcup Kcap : Nat) (hc : NoChain (actualSigns p) true Kcup)
    (hd : NoChain (actualSigns p) false Kcap) :
    ∃ r, (combined n Kcup Kcap).Sat (assignment (actualSigns p) r) :=
  (combined_projection (actualSigns p) Kcup Kcap).mpr ⟨hc, hd, geometric_quartetRules p ho hg⟩

/-- Any independently checked UNSAT certificate for this exact formula excludes
the stated geometric counterexample; no particular solver output is assumed. -/
theorem unsat_geometric_chain {n : Nat} (Kcup Kcap : Nat) (h : (combined n Kcup Kcap).Unsat)
    (p : Fin n → OrderedQuartetCNF.Point)
    (ho : ∀ i j, i < j → (p i).1 < (p j).1)
    (hg : ∀ i j k, i < j → j < k → OrderedQuartetCNF.orient (p i) (p j) (p k) ≠ 0) :
    ¬ (NoChain (actualSigns p) true Kcup ∧ NoChain (actualSigns p) false Kcap) := by
  rintro ⟨hc, hd⟩
  obtain ⟨r, hr⟩ := geometric_counterexample_sat p ho hg Kcup Kcap hc hd
  exact (CNF.unsat_iff_not_sat.mp h _) hr

theorem wrong_sign_control : NoChain (fun _ : Triple 3 => false) true 1 := by
  intro i j xs h
  cases h with
  | step _ _ hs => contradiction

theorem repeated_vertex_control {n : Nat} {a : Triple n → Bool} {pol k i j xs}
    (h : ChainEnd a pol k i j xs) : xs.Nodup := chain_nodup h

end CupCapCNF

#print axioms CupCapCNF.chain_length
#print axioms CupCapCNF.chain_strict
#print axioms CupCapCNF.chain_adjacent
#print axioms CupCapCNF.reach_iff_chain
#print axioms CupCapCNF.rank_projection
#print axioms CupCapCNF.quartetBlock_sat
#print axioms CupCapCNF.combined_projection
#print axioms CupCapCNF.geometric_counterexample_sat
#print axioms CupCapCNF.unsat_geometric_chain
#print axioms CupCapCNF.wrong_sign_control
#print axioms CupCapCNF.repeated_vertex_control

#print axioms CupCapCNF.reach_iff_ordered_list
