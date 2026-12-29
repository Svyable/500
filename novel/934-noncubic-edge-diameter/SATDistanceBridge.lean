/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EdgeDiameter
import Std.Sat.CNF
import Std.Tactic.BVDecide.LRAT.Checker

/-! The typed distance-clause layer of the #614 SAT search. No auxiliary
counter, BFS or finite certificate is assumed checked by these declarations. -/
namespace Erdos934Subcubic.SAT
open SimpleGraph Std.Sat
set_option linter.unusedSectionVars false

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The precise positive witnesses used by each D2 support clause. -/
def Close2 (i j : Fin n) : Prop :=
  G.Adj i j ∨ ∃ k, G.Adj i k ∧ G.Adj k j

/-- Corresponds to the D3, D2, q and q2 support disjuncts. -/
def Close3 (i j : Fin n) : Prop :=
  Close2 G i j ∨ ∃ k, k ≠ i ∧ k ≠ j ∧
    ((G.Adj i k ∧ Close2 G k j) ∨ (G.Adj j k ∧ Close2 G k i))

theorem close2_comm (i j : Fin n) : Close2 G i j ↔ Close2 G j i := by
  constructor <;> intro h
  · rcases h with h | ⟨k,h₁,h₂⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨k,h₂.symm,h₁.symm⟩
  · rcases h with h | ⟨k,h₁,h₂⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨k,h₂.symm,h₁.symm⟩

theorem close3_comm (i j : Fin n) : Close3 G i j ↔ Close3 G j i := by
  simp only [Close3]
  constructor <;> intro h
  · rcases h with h | ⟨k,hi,hj,hh⟩
    · exact Or.inl ((close2_comm G i j).mp h)
    · exact Or.inr ⟨k,hj,hi,(hh.elim Or.inr Or.inl)⟩
  · rcases h with h | ⟨k,hj,hi,hh⟩
    · exact Or.inl ((close2_comm G i j).mpr h)
    · exact Or.inr ⟨k,hi,hj,(hh.elim Or.inr Or.inl)⟩

/-- Distinct endpoints at extended distance below four provide a genuine
D3 support witness, not a distance guessed by a SAT solver. -/
theorem close3_of_edist_lt_four {i j : Fin n} (hne : i ≠ j)
    (h : G.edist i j < 4) : Close3 G i j := by
  have htop : G.edist i j ≠ ⊤ := by
    intro ht
    rw [ht] at h
    exact (not_lt_of_ge le_top) h
  obtain ⟨p,hp⟩ := G.exists_walk_of_edist_ne_top htop
  have hlen : p.length < 4 := by
    rw [← hp] at h
    exact_mod_cast h
  have hpos : 0 < p.length := by
    by_contra! hh
    have he : p.getVert 0 = j := p.getVert_of_length_le hh
    rw [Walk.getVert_zero] at he
    exact hne he
  have hh : p.length = 1 ∨ p.length = 2 ∨ p.length = 3 := by omega
  have ha : G.Adj i (p.getVert 1) := by
    simpa only [Walk.getVert_zero] using p.adj_getVert_succ hpos
  rcases hh with hl | hl | hl
  · have he : p.getVert 1 = j := p.getVert_of_length_le (by omega)
    rw [he] at ha
    exact Or.inl (Or.inl ha)
  · have hb := p.adj_getVert_succ (by omega : 1 < p.length)
    have he : p.getVert 2 = j := p.getVert_of_length_le (by omega)
    rw [he] at hb
    exact Or.inl (Or.inr ⟨_,ha,hb⟩)
  · have hb := p.adj_getVert_succ (by omega : 1 < p.length)
    have hc := p.adj_getVert_succ (by omega : 2 < p.length)
    have he : p.getVert 3 = j := p.getVert_of_length_le (by omega)
    rw [he] at hc
    by_cases hkj : p.getVert 1 = j
    · rw [hkj] at ha
      exact Or.inl (Or.inl ha)
    · have hki : p.getVert 1 ≠ i := by
        intro hi
        rw [hi] at ha
        exact G.irrefl ha
      exact Or.inr ⟨_,hki,hkj,Or.inl ⟨ha,Or.inr ⟨_,hb,hc⟩⟩⟩

/-- The no-far hypothesis supplies an actual short cross-endpoint path
for disjoint edges, the precise six-literal clause conclusion. -/
theorem nofar_close3 {a b c d : Fin n} (hn : ¬ HasFarEdges G 4)
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Close3 G a c ∨ Close3 G a d ∨ Close3 G b c ∨ Close3 G b d := by
  have hh : ∃ i ∈ ({a,b} : Set (Fin n)), ∃ j ∈ ({c,d} : Set (Fin n)),
      G.edist i j < 4 := by
    by_contra! hz
    exact hn ⟨a,b,c,d,hab,hcd,hz⟩
  obtain ⟨i,hi,j,hj,hij⟩ := hh
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact Or.inl (close3_of_edist_lt_four G hac hij)
  · exact Or.inr (Or.inl (close3_of_edist_lt_four G had hij))
  · exact Or.inr (Or.inr (Or.inl (close3_of_edist_lt_four G hbc hij)))
  · exact Or.inr (Or.inr (Or.inr (close3_of_edist_lt_four G hbd hij)))

/-- Typed atom names matching sat934.py. Edge, D2 and D3 queries use a
canonical endpoint order. The remaining auxiliaries have the ordered
outer pair of their support clause. -/
inductive Atom (n : ℕ) where
  | a (i j : Fin n)
  | d2 (i j : Fin n)
  | d3 (i j : Fin n)
  | p (i j k : Fin n)
  | q (i j k : Fin n)
  | q2 (i j k : Fin n)
  deriving DecidableEq

def aVar (i j : Fin n) : Atom n := .a (min i j) (max i j)
def d2Var (i j : Fin n) : Atom n := .d2 (min i j) (max i j)
def d3Var (i j : Fin n) : Atom n := .d3 (min i j) (max i j)

/-- The explicit graph assignment to every distance atom, including
the one-directional implication auxiliaries. -/
noncomputable def graphValue : Atom n → Bool := by
  classical
  exact fun
    | .a i j => decide (G.Adj i j)
    | .d2 i j => decide (Close2 G i j)
    | .d3 i j => decide (Close3 G i j)
    | .p i j k => decide (G.Adj i k ∧ G.Adj k j)
    | .q i j k => decide (G.Adj i k ∧ Close2 G k j)
    | .q2 i j k => decide (G.Adj j k ∧ Close2 G k i)

theorem value_a (i j : Fin n) : graphValue G (aVar i j) = true ↔ G.Adj i j := by
  rcases le_total i j with h | h
  · simp [aVar, graphValue, min_eq_left h, max_eq_right h]
  · simp only [aVar,min_eq_right h,max_eq_left h,graphValue,decide_eq_true_eq]
    exact G.adj_comm j i

theorem value_d2 (i j : Fin n) : graphValue G (d2Var i j) = true ↔ Close2 G i j := by
  rcases le_total i j with h | h
  · simp [d2Var, graphValue, min_eq_left h, max_eq_right h]
  · simp only [d2Var,min_eq_right h,max_eq_left h,graphValue,decide_eq_true_eq]
    exact close2_comm G j i

theorem value_d3 (i j : Fin n) : graphValue G (d3Var i j) = true ↔ Close3 G i j := by
  rcases le_total i j with h | h
  · simp [d3Var, graphValue, min_eq_left h, max_eq_right h]
  · simp only [d3Var,min_eq_right h,max_eq_left h,graphValue,decide_eq_true_eq]
    exact close3_comm G j i

def middle (i j : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun k => decide (k ≠ i ∧ k ≠ j)

theorem mem_middle (i j k : Fin n) : k ∈ middle i j ↔ k ≠ i ∧ k ≠ j := by
  simp [middle, List.mem_finRange]

def d2Support (i j : Fin n) : CNF.Clause (Atom n) :=
  .ofLiterals ([(d2Var i j,false),(aVar i j,true)] ++
    (middle i j).map (fun k => (Atom.p i j k,true)))

def d3Support (i j : Fin n) : CNF.Clause (Atom n) :=
  .ofLiterals ([(d3Var i j,false),(d2Var i j,true)] ++
    (middle i j).flatMap (fun k => [(Atom.q i j k,true),(Atom.q2 i j k,true)]))

def nofarClause (a b c d : Fin n) : CNF.Clause (Atom n) :=
  .ofLiterals [(aVar a b,false),(aVar c d,false),(d3Var a c,true),
    (d3Var a d,true),(d3Var b c,true),(d3Var b d,true)]

theorem sat_of_literal {l : List (Literal (Atom n))} {lit : Literal (Atom n)}
    (hm : lit ∈ l) (hv : graphValue G lit.1 = lit.2) :
    CNF.Clause.Sat (graphValue G) (.ofLiterals l) := by
  apply CNF.Clause.sat_of_mem_of_eq (lit := lit)
  · simpa only [← CNF.Clause.mem_literals_iff,CNF.Clause.literals_ofLiterals] using hm
  · exact hv

theorem d2Support_sat (i j : Fin n) : CNF.Clause.Sat (graphValue G) (d2Support i j) := by
  unfold d2Support
  by_cases h : Close2 G i j
  · rcases h with hadj | ⟨k,hik,hkj⟩
    · apply sat_of_literal G (lit := (aVar i j,true))
      · simp
      · exact (value_a G i j).mpr hadj
    · have hki : k ≠ i := by
        intro hi
        rw [hi] at hik
        exact G.irrefl hik
      have hkj' : k ≠ j := by
        intro hj
        rw [hj] at hkj
        exact G.irrefl hkj
      apply sat_of_literal G (lit := (Atom.p i j k,true))
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨k,(mem_middle i j k).mpr ⟨hki,hkj'⟩,rfl⟩))
      · simp [graphValue,hik,hkj]
  · apply sat_of_literal G (lit := (d2Var i j,false))
    · simp
    · have hf : graphValue G (d2Var i j) ≠ true := fun ht => h ((value_d2 G i j).mp ht)
      simpa using hf

theorem d3Support_sat (i j : Fin n) : CNF.Clause.Sat (graphValue G) (d3Support i j) := by
  unfold d3Support
  by_cases h : Close3 G i j
  · rcases h with hd2 | ⟨k,hki,hkj,hh⟩
    · apply sat_of_literal G (lit := (d2Var i j,true))
      · simp
      · exact (value_d2 G i j).mpr hd2
    · rcases hh with ⟨hik,hkj2⟩ | ⟨hjk,hki2⟩
      · apply sat_of_literal G (lit := (Atom.q i j k,true))
        · apply List.mem_append.mpr
          right
          exact List.mem_flatMap.mpr ⟨k,(mem_middle i j k).mpr ⟨hki,hkj⟩,by simp⟩
        · simp [graphValue,hik,hkj2]
      · apply sat_of_literal G (lit := (Atom.q2 i j k,true))
        · apply List.mem_append.mpr
          right
          exact List.mem_flatMap.mpr ⟨k,(mem_middle i j k).mpr ⟨hki,hkj⟩,by simp⟩
        · simp [graphValue,hjk,hki2]
  · apply sat_of_literal G (lit := (d3Var i j,false))
    · simp
    · have hf : graphValue G (d3Var i j) ≠ true := fun ht => h ((value_d3 G i j).mp ht)
      simpa using hf

/-- A one-way implication clause is satisfied by the actual auxiliary
witness whenever the auxiliary implies its consequent. -/
theorem implication_sat (x y : Atom n)
    (h : graphValue G x = true → graphValue G y = true) :
    CNF.Clause.Sat (graphValue G) (.ofLiterals [(x,false),(y,true)]) := by
  by_cases hx : graphValue G x = true
  · apply sat_of_literal G (lit := (y,true))
    · simp
    · exact h hx
  · apply sat_of_literal G (lit := (x,false))
    · simp
    · simpa using hx

theorem p_imp_sat (i j k : Fin n) :
    CNF.Clause.Sat (graphValue G) (.ofLiterals [(.p i j k,false),(aVar i k,true)]) ∧
    CNF.Clause.Sat (graphValue G) (.ofLiterals [(.p i j k,false),(aVar k j,true)]) := by
  constructor <;> apply implication_sat G <;> intro h
  · have hh : G.Adj i k ∧ G.Adj k j := by simpa [graphValue] using h
    exact (value_a G i k).mpr hh.1
  · have hh : G.Adj i k ∧ G.Adj k j := by simpa [graphValue] using h
    exact (value_a G k j).mpr hh.2

theorem q_imp_sat (i j k : Fin n) :
    CNF.Clause.Sat (graphValue G) (.ofLiterals [(.q i j k,false),(aVar i k,true)]) ∧
    CNF.Clause.Sat (graphValue G) (.ofLiterals [(.q i j k,false),(d2Var k j,true)]) := by
  constructor <;> apply implication_sat G <;> intro h
  · have hh : G.Adj i k ∧ Close2 G k j := by simpa [graphValue] using h
    exact (value_a G i k).mpr hh.1
  · have hh : G.Adj i k ∧ Close2 G k j := by simpa [graphValue] using h
    exact (value_d2 G k j).mpr hh.2

theorem q2_imp_sat (i j k : Fin n) :
    CNF.Clause.Sat (graphValue G) (.ofLiterals [(.q2 i j k,false),(aVar j k,true)]) ∧
    CNF.Clause.Sat (graphValue G) (.ofLiterals [(.q2 i j k,false),(d2Var k i,true)]) := by
  constructor <;> apply implication_sat G <;> intro h
  · have hh : G.Adj j k ∧ Close2 G k i := by simpa [graphValue] using h
    exact (value_a G j k).mpr hh.1
  · have hh : G.Adj j k ∧ Close2 G k i := by simpa [graphValue] using h
    exact (value_d2 G k i).mpr hh.2

theorem nofarClause_sat (a b c d : Fin n) (hn : ¬ HasFarEdges G 4)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    CNF.Clause.Sat (graphValue G) (nofarClause a b c d) := by
  unfold nofarClause
  by_cases hab : G.Adj a b
  · by_cases hcd : G.Adj c d
    · rcases nofar_close3 G hn hab hcd hac had hbc hbd with h | h | h | h
      · apply sat_of_literal G (lit := (d3Var a c,true))
        · simp
        · exact (value_d3 G a c).mpr h
      · apply sat_of_literal G (lit := (d3Var a d,true))
        · simp
        · exact (value_d3 G a d).mpr h
      · apply sat_of_literal G (lit := (d3Var b c,true))
        · simp
        · exact (value_d3 G b c).mpr h
      · apply sat_of_literal G (lit := (d3Var b d,true))
        · simp
        · exact (value_d3 G b d).mpr h
    · apply sat_of_literal G (lit := (aVar c d,false))
      · simp
      · have hf : graphValue G (aVar c d) ≠ true := fun ht => hcd ((value_a G c d).mp ht)
        simpa using hf
  · apply sat_of_literal G (lit := (aVar a b,false))
    · simp
    · have hf : graphValue G (aVar a b) ≠ true := fun ht => hab ((value_a G a b).mp ht)
      simpa using hf

/-- These are exactly the support and disjoint-edge clause schemas in
the graph-distance layer of sat934.py, without the counter and BFS clauses. -/
inductive DistanceClause (n : ℕ) : CNF.Clause (Atom n) → Prop where
  | support2 (i j : Fin n) : DistanceClause n (d2Support i j)
  | support3 (i j : Fin n) : DistanceClause n (d3Support i j)
  | pLeft (i j k : Fin n) : DistanceClause n (.ofLiterals [(.p i j k,false),(aVar i k,true)])
  | pRight (i j k : Fin n) : DistanceClause n (.ofLiterals [(.p i j k,false),(aVar k j,true)])
  | qLeft (i j k : Fin n) : DistanceClause n (.ofLiterals [(.q i j k,false),(aVar i k,true)])
  | qRight (i j k : Fin n) : DistanceClause n (.ofLiterals [(.q i j k,false),(d2Var k j,true)])
  | q2Left (i j k : Fin n) : DistanceClause n (.ofLiterals [(.q2 i j k,false),(aVar j k,true)])
  | q2Right (i j k : Fin n) : DistanceClause n (.ofLiterals [(.q2 i j k,false),(d2Var k i,true)])
  | nofar (a b c d : Fin n) : a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      DistanceClause n (nofarClause a b c d)

/-- A counterexample's graph assignment satisfies every finite conjunction
of these distance clauses, independent of generation order or duplicates. -/
theorem distance_clauses_sat (hn : ¬ HasFarEdges G 4)
    (F : CNF (Atom n)) (hF : ∀ c ∈ F, DistanceClause n c) :
    CNF.Sat (graphValue G) F := by
  apply CNF.sat_of_all_mem_sat
  intro c hc
  cases hF c hc with
  | support2 i j => exact d2Support_sat G i j
  | support3 i j => exact d3Support_sat G i j
  | pLeft i j k => exact (p_imp_sat G i j k).1
  | pRight i j k => exact (p_imp_sat G i j k).2
  | qLeft i j k => exact (q_imp_sat G i j k).1
  | qRight i j k => exact (q_imp_sat G i j k).2
  | q2Left i j k => exact (q2_imp_sat G i j k).1
  | q2Right i j k => exact (q2_imp_sat G i j k).2
  | nofar a b c d hac had hbc hbd => exact nofarClause_sat G a b c d hn hac had hbc hbd

/-- The native LRAT checker can refute a typed CNF when a concrete
atom numbering is injective, and the exact relabelled formula checks.
This is conditional, and does not claim a certificate for #934. -/
theorem certified_unsat_of_relabel {F : CNF (Atom n)}
    (r : Atom n → Nat) (hr : Function.Injective r) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hc : Std.Tactic.BVDecide.LRAT.check proof (F.relabel r) = true) : F.Unsat := by
  have hu : (F.relabel r).Unsat := Std.Tactic.BVDecide.LRAT.check_sound proof _ hc
  exact (CNF.unsat_relabel_iff (fun _ _ h => hr h)).mp hu

#print axioms close3_of_edist_lt_four
#print axioms nofar_close3
#print axioms value_a
#print axioms value_d2
#print axioms value_d3
#print axioms d2Support_sat
#print axioms d3Support_sat
#print axioms p_imp_sat
#print axioms q_imp_sat
#print axioms q2_imp_sat
#print axioms nofarClause_sat
#print axioms distance_clauses_sat
#print axioms certified_unsat_of_relabel
end Erdos934Subcubic.SAT
