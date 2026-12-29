import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! Ordinary regular tree resolution, recording the law of the input label
of a uniformly branched path. The index A lists unavailable pivots. -/
namespace Fair
open Finset
noncomputable section
abbrev Clause (V : Type) := Finset (V × Bool)
def supp {V : Type} [DecidableEq V] (L : Clause V) := L.image Prod.fst
def point {C : Type} [DecidableEq C] (c : C) (i : C) : ℝ := if i = c then 1 else 0
def avg {C : Type} (p q : C → ℝ) (c : C) : ℝ := (p c + q c) / 2

inductive Derives {V C : Type} [DecidableEq V] [DecidableEq C] (F : C → Clause V) :
    Finset V → Clause V → (C → ℝ) → Prop where
  | leaf (A : Finset V) (c : C) : Derives F A (F c) (point c)
  | step {A : Finset V} {v : V} {L R : Clause V} {p q : C → ℝ}
      (fresh : v ∉ A) (clean : v ∉ supp (L ∪ R))
      (left : Derives F (insert v A) (insert (v,true) L) p)
      (right : Derives F (insert v A) (insert (v,false) R) q) :
      Derives F A (L ∪ R) (avg p q)

def score {V C : Type} [DecidableEq V] [Fintype V] [Fintype C]
    (F : C → Clause V) (p : C → ℝ) : ℝ :=
  (1 + ∑ v : V, Real.sqrt (∑ i : C, if v ∈ supp (F i) then p i else 0)) /
    (∑ i, Real.sqrt (p i))

def Minimal {V C : Type} (F : C → Clause V) : Prop :=
  (∀ a : V → Bool, ∃ c : C, ∀ l ∈ F c, a l.1 ≠ l.2) ∧
  ∀ c : C, ∃ a : V → Bool, ∀ d : C, d ≠ c → ∃ l ∈ F d, a l.1 = l.2

abbrev Var (m k : ℕ) := Fin m ⊕ (Fin m × Fin k)
abbrev Idx (m k : ℕ) := Option (Var m k)
variable {m k : ℕ}
abbrev y (i : Fin m) : Var m k := .inl i
abbrev x (i : Fin m) (j : Fin k) : Var m k := .inr (i,j)
abbrev big (i : Fin m) : Idx m k := some (.inl i)
abbrev edge (i : Fin m) (j : Fin k) : Idx m k := some (.inr (i,j))
def blocks (m k : ℕ) : Idx m k → Clause (Var m k)
  | none => univ.image fun i => (y i, true)
  | some (.inl i) => univ.image fun j => (x i j, true)
  | some (.inr (i,j)) => {(y i,false), (x i j,false)}
end
end Fair
