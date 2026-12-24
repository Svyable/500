/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from Svyable/500 #470 at 95508fe9e9b162394536cbb167a2fe36cf6b8a01.
-/
module

public import Changes
public import Analytic

@[expose] public noncomputable section
open Filter Finset Nat
open scoped Classical
namespace Escape

/-- Chen, Theorem 1.1. The summand 2^k has strictly positive exponent.
The two zero-density sets are independent. -/
theorem chen {ι : Type} [Fintype ι] (a d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (S W : Set ℕ) (hs : Sparse S) (hw : Sparse W) :
    ¬ ∀ n, ChenU n ∨ n ∈ S ↔ (∃ i, Ray (a i) (d i) n) ∨ n ∈ W := by
  apply refute energy supply ChenU _ (fun _ h => h.2) a d hd S W hs hw
  rintro n ⟨ho,h⟩
  refine ⟨ho,?_⟩
  rintro ⟨k,p,_,hp,e⟩
  exact h ⟨k,p,hp,e⟩

/-- The convention used in Formal Conjectures allows exponent zero. -/
theorem chenZero {ι : Type} [Fintype ι] (a d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (S W : Set ℕ) (hs : Sparse S) (hw : Sparse W) :
    ¬ ∀ n, U n ∨ n ∈ S ↔ (∃ i, Ray (a i) (d i) n) ∨ n ∈ W := by
  apply refute energy supply U (fun _ h => h) _ a d hd S W hs hw
  rintro n hu ⟨k,p,_,hp,e⟩
  exact hu.2 ⟨k,p,hp,e⟩

theorem uniformDefect (d : ℕ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ → Prop,
      c * X ≤ ((mistakes d X P).card : ℝ) :=
  obstruction energy supply d hd

/-- Every positive step has a positive density of directed changes,
already in the single residue class -1. -/
theorem directedChanges (d : ℕ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * X ≤ (((Ioc (X/2) (2*X)).filter fun m =>
        d ∣ m+1 ∧ U m ∧ ¬ U (m+d)).card : ℝ) :=
  switches energy supply d hd

#print axioms energy
#print axioms supply
#print axioms chen
#print axioms chenZero
#print axioms uniformDefect
#print axioms directedChanges

end Escape
