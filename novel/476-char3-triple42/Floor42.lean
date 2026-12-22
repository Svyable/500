import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Rota rank six, characteristic three: orbit arithmetic for floor 42

A triple repartition is `π : Fin 6 → Equiv.Perm (Fin 3)`.  Relabelling
the three new bases by `τ` sends `π i` to `τ.trans (π i)`; validity
(all three new-basis determinants nonzero) is invariant under this
action.  Every orbit has a unique representative with `π 0 = 1`, and
the orbit size is `|S₃| = 6`.  Hence the total valid count is six
times the representative count: the floor-42 conjecture (nonconstant
count at least `42`, total at least `48`) is exactly the statement
that there are at least `8` representatives, i.e. at least `7`
nonconstant orbits — the form encoded by `gen_cnf.py` (bound `6`
nonconstant orbits for a counterexample).

Scope, exact: this is orbit arithmetic only.  It does not prove the
floor; see the README for the exact restricted classes and the SAT
wall.
-/

namespace Floor42

/-- Triple repartitions: one permutation of the three source bases
per colour. -/
abbrev Pi6 := Fin 6 → Equiv.Perm (Fin 3)

/-- Relabel the new bases by `τ`. -/
def shift (π : Pi6) (τ : Equiv.Perm (Fin 3)) : Pi6 :=
  fun i => τ.trans (π i)

/-- Total valid count is six times the count of representatives
with `π 0 = 1`, for any validity predicate invariant under
relabelling. -/
theorem card_valid_eq_six_mul_card_reps
    {Valid : Pi6 → Prop} [DecidablePred Valid]
    [DecidablePred (fun π => Valid π ∧ π 0 = 1)]
    (hinv : ∀ (π : Pi6) (τ : Equiv.Perm (Fin 3)),
      Valid (shift π τ) ↔ Valid π) :
    Fintype.card {π // Valid π} =
      6 * Fintype.card {π // Valid π ∧ π 0 = 1} := by
  have e : {π // Valid π} ≃
      {π // Valid π ∧ π 0 = 1} × Equiv.Perm (Fin 3) := {
    toFun := fun π =>
      (⟨shift π.1 (π.1 0).symm,
        ⟨(hinv π.1 (π.1 0).symm).mpr π.2, by
          ext x
          simp [shift]⟩⟩,
       π.1 0)
    invFun := fun x =>
      ⟨shift x.1.1 x.2, (hinv x.1.1 x.2).mpr x.1.2.1⟩
    left_inv := fun π => by
      apply Subtype.ext
      funext i
      ext x
      simp [shift]
    right_inv := fun x => by
      obtain ⟨⟨ρ, hρ, hρ0⟩, τ⟩ := x
      apply Prod.ext
      · apply Subtype.ext
        funext i
        ext x
        simp [shift, hρ0, Equiv.Perm.one_def]
      · ext x
        simp [shift, hρ0, Equiv.Perm.one_def] }
  rw [Fintype.card_congr e, Fintype.card_prod]
  have hperm : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    rfl
  rw [hperm, Nat.mul_comm]

/-- Below-floor form: total at most `42` iff at most `7`
representatives (the constant representative plus at most `6`
nonconstant orbits, as encoded in the CNF). -/
theorem total_le_42_iff_reps_le_7
    {Valid : Pi6 → Prop} [DecidablePred Valid]
    [DecidablePred (fun π => Valid π ∧ π 0 = 1)]
    (hinv : ∀ (π : Pi6) (τ : Equiv.Perm (Fin 3)),
      Valid (shift π τ) ↔ Valid π) :
    Fintype.card {π // Valid π} ≤ 42 ↔
      Fintype.card {π // Valid π ∧ π 0 = 1} ≤ 7 := by
  rw [card_valid_eq_six_mul_card_reps hinv]
  omega

/-- Floor form: at least `8` representatives gives total at
least `48`, i.e. nonconstant count at least `42` once the six
constant repartitions are accounted for. -/
theorem total_ge_48_of_reps_ge_8
    {Valid : Pi6 → Prop} [DecidablePred Valid]
    [DecidablePred (fun π => Valid π ∧ π 0 = 1)]
    (hinv : ∀ (π : Pi6) (τ : Equiv.Perm (Fin 3)),
      Valid (shift π τ) ↔ Valid π)
    (h : 8 ≤ Fintype.card {π // Valid π ∧ π 0 = 1}) :
    48 ≤ Fintype.card {π // Valid π} := by
  rw [card_valid_eq_six_mul_card_reps hinv]
  omega

#print axioms card_valid_eq_six_mul_card_reps
#print axioms total_le_42_iff_reps_le_7
#print axioms total_ge_48_of_reps_ge_8

end Floor42
