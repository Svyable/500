module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Rota's basis conjecture in dimension one greater than the characteristic

For odd primes the player places each row as soon as it arrives. An input matrix
lists the basis vectors as rows. The entry in column j of row i is the vector
with label σ i j. A completed column is tested by putting its vectors into a
matrix as columns. The offline theorem includes characteristic two.
-/

@[expose] public section

namespace PrimeRota

open Finset Matrix Function Equiv

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

/-- With n moves left, S records the rows already played, B their bases and σ their
permutations. A move reveals a fresh row and its basis. Its placement must be
chosen before any further move. At the end all rows must be present and every
column must be a basis. -/
def Wins : ℕ → Finset I → (I → Matrix I I K) → (I → Equiv.Perm I) → Prop
  | 0, S, B, σ => S = univ ∧ ∀ j, (Matrix.of fun x i => B i (σ i j) x).det ≠ 0
  | n+1, S, B, σ =>
      ∀ i ∉ S, ∀ A : Matrix I I K, A.det ≠ 0 →
      ∃ r : Perm I, Wins n (insert i S) (update B i A) (update σ i r)

end PrimeRota

namespace RotaBasisConjecture

/-- Online Rota in dimension $p+1$ over any field of odd prime characteristic $p$.
Play starts with no rows placed. The placeholder matrices and permutations
are overwritten on arrival. -/
theorem rota_basis_conjecture.variants.online_prime_add_one {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] (h : 2 < p) :
    PrimeRota.Wins (p + 1) ∅
      (fun _ => (1 : Matrix (Option (ZMod p)) (Option (ZMod p)) K)) (fun _ => 1) := by
  sorry

/-- In dimension $p+1$ over any field of prime characteristic $p$, each row of a
square array of bases can be permuted so that every column is a basis. -/
theorem rota_basis_conjecture.variants.prime_add_one {K V : Type*} [Field K] {p : ℕ}
    [CharP K p] [AddCommGroup V] [Module K V] (hp : p.Prime) (hV : Module.finrank K V = p + 1)
    (B : Fin (p + 1) → Fin (p + 1) → V) (hB : ∀ i, LinearIndependent K (B i)) :
    ∃ σ : Fin (p + 1) → Equiv.Perm (Fin (p + 1)),
      ∀ j, LinearIndependent K fun i ↦ B i (σ i j) := by
  sorry

end RotaBasisConjecture
