module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.Finite.Basic
public import EveryOdd
public import Rota

public section

namespace RotaBasisConjecture

/-- Online Rota in dimension $p+1$ over any field of odd prime characteristic $p$.
Play starts with no rows placed. The placeholder matrices and permutations
are overwritten on arrival. -/
theorem rota_basis_conjecture.variants.online_prime_add_one {K : Type*} [Field K] {p : ℕ}
    [CharP K p] (hp : p.Prime) (h : 2 < p) :
    PrimeRota.Wins (p + 1) ∅
      (fun _ => (1 : Matrix (Option (ZMod p)) (Option (ZMod p)) K)) (fun _ => 1) := by
  letI : Fact p.Prime := ⟨hp⟩
  exact PrimeRota.Two.no_lookahead K h

/-- In dimension $p+1$ over any field of prime characteristic $p$, each row of a
square array of bases can be permuted so that every column is a basis. -/
theorem rota_basis_conjecture.variants.prime_add_one {K V : Type*} [Field K] {p : ℕ}
    [CharP K p] [AddCommGroup V] [Module K V] (hp : p.Prime) (hV : Module.finrank K V = p + 1)
    (B : Fin (p + 1) → Fin (p + 1) → V) (hB : ∀ i, LinearIndependent K (B i)) :
    ∃ σ : Fin (p + 1) → Equiv.Perm (Fin (p + 1)),
      ∀ j, LinearIndependent K fun i ↦ B i (σ i j) := by
  exact PrimeRota.prime_add_one hp hV B hB

end RotaBasisConjecture
