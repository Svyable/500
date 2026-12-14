import Threshold

namespace RotaRankThree
open Matrix Equiv

abbrev J := Fin 3

/-- The three displayed rows are the vectors placed in output column i. -/
def Allowed {R : Type*} [CommRing R] (A B C : Matrix J J R) (b c : Perm J) : Prop :=
  ∀ i, IsUnit (Matrix.of ![A i, B (b i), C (c i)]).det

/-- Choose the entire menu before seeing the third basis. -/
def HasMenu (R : Type*) [CommRing R] (n : ℕ) : Prop :=
  ∀ A B : Matrix J J R, IsUnit A.det → IsUnit B.det →
    ∃ S : Finset (Perm J), S.card ≤ n ∧ ∀ C : Matrix J J R, IsUnit C.det →
      ∃ b ∈ S, ∃ c : Perm J, Allowed A B C b c

/-- A nonzero ring admits a menu exactly at these budgets. -/
theorem exact_menu_threshold (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    HasMenu R n ↔ IsLocalRing R ∧ 0 < n ∧
      (4 ≤ n ∨ ∃ loc : IsLocalRing R, letI := loc
                Function.Injective (fun x : IsLocalRing.ResidueField R => x ^ (3 : ℕ))) := by
  change PrimeRota.Rings.Menu R n ↔ _
  rw [PrimeRota.Rings.menu_iff, PrimeRota.Rings.rank3_online]
  simp only [PrimeRota.Three.Cubic]

end RotaRankThree

#print axioms RotaRankThree.exact_menu_threshold
