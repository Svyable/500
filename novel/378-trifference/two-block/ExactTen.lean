import Assembly
import M2
import M3
import M4
import M5

namespace Trifference.ThreeBlock
open Finset

theorem matrix_tables : Matrix.Tables := by
  intro d lo hi
  have cases : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact Matrix.cover2
  · exact Matrix.cover3
  · exact Matrix.cover4
  · exact Matrix.cover5

/-- Every triple-separating set of distinct words over three ten-element
alphabets has at most 44 elements. -/
theorem ten_bound_44 {W : Type*} {s : Finset W} {a b c : W → Fin 10}
    (h : Separates s a b c) (f : Faithful s a b c) : s.card ≤ 44 :=
  ten_from_tables matrix_tables h f

/-- Exact heterogeneous perfect hashing number for the 10 × 10 × 10 box. -/
theorem exact_ten : IsGreatest {n : ℕ | ∃ a b c : Fin n → Fin 10,
    Separates univ a b c ∧ Faithful univ a b c} 44 := by
  refine ⟨ten_lower_44,?_⟩
  rintro n ⟨a,b,c,h,f⟩
  simpa using ten_bound_44 h f

#print axioms ten_bound_44
#print axioms exact_ten
end Trifference.ThreeBlock
