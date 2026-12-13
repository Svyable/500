import Orbits
import Link
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace ThreeMarks
open Matrix Finset
variable {K : Type*} [Field K] [CharP K 5]

theorem nonzero (count : Count) (B : D → M K) (hB : ∀ i, (B i).det ≠ 0) :
    ∃ a : D → D, placed (mark (proj B (fun i => (B i)⁻¹) a)) ≠ 0 := by
  let W := fun i => (B i)⁻¹
  have bw (i : D) : B i * W i = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hB i))
  have wb (i : D) : W i * B i = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hB i))
  have five : (5 : K) = 0 := by simpa using CharP.cast_eq_zero K 5
  have size : (Fintype.card D : K) = 1 := by
    rw [Fintype.card_fin]
    rw [show ((6 : ℕ) : K) = 5 + 1 by ring, five, zero_add]
  obtain ⟨i,j,k,hn⟩ := (triangle B W bw wb).exists_ne size
  let a : D → D := fun r => if r = 0 then i else if r = 1 then j else k
  refine ⟨a, ?_⟩
  change placed (mark (proj B W a)) ≠ 0
  rw [link B W count bw wb a]
  have hn' : (triangle B W bw wb).cubic (a 0) (a 1) (a 2) ≠ 0 := by
    simpa [a] using hn
  intro e
  apply hn'
  let x := (triangle B W bw wb).cubic (a 0) (a 1) (a 2)
  calc
    x = 2 * (829440 + 165888 * x) - 5 * (331776 + 66355 * x) := by ring
    _ = 0 := by rw [show 829440 + 165888 * x = 0 from e, five]; ring

/-- The rank-six vector instance of Rota follows from the finite tensor count. -/
theorem rota (counts : Sixteen) (B : D → M K) (hB : ∀ i, (B i).det ≠ 0) :
    ∃ p : Board D, ∀ j, (Matrix.of fun x i => B i (p i j) x).det ≠ 0 := by
  obtain ⟨a,ha⟩ := nonzero (to_count counts) B hB
  have bw (i : D) : B i * (B i)⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hB i))
  exact extract B _ (mask B _ bw a) (mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => hB i) ha)

end ThreeMarks
#print axioms ThreeMarks.rota
