import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Signed row placements with a linear operator in every cell. -/
namespace ThreeMarks
open Matrix Finset Equiv

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [CommRing K]
abbrev Board (I : Type) := I → Perm I
abbrev Cells (I : Type) (K : Type*) := I → I → Matrix I I K

def sg (K : Type*) [CommRing K] (p : Board I) : K :=
  ∏ i, ((Perm.sign (p i) : ℤ) : K)

def col (G : Cells I K) (p : Board I) (j : I) : Matrix I I K :=
  of fun x i => G i j (p i j) x

def placed (G : Cells I K) : K :=
  ∑ p : Board I, sg K p * ∏ j, (col G p j).det

def dualCol (G : Cells I K) (q : Board I) (i : I) : Matrix I I K :=
  of fun x j => G i j x (q j i)

lemma expand (G : Cells I K) :
    placed G = ∑ p : Board I, ∑ q : Board I,
      sg K p * sg K q * ∏ i, ∏ j, G i j (p i j) (q j i) := by
  unfold placed
  refine sum_congr rfl fun p _ => ?_
  simp only [det_apply', col, of_apply, prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [prod_mul_distrib, ← mul_assoc, prod_comm (f := fun j i => G i j (p i j) (q j i))]
  rfl

lemma exchange (G : Cells I K) :
    placed G = ∑ q : Board I, sg K q * ∏ i, (dualCol G q i).det := by
  rw [expand, sum_comm]
  refine sum_congr rfl fun q _ => ?_
  simp only [det_apply', dualCol, of_apply, prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [prod_mul_distrib, ← mul_assoc, mul_comm (sg K p)]
  rfl

/-- All changes of input frame factor out of the alternating sum. -/
theorem transfer (B : I → Matrix I I K) (G : Cells I K) :
    placed (fun i j => B i * G i j) = (∏ i, (B i).det) * placed G := by
  have e (q : Board I) (i : I) :
      dualCol (fun i j => B i * G i j) q i = B i * dualCol G q i := by
    ext x j
    simp only [dualCol, of_apply, Matrix.mul_apply]
  rw [exchange, exchange, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [e, det_mul, prod_mul_distrib]
  rw [mul_left_comm]

/-- A mask may delete an entry but cannot invent a new one. -/
theorem extract (B : I → Matrix I I K) (G : Cells I K)
    (mask : ∀ i j a, (B i * G i j) a = B i a ∨ (B i * G i j) a = 0)
    (nonzero : (∏ i, (B i).det) * placed G ≠ 0) :
    ∃ p : Board I, ∀ j, (col (fun i _ => B i) p j).det ≠ 0 := by
  rw [← transfer, placed] at nonzero
  obtain ⟨p, _, hp⟩ := exists_ne_zero_of_sum_ne_zero nonzero
  refine ⟨p, fun j => ?_⟩
  have hj : (col (fun i j => B i * G i j) p j).det ≠ 0 := by
    intro h
    exact hp (by rw [prod_eq_zero (mem_univ j) h, mul_zero])
  have eq : col (fun i j => B i * G i j) p j = col (fun i _ => B i) p j := by
    ext x i
    rcases mask i j (p i j) with hi | hi
    · exact congrFun hi x
    · exact (hj (det_eq_zero_of_column_eq_zero i (fun y => congrFun hi y))).elim
  rwa [eq] at hj

end ThreeMarks
#print axioms ThreeMarks.transfer
#print axioms ThreeMarks.extract
