import Transfer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

namespace ThreeMarks
open Matrix Finset
abbrev D := Fin 6
abbrev Triple := D × D × D
abbrev M (K : Type*) := Matrix D D K

def key (p : Board D) : Triple := (p 0 0, p 1 1, p 2 2)
def hole (i j : D) := i = j ∧ i < 3
instance (i j : D) : Decidable (hole i j) := by unfold hole; infer_instance

def weight (p q : Board D) : ℤ :=
  sg ℤ p * sg ℤ q * ∏ i, ∏ j, if hole i j then 1 else (1 : M ℤ) (p i j) (q j i)

def coeff (u v : Triple) : ℤ :=
  ∑ p : Board D, ∑ q : Board D, if key p = u ∧ key q = v then weight p q else 0

def delta (u v : Triple) : ℤ := if v = u then 1 else 0

/-- A closed finite integer statement. No field or input frames occur. -/
def Count : Prop :=
  ∀ x y z : D, ∀ v : Triple,
    coeff (x,y,z) v = 829440 * delta (x,y,z) v + 165888 *
      (delta (y,x,z) v + delta (x,z,y) v + delta (z,y,x) v +
       delta (y,z,x) v + delta (z,x,y) v)

variable {K : Type*} [CommRing K]

def mark (T : D → M K) : Cells D K := fun i j => if hole i j then T i else 1

def eval3 (T : D → M K) (u v : Triple) : K :=
  T 0 u.1 v.1 * T 1 u.2.1 v.2.1 * T 2 u.2.2 v.2.2

lemma split_marks (T : D → M K) (p q : Board D) :
    sg K p * sg K q * (∏ i, ∏ j, mark T i j (p i j) (q j i)) =
    (weight p q : K) * eval3 T (key p) (key q) := by
  have aux (i j : D) :
      mark T i j (p i j) (q j i) =
      (if hole i j then (1 : K) else ((1 : M ℤ) (p i j) (q j i) : K)) *
      (if j = i then (if i < 3 then T i (p i i) (q i i) else 1) else 1) := by
    by_cases h : j = i
    · subst j
      by_cases e : i < 3 <;> simp [mark, hole, e, Matrix.one_apply]
    · simp [mark, hole, h, Ne.symm h, Matrix.one_apply]
  have oneprod (i : D) :
      ∏ j : D, (if j = i then (if i < 3 then T i (p i i) (q i i) else 1) else 1) =
      (if i < 3 then T i (p i i) (q i i) else 1) := by simp
  have ep : (∏ i : D, if i < 3 then T i (p i i) (q i i) else 1) =
      eval3 T (key p) (key q) := by
    simp [Fin.prod_univ_succ, eval3, key, mul_assoc]
  simp only [aux, prod_mul_distrib, oneprod, ep, weight, sg, Int.cast_mul,
    Int.cast_prod, Int.cast_ite, Int.cast_one, Int.cast_id, mul_assoc]

theorem tensor_expansion (T : D → M K) :
    placed (mark T) = ∑ u : Triple, ∑ v : Triple, (coeff u v : K) * eval3 T u v := by
  rw [expand]
  simp only [split_marks, coeff, Int.cast_sum, sum_mul]
  conv_rhs =>
    arg 2; ext u; rw [sum_comm]
  rw [sum_comm (f := fun u p => ∑ v : Triple, ∑ q : Board D,
    ((if key p = u ∧ key q = v then weight p q else 0 : ℤ) : K) * eval3 T u v)]
  refine sum_congr rfl fun p _ => ?_
  conv_rhs =>
    arg 2; ext u; rw [sum_comm]
  rw [sum_comm (f := fun u q => ∑ v : Triple,
    ((if key p = u ∧ key q = v then weight p q else 0 : ℤ) : K) * eval3 T u v)]
  refine sum_congr rfl fun q _ => ?_
  simp [ite_and, ite_mul]


private lemma pick (u : Triple) (f : Triple → K) :
    ∑ v, (delta u v : K) * f v = f u := by simp [delta]

theorem contract (h : Count) (T : D → M K) :
    placed (mark T) = ∑ u : Triple,
      let x := u.1
      let y := u.2.1
      let z := u.2.2
      829440 * eval3 T u u + 165888 *
        (eval3 T u (y,x,z) + eval3 T u (x,z,y) + eval3 T u (z,y,x) +
         eval3 T u (y,z,x) + eval3 T u (z,x,y)) := by
  rw [tensor_expansion]
  refine sum_congr rfl ?_
  rintro ⟨x,y,z⟩ _
  simp only [h x y z, Int.cast_add, Int.cast_mul, Int.cast_ofNat, add_mul, mul_assoc,
    sum_add_distrib, ← mul_sum, pick]

end ThreeMarks
#print axioms ThreeMarks.contract
