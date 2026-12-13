import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.MvPolynomial.Eval

/-! A determinant witness for two future bases. Summing just the even
permutations avoids the factor of two in the full alternating sum. -/
namespace LastPair
open Matrix Equiv Finset
variable {I : Type} [Fintype I] [DecidableEq I]
variable {R : Type*} [CommRing R]

abbrev Mat (I : Type) (R : Type*) := Matrix I I R
def sign (R : Type*) [CommRing R] (p : Perm I) : R := ((Perm.sign p : ℤ) : R)
def normals (W : I → Mat I R) (X : Mat I R) (p : I → I) : Mat I R :=
  of fun t j => (X * W j) (p j) t
def half (W : I → Mat I R) (X : Mat I R) : R :=
  ∑ p : Perm I, if Perm.sign p = 1 then (normals W X p).det else 0
def full (W : I → Mat I R) (X : Mat I R) : R :=
  ∑ p : Perm I, sign R p * (normals W X p).det
def testMatrix (W : I → Mat I R) (q : Perm I) : Mat I R :=
  of fun x j => W j x (q j)

lemma swap_sums (W : I → Mat I R) (X : Mat I R) :
    full W X = ∑ q : Perm I, sign R q * (X * testMatrix W q).det := by
  unfold full
  simp only [det_apply', normals, of_apply, Matrix.mul_apply, testMatrix, mul_sum, sign]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by rw [mul_left_comm]

theorem full_change (W : I → Mat I R) (X : Mat I R) :
    full W X = X.det * full W 1 := by
  rw [swap_sums, swap_sums, mul_sum]
  exact sum_congr rfl fun q _ => by rw [one_mul, det_mul, mul_left_comm]

def missed (p : I → I) : Finset I := univ.filter fun i => ∀ j, p j ≠ i

lemma miss (p : I → I) : missed p = ∅ ↔ Function.Bijective p := by
  have e : missed p = ∅ ↔ Function.Surjective p := by
    simp [missed, Finset.ext_iff, Function.Surjective]
  rw [e, Function.Bijective, Finite.injective_iff_surjective, and_self]

lemma sieve (f : (I → I) → R) :
    (∑ p : Perm I, f p) =
    ∑ S : Finset I, (-1:R)^S.card *
      ∑ p : I → I, if (∀ i, p i ∉ S) then f p else 0 := by
  classical
  have cut (p : I → I) :
      ∑ S : Finset I, (-1:R)^S.card * (if (∀ i, p i ∉ S) then f p else 0) =
      if Function.Bijective p then f p else 0 := by
    have a (S : Finset I) : (∀ i, p i ∉ S) ↔ S ⊆ missed p := by
      simp only [missed, subset_iff, mem_filter, mem_univ, true_and]
      exact ⟨fun h x hx j eq => h j (eq.symm ▸ hx), fun h j hj => h hj j rfl⟩
    have b : ∑ S ∈ (missed p).powerset, (-1:R)^S.card =
        if Function.Bijective p then (1:R) else 0 := by
      simpa [miss] using congrArg (Int.castRingHom R) (sum_powerset_neg_one_pow_card (x := missed p))
    have z : univ.filter (fun S => S ⊆ missed p) = (missed p).powerset := by ext; simp
    simp only [a, mul_ite, mul_zero, ← sum_filter, z, ← sum_mul, b, ite_mul, one_mul, zero_mul]
  conv_rhs => simp only [mul_sum]; rw [sum_comm]; simp only [cut, ← sum_filter]
  symm
  exact sum_bij (fun p h => Equiv.ofBijective p (mem_filter.mp h).2) (fun _ _ => mem_univ _)
    (fun _ _ _ _ h => congrArg DFunLike.coe h)
    (fun b _ => ⟨b, mem_filter.mpr ⟨mem_univ _, b.bijective⟩, Equiv.ext fun _ => rfl⟩)
    (fun _ _ => rfl)

def subvec (X : Mat I R) (S : Finset I) : I → R :=
  fun a => ∑ i, if i ∉ S then X i a else 0

def diag (W : I → Mat I R) (x : I → R) : Mat I R :=
  of fun t j => ∑ a, x a * W j a t

lemma subdet (W : I → Mat I R) (X : Mat I R) (S : Finset I) :
    (∑ p : I → I, if (∀ i, p i ∉ S) then (normals W X p).det else 0) =
    (diag W (subvec X S)).det := by
  have e (j t : I) : diag W (subvec X S) t j =
      ∑ i, (if i ∉ S then (1:R) else 0) * (X * W j) i t := by
    simp only [diag, subvec, of_apply, sum_mul, ite_mul, zero_mul, one_mul, Matrix.mul_apply]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [hi]
  conv_rhs =>
    rw [det_apply']
    simp only [e, prod_univ_sum, Fintype.piFinset_univ, mul_sum]
    rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [det_apply']
  simp only [prod_mul_distrib, prod_boole, mem_univ, forall_const, normals, of_apply]
  by_cases h : ∀ i, p i ∉ S <;> simp [h]

def Alt (W : I → Mat I R) : Prop := ∀ j x, ∑ t, (diag W x) t j * x t = 0

lemma singular [Nonempty I] [IsDomain R] (W : I → Mat I R) (h : Alt W) (x : I → R) :
    (diag W x).det = 0 := by
  by_cases e : x = 0
  · have z : diag W x = 0 := by ext; simp [diag,e]
    rw [z, det_zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  have k : (diag W x)ᵀ *ᵥ x = 0 := funext fun j => h j x
  rw [← det_transpose]
  exact det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors k (mem_nonZeroDivisors_of_ne_zero hi)

theorem twice [Nonempty I] [IsDomain R] (W : I → Mat I R) (h : Alt W) (X : Mat I R) :
    2 * half W X = full W X := by
  have z : (∑ p : Perm I, (normals W X p).det) = 0 := by
    rw [sieve (fun p => (normals W X p).det)]
    exact sum_eq_zero fun S _ => by rw [subdet, singular W h, mul_zero]
  calc
    _ = full W X + ∑ p : Perm I, (normals W X p).det := by
      rw [half, full, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      rcases Int.units_eq_one_or (Perm.sign p) with e|e <;> simp [e, sign, two_mul]
    _ = _ := by rw [z,add_zero]

end LastPair
