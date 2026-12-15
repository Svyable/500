import TwoImages
import LatinReply
import StarNorm
import MovingCount

/-! Every placement missing the center of a star has nonzero signed score. -/
namespace Branching.Four
open ThreeMarks PrimeRota PrimeRota.Two Equiv Finset Matrix
open scoped Classical
local notation "J" => Fin 4
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

set_option maxHeartbeats 800000 in
private theorem evaluate_nine (X : Matrix J J K) :
    (∑ n : Fin 9, ∏ i : J, X (swap (0:J) 1 i) (images n i)) = moving X := by
  simp [Fin.sum_univ_succ,Fin.prod_univ_succ,images,swap_apply_def,moving]
  ring

private theorem reindex_inverse (B Y : Matrix I I K) (mul : B * Y = 1)
    (v u : J ≃ I) : B.submatrix v u * Y.submatrix u v = 1 := by
  ext j k
  rw [Matrix.mul_apply]
  simp only [Matrix.submatrix_apply]
  rw [Equiv.sum_comp u (fun i => B (v j) i * Y i (v k)),← Matrix.mul_apply,mul]
  simp [Matrix.one_apply]

variable [CharP K 3]

/-- Given a placement missing the center, choose the first two slots to be
the central slot and the preimage of the central label. Number the labels
by the placement, swapping the first two. This turns the placement into
the transposition (0 1) without changing the prescribed first basis. -/
theorem star_reply (size : Fintype.card I = 4) {a b : I} (ab : a ≠ b)
    (B Y : Matrix I I K) (by' : B * Y = 1) (yb : Y * B = 1)
    (x i : I) (star : ∀ y j, B y j * Y j y = if y = x ∨ j = i then 1 else -1)
    (r : Perm I) (miss : r i ≠ x) : placed (couple a b 1 B r) ≠ 0 := by
  have ne : i ≠ r.symm x := fun h => miss (by rw [h,r.apply_symm_apply])
  obtain ⟨u,u0,u1⟩ := PrimeRota.Two.Four.pick size i (r.symm x) ne
  let v := (swap (0:J) 1).trans (u.trans r)
  have v0 : v 0 = x := by simp [v,u1]
  let X := B.submatrix v u
  let Z := Y.submatrix u v
  have frame : ∀ y j, X y j * Z j y = if y = 0 ∨ j = 0 then 1 else -1 := by
    intro y j
    change B (v y) (u j) * Y (u j) (v y) = _
    rw [star]
    simp only [← v0,← u0, v.injective.eq_iff,u.injective.eq_iff]
  have nz := moving_ne_zero X Z (reindex_inverse B Y by' v u)
    (reindex_inverse Y B yb u v) frame
  rw [framed_score u ab]
  apply mul_ne_zero
  · rcases Int.units_eq_one_or (Perm.sign r) with t | t <;> simp [t]
  have pos (j : J) : v (swap 0 1 j) = r (u j) := by simp [v]
  rw [← evaluate_nine X] at nz
  simpa only [X,Matrix.submatrix_apply,pos] using nz

/-- The 18 permutations missing the star's center are all supported. -/
theorem star_eighteen (size : Fintype.card I = 4) {a b : I} (ab : a ≠ b)
    (B : Matrix I I K) (nb : B.det ≠ 0) (x i : I)
    (star : ∀ y j, B y j * B⁻¹ j y = if y = x ∨ j = i then 1 else -1) :
    18 ≤ (scored a b B).card := by
  rw [← moving_count size x i]
  apply card_le_card
  intro r hr
  have unit := isUnit_iff_ne_zero.mpr nb
  exact mem_filter.mpr ⟨mem_univ _,star_reply size ab B B⁻¹ (mul_nonsing_inv B unit)
    (nonsing_inv_mul B unit) x i star r (mem_filter.mp hr).2⟩

end Branching.Four
#print axioms Branching.Four.star_reply
#print axioms Branching.Four.star_eighteen
