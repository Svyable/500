import StarAlgebra

/-! Row and column normalization of the exceptional rank-four transition. -/
namespace Branching.Four

local notation "J" => Fin 4
variable {K : Type*} [Field K]

/-- The unsigned derangement sum for the order interchanging 0 and 1.
Each monomial uses every row and every column exactly once. -/
def moving (X : Matrix J J K) : K :=
  X 0 0 * X 1 1 * X 2 3 * X 3 2 +
  X 0 2 * X 1 1 * X 2 3 * X 3 0 +
  X 0 3 * X 1 1 * X 2 0 * X 3 2 +
  X 0 3 * X 1 2 * X 2 1 * X 3 0 +
  X 0 0 * X 1 2 * X 2 3 * X 3 1 +
  X 0 3 * X 1 2 * X 2 0 * X 3 1 +
  X 0 0 * X 1 3 * X 2 1 * X 3 2 +
  X 0 2 * X 1 3 * X 2 1 * X 3 0 +
  X 0 2 * X 1 3 * X 2 0 * X 3 1

private def scaled (X : Matrix J J K) (u v : J → K) : Matrix J J K :=
  Matrix.of fun i j => u i * X i j * v j

set_option maxHeartbeats 1200000 in
private theorem moving_scaled (X : Matrix J J K) (u v : J → K) :
    moving (scaled X u v) =
      (u 0 * u 1 * u 2 * u 3 * v 0 * v 1 * v 2 * v 3) * moving X := by
  simp only [moving, scaled, Matrix.of_apply]
  ring

private theorem scaled_mul {X Y : Matrix J J K} {u v u' v' : J → K}
    (xy : X * Y = 1) (hu : ∀ i, u i * u' i = 1) (hv : ∀ j, v j * v' j = 1) :
    scaled X u v * scaled Y v' u' = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  calc
    _ = u i * (∑ k, X i k * Y k j) * u' j := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro k _
      simp only [scaled, Matrix.of_apply]
      calc
        _ = u i * (X i k * Y k j) * u' j * (v k * v' k) := by ring
        _ = _ := by rw [hv, mul_one]
    _ = _ := by
      rw [← Matrix.mul_apply, xy, Matrix.one_apply]
      by_cases h : i = j
      · subst j
        simp [hu]
      simp [h]

/-- The star prescribes inverse pairs along row zero and column zero.
They give diagonal factors normalizing both matrices without any division. -/
theorem star_normalize (X Y : Matrix J J K) (xy : X * Y = 1) (yx : Y * X = 1)
    (star : ∀ y j, X y j * Y j y = if y = 0 ∨ j = 0 then 1 else -1) :
    ∃ (M N : Matrix J J K) (c : K), M * N = 1 ∧ N * M = 1 ∧
      (∀ y j, M y j * N j y = if y = 0 ∨ j = 0 then 1 else -1) ∧
      (∀ j, M 0 j = 1) ∧ (∀ i, M i 0 = 1) ∧
      moving M = c * moving X := by
  have row (j : J) : X 0 j * Y j 0 = 1 := by simp [star]
  have col (i : J) : X i 0 * Y 0 i = 1 := by simp [star]
  let u := fun i => Y 0 i
  let v := fun j => X 0 0 * Y j 0
  let u' := fun i => X i 0
  let v' := fun j => Y 0 0 * X 0 j
  let M := scaled X u v
  let N := scaled Y v' u'
  have hu (i : J) : u i * u' i = 1 := by rw [mul_comm]; exact col i
  have hv (j : J) : v j * v' j = 1 := by
    calc
      _ = (X 0 0 * Y 0 0) * (X 0 j * Y j 0) := by unfold v v'; ring
      _ = 1 := by rw [row, row, one_mul]
  have paired (i j : J) : M i j * N j i = if i = 0 ∨ j = 0 then 1 else -1 := by
    calc
      _ = X i j * Y j i * (u i * u' i) * (v j * v' j) := by
        simp only [M, N, scaled, Matrix.of_apply]
        ring
      _ = _ := by rw [hu, hv, mul_one, mul_one, star]
  have mr (j : J) : M 0 j = 1 := by
    calc
      _ = (X 0 0 * Y 0 0) * (X 0 j * Y j 0) := by
        simp only [M, scaled, Matrix.of_apply, u, v]
        ring
      _ = 1 := by rw [row, row, one_mul]
  have mc (i : J) : M i 0 = 1 := by
    change u i * u' i * (X 0 0 * Y 0 0) = 1
    rw [hu, row, one_mul]
  exact ⟨M, N, _, scaled_mul xy hu hv,
    scaled_mul yx (fun j => (mul_comm _ _).trans (hv j)) (fun i => (mul_comm _ _).trans (hu i)),
    paired, mr, mc, moving_scaled X u v⟩

variable [CharP K 3]

/-- The nine-term unsigned sum cannot vanish on an arbitrary star transition. -/
theorem moving_ne_zero (X Y : Matrix J J K) (xy : X * Y = 1) (yx : Y * X = 1)
    (star : ∀ y j, X y j * Y j y = if y = 0 ∨ j = 0 then 1 else -1) :
    moving X ≠ 0 := by
  obtain ⟨M,N,c,mn,nm,s,mr,mc,scale⟩ := star_normalize X Y xy yx star
  have val : moving M = -1 := by
    simpa only [moving, mr, mc, one_mul, mul_one] using normalized_star M N mn nm mr mc s
  intro h
  rw [h, mul_zero, val] at scale
  exact neg_ne_zero.mpr one_ne_zero scale

end Branching.Four

#print axioms Branching.Four.star_normalize
#print axioms Branching.Four.moving_ne_zero
