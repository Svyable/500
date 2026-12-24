module
public import Signed
@[expose] public section
open Finset
namespace Piles.Slice
variable {k : ℕ} {w X Y : Idx k → ℤ} {S B A U : ℤ}

theorem err_bound (L : Sweep X Y w S) (hs : 0 ≤ S)
    (sz : ∀ i, B ≤ 2*w i ∧ w i ≤ 2*B) (_bp : 0 < B) :
    ∑ y ∈ board S, err S B Y w y ≤
      1024*(B*holes w S + 8*(k:ℤ)*B*energy w B) := by
  unfold err variance
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,sum_gap L hs,sum_lines L]
  have h : ∑ i, w i*(w i-B)^2 ≤ 2*B*energy w B := by
    unfold energy
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (sz i).2 (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left h (Int.natCast_nonneg k)]

theorem err_pos (L : Sweep X Y w S) (hs : 0 ≤ S) (bp : 0 < B) (y) :
    B*gap S Y w y ≤ err S B Y w y := by
  have h := mul_nonneg bp.le (gap_nonneg L hs y)
  have v : 0 ≤ variance Y w B y := sum_nonneg fun _ _ => sq_nonneg _
  unfold err
  linarith only [h,mul_nonneg (Int.natCast_nonneg k) v]

def polarity (a : ℤ) : ℤ := if 0 ≤ a then 1 else -1

theorem directed {a b d : ℤ} (dp : 0 ≤ d) (hd : a ≤ b+d) :
    |a| ≤ polarity a*b + (b-a) + 2*d := by
  unfold polarity
  split <;> rw [abs_le] <;> omega

theorem reverse_directed {a b d : ℤ} (dp : 0 ≤ d) (hd : b ≤ a+d) :
    |a| ≤ polarity a*b + (a-b) + 2*d := by
  unfold polarity
  split <;> rw [abs_le] <;> omega

theorem compare_row (L : Sweep X Y w S) (M : Sweep Y X w S) (hs : 0 ≤ S)
    (sz : ∀ i, B ≤ 2*w i ∧ w i ≤ 2*B)
    (hS : S = k*B+A) (ha : 0 ≤ A) (hb : 16*A ≤ B) (bp : 0 < B)
    (hk : 0 < k) (ht : 6*U < B) (hu : A ≤ U)
    {z} (good : Good Y w S B U z) (y : ℤ) :
    B*variation Y w B z ≤
      4*(∑ x ∈ board S, polarity (fieldAt X Y w B x z)*fieldAt X Y w B x y)
      + 12*err S B Y w y + 12*B*gap S Y w z := by
  let f := fieldAt X Y w B
  let d := fun x => miss X Y w S B x y + miss X Y w S B x z
  have dp (x) : 0 ≤ d x := by
    unfold d miss
    split_ifs <;> omega
  have dm : ∑ x ∈ board S, d x = gap S Y w y*B + gap S Y w z*B := by
    unfold d
    rw [sum_add_distrib,miss_sum L hs,miss_sum L hs]
  have mass : B*variation Y w B z ≤ 2*∑ x ∈ board S, |f x z| := by
    unfold f variation
    rw [integrate L (fun t => |t|) (abs_zero) B z,mul_sum,mul_sum]
    apply sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_right (sz i).1 (abs_nonneg (w i-B))]
  have gn := mul_nonneg bp.le (gap_nonneg L hs z)
  have ref : |(∑ x ∈ board S, f x z)-B*A| ≤ B*gap S Y w z + U*variation Y w B z := by
    have hn := good_size L hs (B := B) (T := U) (by omega) ht (by omega) good
    have eq : (∑ x ∈ board S, f x z) = B*(A-gap S Y w z)+variance Y w B z := by
      unfold f
      rw [integrate L (fun t => t) rfl B z]
      simp_rw [show ∀ t : ℤ, t*(t-B) = B*(t-B)+(t-B)^2 by intro t; ring]
      rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,hn]
      unfold gap variance
      rw [hS]
      ring
    have v0 : 0 ≤ variance Y w B z := sum_nonneg fun _ _ => sq_nonneg _
    have v1 : variance Y w B z ≤ U*variation Y w B z := by
      unfold variance variation
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have h := tile_bound good hi
      rw [← sq_abs,sq]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr (by omega)) (abs_nonneg _)
    rw [eq,abs_le]
    constructor <;> linarith
  have tar := signed_sum L hs sz hS ha hb bp hk y
  rw [abs_le] at ref tar
  have tv := err_pos L hs bp y
  have gy := mul_nonneg bp.le (gap_nonneg L hs y)
  have vp : 0 ≤ variation Y w B z := sum_nonneg fun _ _ => abs_nonneg _
  have uv := mul_le_mul_of_nonneg_right ht.le vp
  change B*variation Y w B z ≤ 4*(∑ x ∈ board S, polarity (f x z)*f x y) + 12*err S B Y w y
    + 12*B*gap S Y w z
  change _ ≤ (∑ x ∈ board S, f x y)-B*A ∧ (∑ x ∈ board S, f x y)-B*A ≤ _ at tar
  rcases le_total y z with h|h
  · have p (x) (hx : x ∈ board S) : |f x z| ≤ polarity (f x z)*f x y +
        (f x y-f x z) + 2*d x := directed (dp x) (transport bp L M sz hx h)
    have t := sum_le_sum p
    rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,dm] at t
    linarith only [t,mass,tar,ref,tv,gy,gn,uv,mul_nonneg bp.le vp]
  · have p (x) (hx : x ∈ board S) : |f x z| ≤ polarity (f x z)*f x y +
        (f x z-f x y) + 2*d x := by
      apply reverse_directed (dp x)
      unfold d
      rw [add_comm (miss _ _ _ _ _ _ _)]
      exact transport bp L M sz hx h
    have t := sum_le_sum p
    rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,dm] at t
    linarith only [t,mass,tar,ref,tv,gy,gn,uv,mul_nonneg bp.le vp]

/-- Dualize the variation of a single regular slice against its signs.
After swapping sums the entire perpendicular family pays just its signed error. -/
theorem collective (L : Sweep X Y w S) (M : Sweep Y X w S) (hs : 0 ≤ S)
    (sz : ∀ i, B ≤ 2*w i ∧ w i ≤ 2*B)
    (hS : S = k*B+A) (ha : 0 ≤ A) (hb : 16*A ≤ B) (bp : 0 < B)
    (hk : 0 < k) (ht : 6*U < B) (hu : A ≤ U)
    {z} (good : Good Y w S B U z) :
    S*(B*variation Y w B z) ≤ S*(4*B*A+12*B*gap S Y w z) +
      16384*(B*holes w S + 8*(k:ℤ)*B*energy w B) := by
  have row := sum_le_sum (s := board S) fun y _ =>
    compare_row L M hs sz hS ha hb bp hk ht hu good y
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,← mul_sum,← mul_sum,
    nsmul_eq_mul,nsmul_eq_mul,board_size hs,sum_comm] at row
  have p (x) (_ : x ∈ board S) :
      (∑ y ∈ board S, polarity (fieldAt X Y w B x z)*fieldAt X Y w B x y)
        ≤ B*A+err S B X w x := by
    rw [← mul_sum]
    simp_rw [swap_field X Y w B x]
    have h := signed_sum M hs sz hS ha hb bp hk x
    rw [abs_le] at h
    unfold polarity
    split <;> linarith only [h,mul_nonneg bp.le ha]
  have q := sum_le_sum p
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,board_size hs] at q
  linarith only [row,q,err_bound L hs sz bp,err_bound M hs sz bp]
#print axioms collective
end Piles.Slice
