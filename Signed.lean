module
public import Power
@[expose] public section
open Finset
namespace Piles.Slice
variable {k : ℕ} {w X Y : Idx k → ℤ} {S B A : ℤ}

def fieldAt (X Y w : Idx k → ℤ) (B x y : ℤ) : ℤ :=
  ∑ i ∈ line Y w y, if x ∈ seg X w i then w i-B else 0

theorem swap_field (X Y w : Idx k → ℤ) (B x y : ℤ) :
    fieldAt X Y w B x y = fieldAt Y X w B y x := by
  unfold fieldAt line
  simp only [sum_filter]
  apply sum_congr rfl
  intro i _
  split_ifs <;> rfl

theorem at_tile (L : Sweep X Y w S) {x y i} (hi : i ∈ line Y w y)
    (hx : x ∈ seg X w i) : fieldAt X Y w B x y = w i-B := by
  unfold fieldAt
  rw [sum_eq_single_of_mem i hi,ite_eq_left hx]
  intro j hj ne
  apply ite_eq_right
  intro h
  have := apart L hj hi ne
  simp only [seg,mem_Ico] at h hx
  omega

def miss (X Y w : Idx k → ℤ) (S B x y : ℤ) :=
  if x ∈ free X Y w S y then B else 0

theorem miss_sum (L : Sweep X Y w S) (hs : 0 ≤ S) (B y : ℤ) :
    ∑ x ∈ board S, miss X Y w S B x y = gap S Y w y * B := by
  have h : (board S).filter (fun x => x ∈ free X Y w S y) = free X Y w S y :=
    by ext x; simp [free]
  unfold miss
  rw [← sum_filter,h,sum_const,nsmul_eq_mul,free_size L hs]

theorem transport (bp : 0 < B) (L : Sweep X Y w S) (M : Sweep Y X w S)
    (sz : ∀ i, B ≤ 2*w i ∧ w i ≤ 2*B)
    {x y z} (hx : x ∈ board S) (hy : y ≤ z) :
    fieldAt X Y w B x z ≤ fieldAt X Y w B x y +
      (miss X Y w S B x y + miss X Y w S B x z) := by
  have aux (t : ℤ) (ht : x ∉ filled X Y w t) : fieldAt X Y w B x t = 0 := by
    apply sum_eq_zero
    intro i hi
    exact ite_eq_right fun h => ht (mem_biUnion.mpr ⟨i,hi,h⟩)
  unfold miss free
  simp only [mem_sdiff,hx,true_and]
  by_cases a : x ∈ filled X Y w y
  · rw [ite_eq_right (not_not.mpr a)]
    obtain ⟨i,hi,xi⟩ := mem_biUnion.mp a
    rw [at_tile L hi xi]
    by_cases b : x ∈ filled X Y w z
    · rw [ite_eq_right (not_not.mpr b)]
      obtain ⟨j,hj,xj⟩ := mem_biUnion.mp b
      rw [at_tile L hj xj]
      by_cases e : i = j
      · rw [e]; omega
      have := M.sep i j e x xi xj
      have u := (mem_filter.mp hi).2
      have v := (mem_filter.mp hj).2
      simp only [seg,mem_Ico] at u v
      omega
    · rw [ite_eq_left b,aux z b]
      have := L.pos i
      omega
  · rw [ite_eq_left a,aux y a]
    by_cases b : x ∈ filled X Y w z
    · rw [ite_eq_right (not_not.mpr b)]
      obtain ⟨j,hj,xj⟩ := mem_biUnion.mp b
      rw [at_tile L hj xj]
      have := sz j
      omega
    · rw [ite_eq_left b,aux z b]
      omega

def variation (Y w : Idx k → ℤ) (B y : ℤ) := ∑ i ∈ line Y w y, |w i-B|
def variance (Y w : Idx k → ℤ) (B y : ℤ) := ∑ i ∈ line Y w y, (w i-B)^2

theorem integrate (L : Sweep X Y w S) (F : ℤ → ℤ) (hf : F 0 = 0) (B y : ℤ) :
    ∑ x ∈ board S, F (fieldAt X Y w B x y) =
    ∑ i ∈ line Y w y, w i * F (w i-B) := by
  have pt (x) : F (fieldAt X Y w B x y) =
      ∑ i ∈ line Y w y, if x ∈ seg X w i then F (w i-B) else 0 := by
    by_cases h : x ∈ filled X Y w y
    · obtain ⟨i,hi,xi⟩ := mem_biUnion.mp h
      rw [at_tile L hi xi,sum_eq_single_of_mem i hi,ite_eq_left xi]
      intro j hj ne
      apply ite_eq_right
      intro h
      have := apart L hj hi ne
      simp only [seg,mem_Ico] at h xi
      omega
    · have hn (i) (hi : i ∈ line Y w y) : x ∉ seg X w i :=
        fun hx => h (mem_biUnion.mpr ⟨i,hi,hx⟩)
      unfold fieldAt
      rw [sum_eq_zero (fun i hi => ite_eq_right (hn i hi)),hf,
        sum_eq_zero (fun i hi => ite_eq_right (hn i hi))]
  simp_rw [pt]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have h : (board S).filter (fun x => x ∈ seg X w i) = seg X w i := by
    ext x
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun hx => inside L i hx
  rw [← sum_filter,h,sum_const,nsmul_eq_mul,seg,length _ _ (by have := L.pos i; omega)]
  ring

def err (S B : ℤ) (Y w : Idx k → ℤ) (y : ℤ) :=
  1024 * (B * gap S Y w y + 4*(k:ℤ)*variance Y w B y)

theorem signed_sum (L : Sweep X Y w S) (hs : 0 ≤ S)
    (sz : ∀ i, B ≤ 2*w i ∧ w i ≤ 2*B)
    (hS : S = k*B+A) (ha : 0 ≤ A) (hb : 16*A ≤ B) (bp : 0 < B)
    (hk : 0 < k) (y : ℤ) :
    |(∑ x ∈ board S, fieldAt X Y w B x y) - B*A| ≤ err S B Y w y := by
  let U := B/8
  have gn := gap_nonneg L hs y
  have vp : 0 ≤ variance Y w B y := sum_nonneg fun _ _ => sq_nonneg _
  have kp : (1:ℤ) ≤ k := by omega
  have he := mul_le_mul_of_nonneg_right kp vp
  have bg := mul_nonneg bp.le gn
  have hi := integrate L (fun x => x) rfl B y
  rw [hi]
  unfold err
  by_cases good : Good Y w S B U y
  · have hn := good_size L hs (B := B) (T := U) (by unfold U; omega)
      (by unfold U; omega) (by unfold U; omega) good
    have eq : ∑ i ∈ line Y w y, w i*(w i-B) =
        B*(A-gap S Y w y)+variance Y w B y := by
      simp_rw [show ∀ t : ℤ, t*(t-B) = B*(t-B)+(t-B)^2 by intro t; ring]
      rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,hn]
      unfold gap variance
      rw [hS]
      ring
    rw [eq,abs_le]
    constructor <;> linarith
  · have card : ((line Y w y).card:ℤ) ≤ 4*k := by
      have h := sum_le_sum (s := line Y w y) (fun i _ => (sz i).1)
      rw [sum_const,nsmul_eq_mul,← mul_sum] at h
      apply le_of_mul_le_mul_right _ bp
      unfold gap at gn
      linarith only [h,gn,hS,hb,bp,mul_le_mul_of_nonneg_right kp bp.le]
    have hv := sq_sum_le_card_mul_sum_sq (s := line Y w y) (f := fun i => |w i-B|)
    simp only [sq_abs] at hv
    have vv : variation Y w B y ^ 2 ≤ 4*(k:ℤ)*variance Y w B y :=
      hv.trans (mul_le_mul_of_nonneg_right card vp)
    have cheap : B^2 ≤ 256*(B*gap S Y w y + 4*(k:ℤ)*variance Y w B y) := by
      by_cases g : gap S Y w y ≤ U
      · have v : U < variation Y w B y := lt_of_not_ge fun h => good ⟨g,h⟩
        have hh := pow_le_pow_left₀ bp.le (show B ≤ 8*variation Y w B y by unfold U at v; omega) 2
        linarith only [hh,vv,bg,he,vp]
      · have hh : B ≤ 8*gap S Y w y := by unfold U at g; omega
        linarith only [mul_le_mul_of_nonneg_left hh bp.le,he,vp,bg]
    have bd : |∑ i ∈ line Y w y, w i*(w i-B)| ≤ 2*B*variation Y w B y := by
      apply (abs_sum_le_sum_abs _ _).trans
      unfold variation
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_of_pos (L.pos i)]
      exact mul_le_mul_of_nonneg_right (sz i).2 (abs_nonneg _)
    rw [abs_le] at bd ⊢
    constructor <;> linarith only [bd,cheap,vv,he,vp,bg,sq_nonneg (B-variation Y w B y),
      mul_le_mul_of_nonneg_left hb bp.le,mul_nonneg bp.le ha]
end Piles.Slice
