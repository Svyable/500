import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Four matrices give phase changes on the sides xz, yz, xw, yw of
one square in the v cube. The red count excludes x xor y xor z xor w = 0.
Target: face_bound, comparing this count with the four weighted blue
rectangle counts, without any regularity condition on the matrices. -/
namespace UPhase
open Finset
noncomputable section
set_option maxHeartbeats 1500000
abbrev U := Fin 8
abbrev Mat := U → U → ℝ
def Signed (f : Mat) := ∀ x z, (f x z)^2 = 1
def shift (x y : U) : Equiv.Perm U where
  toFun z := (x ^^^ y) ^^^ z
  invFun z := (x ^^^ y) ^^^ z
  left_inv := (by decide : ∀ a c : Fin 8, a ^^^ (a ^^^ c) = c) (x ^^^ y)
  right_inv := (by decide : ∀ a c : Fin 8, a ^^^ (a ^^^ c) = c) (x ^^^ y)

def cut (a b : U → ℝ) := ∑ z, ∑ w, (1 - a z*b w)
def diag (a b : U → ℝ) (p : Equiv.Perm U) := ∑ z, (1 - a z*b (p z))

theorem cut_eq (a b : U → ℝ) : cut a b = 64 - (∑ z, a z)*(∑ w, b w) := by
  unfold cut
  rw [sum_mul_sum]
  simp only [sum_sub_distrib]
  norm_num [U]

/-- No matching carries more than one quarter of a bipartite cut. -/
theorem matching (a b : U → ℝ) (ha : ∀ z, (a z)^2 = 1) (hb : ∀ z, (b z)^2 = 1)
    (p : Equiv.Perm U) : 4*diag a b p ≤ cut a b := by
  let A := ∑ z, a z
  let B := ∑ z, b z
  have point (z : U) : 0 ≤ 128 + (A+B)^2 + 128*(a z*b (p z)) -
      16*(A+B)*a z - 16*(A+B)*b (p z) := by
    nlinarith only [ha z,hb (p z),sq_nonneg (8*a z+8*b (p z)-(A+B))]
  have h := sum_nonneg (s := univ) (fun z _ => point z)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,Equiv.sum_comp p b] at h
  rw [sum_const,sum_const] at h
  simp only [card_univ, U, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  rw [cut_eq]
  unfold diag
  rw [sum_sub_distrib,sum_const]
  simp only [card_univ, U, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  unfold A B at *
  linarith only [h,sq_nonneg ((∑ z, a z)-(∑ z, b z))]

def row (f g : Mat) (x y : U) (z : U) := f x z * g y z
def total (f g h l : Mat) := ∑ x, ∑ y, cut (row f g x y) (row h l x y)
def aligned (f g h l : Mat) := ∑ x, ∑ y, diag (row f g x y) (row h l x y) (shift x y)

theorem thin {f g h l : Mat} (hf : Signed f) (hg : Signed g)
    (hh : Signed h) (hl : Signed l) : 4*aligned f g h l ≤ total f g h l := by
  unfold aligned total
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  exact matching _ _ (fun z => by rw [row,mul_pow,hf,hg,one_mul])
    (fun w => by rw [row,mul_pow,hh,hl,one_mul]) _

def gram (f : Mat) (z w : U) := ∑ x, f x z * f x w

private theorem reorder (r : U → U → U → U → ℝ) :
    (∑ x, ∑ y, ∑ z, ∑ w, r x y z w) = ∑ z, ∑ w, ∑ x, ∑ y, r x y z w := by
  calc
    _ = ∑ x, ∑ z, ∑ y, ∑ w, r x y z w := sum_congr rfl fun x _ => sum_comm
    _ = ∑ z, ∑ x, ∑ y, ∑ w, r x y z w := sum_comm
    _ = ∑ z, ∑ x, ∑ w, ∑ y, r x y z w := sum_congr rfl fun z _ => sum_congr rfl fun x _ => sum_comm
    _ = _ := sum_congr rfl fun z _ => sum_comm

private theorem expand (f g : Mat) :
    total f g f g = 4096 - ∑ z, ∑ w, gram f z w * gram g z w := by
  have eq : (∑ x, ∑ y, ∑ z, ∑ w, f x z*g y z*(f x w*g y w)) =
      ∑ z, ∑ w, gram f z w * gram g z w := by
    refine (reorder (fun x y z w => f x z*g y z*(f x w*g y w))).trans ?_
    refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    unfold gram
    rw [sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  unfold total cut row
  simp only [sum_sub_distrib,eq]
  norm_num [U]
private theorem reflectRows (f g : Mat) :
    total f f f f + total g g g g ≤ 2*total f g f g := by
  rw [expand,expand,expand]
  have h := sum_nonneg (s := univ) (fun z _ => sum_nonneg (s := univ)
    (fun w _ => sq_nonneg (gram f z w - gram g z w)))
  simp only [sub_sq] at h
  simp only [sq, mul_assoc, sum_sub_distrib, sum_add_distrib, ← mul_sum] at h
  linarith

theorem reflection (f g h l : Mat) :
    total f f f f + total g g g g + total h h h h + total l l l l ≤
      4*total f g h l := by
  have step (x y : U) : cut (row f g x y) (row f g x y) +
      cut (row h l x y) (row h l x y) ≤ 2*cut (row f g x y) (row h l x y) := by
    rw [cut_eq,cut_eq,cut_eq]
    nlinarith only [sq_nonneg ((∑ z, row f g x y z)-(∑ z, row h l x y z))]
  have s := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ) (fun y _ => step x y))
  simp only [sum_add_distrib, ← mul_sum] at s
  have a := reflectRows f g
  have b := reflectRows h l
  unfold total at *
  linarith

-- Counts use 1 minus a sign, hence twice the number of bad patterns.
def rect (f : Mat) := total f f f f
def blue (f : Mat) := 29*rect f + 90*aligned f f f f
def red (f g h l : Mat) := total f g h l - aligned f g h l

theorem blue_cap {f : Mat} (hf : Signed f) : blue f ≤ 52*rect f := by
  unfold blue rect
  have a := thin hf hf hf hf
  have b : 0 ≤ total f f f f := by
    unfold total cut
    refine sum_nonneg fun x _ => sum_nonneg fun y _ =>
      sum_nonneg fun z _ => sum_nonneg fun w _ => ?_
    have sqr (i : U) : (row f f x y i)^2 = 1 := by rw [row,mul_pow,hf,hf,one_mul]
    nlinarith only [sqr z,sqr w,sq_nonneg (row f f x y z-row f f x y w)]
  linarith

theorem red_cap {f g h l : Mat} (hf : Signed f) (hg : Signed g)
    (hh : Signed h) (hl : Signed l) :
    3*(rect f+rect g+rect h+rect l) ≤ 16*red f g h l := by
  unfold rect red
  linarith only [thin hf hg hh hl,reflection f g h l]

/-- 119 and 29 are the two blue extension weights, in units of 1/16384.
Each ordered rectangle overcounts four times and each edge meets three
faces. The red extension weight in these units is 28. -/
theorem face_bound {f g h l : Mat} (hf : Signed f) (hg : Signed g)
    (hh : Signed h) (hl : Signed l) :
    blue f + blue g + blue h + blue l +
      11*(rect f+rect g+rect h+rect l) ≤ 336*red f g h l := by
  linarith only [red_cap hf hg hh hl,blue_cap hf,blue_cap hg,blue_cap hh,blue_cap hl]

#print axioms matching
#print axioms reflection
#print axioms face_bound
end
end UPhase
