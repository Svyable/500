module

public import Binary
public import TripleSlots

@[expose] public section

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {I : Type} {K : Type*} [Field K]

structure Color (K : Type*) where
  o : K
  u : K
  v : K
  w : K

def phi (r s t : Color K) : K :=
  r.o * s.o * t.o - r.u * s.u * t.o - r.v * s.o * t.v - r.o * s.w * t.w +
  r.u * s.w * t.v + r.v * s.u * t.w

def color (B Y : Matrix I I K) (a b c i r : I) : Color K :=
  ⟨1,ratio B Y a b r i,ratio B Y a c r i,ratio B Y b c r i⟩

variable (B Y : Matrix I I K) (flat : Flat B Y)
  (sign : ∀ x y i j, ratio B Y x y i j = 1 ∨ ratio B Y x y i j = -1)

include flat in
lemma unit_ratio (a b i : I) : ratio B Y a b i i = 1 := by
  calc
    _ = (B a i * Y i a) * (B b i * Y i b) := by unfold ratio; ring
    _ = 1 := by rw [flat,flat,one_mul]

include flat sign in
lemma reverse_ratio (a b r i : I) : ratio B Y b a r i = ratio B Y a b r i := by
  have h := ratio_mul B Y flat a b a r i
  rw [show ratio B Y a a r i = 1 by rw [ratio,flat,flat,one_mul]] at h
  rcases sign a b r i with e|e <;> rw [e] at h ⊢ <;> grind

include flat sign in
set_option maxHeartbeats 700000 in
lemma vol_color (a b c i r s t : I) :
    volume (proj B Y a) (proj B Y b) (proj B Y c) r s t =
    phi (color B Y a b c i r) (color B Y a b c i s) (color B Y a b c i t) := by
  let X (x y l : I) := B x l * Y l y
  have tw (x y l m : I) : X x y l * X y x m = ratio B Y x y l i * ratio B Y x y m i := by
    rw [← reverse_ratio B Y flat sign x y m i]
    unfold X ratio
    calc
      _ = (B x l * Y l y * (B y m * Y m x)) * ((B x i * Y i x) * (B y i * Y i y)) := by
        rw [flat,flat,one_mul,mul_one]
      _ = _ := by ring
  have th (x y z l m n : I) : X x y l * X y z m * X z x n =
      ratio B Y x y l i * ratio B Y y z m i * ratio B Y x z n i := by
    rw [← reverse_ratio B Y flat sign x z n i]
    calc
      _ = (X x y l * X y z m * X z x n) * ((B x i * Y i x) * (B y i * Y i y) *
          (B z i * Y i z)) := by rw [flat,flat,flat,one_mul,one_mul,mul_one]
      _ = _ := by unfold X ratio; ring
  calc
    _ = X a a r * X b b s * X c c t - X a b r * X b a s * X c c t -
        X a c r * X c a t * X b b s - X b c s * X c b t * X a a r +
        X a b r * X b c s * X c a t + X a c r * X c b t * X b a s := by
      simp only [volume,proj,of_apply,X]; ring
    _ = _ := by
      have u (x l : I) : X x x l = 1 := flat x l
      rw [th,th,tw,tw,tw,u,u,u,reverse_ratio B Y flat sign b c t i]
      simp only [phi,color]
      ring

variable [Fintype I] [DecidableEq I]

lemma ratio_zero (h : B * Y = 1) (a b i : I) (ab : a ≠ b) : ∑ r, ratio B Y a b r i = 0 := by
  simp only [ratio,← sum_mul,← Matrix.mul_apply,h,one_apply_ne ab,zero_mul]

include flat sign in
lemma occurs (h : B * Y = 1) (size : (Fintype.card I : K) = 1)
    (a b c i : I) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (x y : K) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    ∃ r, ratio B Y a b r i = x ∧ ratio B Y a c r i = y := by
  have e (r : I) : ratio B Y a b r i * ratio B Y a c r i = ratio B Y b c r i := by
    rw [← reverse_ratio B Y flat sign a b r i,ratio_mul _ _ flat]
  have q : ∑ r, (1 + x * ratio B Y a b r i) * (1 + y * ratio B Y a c r i) = 1 := by
    have f (r : I) : (1 + x * ratio B Y a b r i) * (1 + y * ratio B Y a c r i) =
        1 + x * ratio B Y a b r i + y * ratio B Y a c r i + (x*y)*ratio B Y b c r i := by
      rw [← e]; ring
    simp only [f,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,size,← mul_sum,
      ratio_zero _ _ h a b i ab,ratio_zero _ _ h a c i ac,ratio_zero _ _ h b c i bc,
      mul_zero,add_zero,mul_one]
  obtain ⟨r,_,hr⟩ := exists_ne_zero_of_sum_ne_zero (q.trans_ne one_ne_zero)
  refine ⟨r,?_,?_⟩
  · have t := sign a b r i
    grind
  · have t := sign a c r i
    grind

end PrimeRota.Two
