import UPhase
import Directions

namespace UPhase
open Finset K6Directions
noncomputable section
set_option maxHeartbeats 1200000

structure Block where
  f : Mat
  ok : Signed f

private theorem range_rect (a : Block) : 0 ≤ rect a.f ∧ rect a.f ≤ 8192 := by
  let v := fun x y z w => 1 - row a.f a.f x y z * row a.f a.f x y w
  have unit (x y z w : U) : 0 ≤ v x y z w ∧ v x y z w ≤ 2 := by
    have sqr (i : U) : (row a.f a.f x y i)^2 = 1 := by rw [row,mul_pow,a.ok,a.ok,one_mul]
    unfold v
    constructor
    · nlinarith only [sqr z,sqr w,sq_nonneg (row a.f a.f x y z-row a.f a.f x y w)]
    · nlinarith only [sqr z,sqr w,sq_nonneg (row a.f a.f x y z+row a.f a.f x y w)]
  constructor
  · unfold rect total cut
    refine sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun z _ =>
      sum_nonneg fun w _ => (unit x y z w).1
  · have r := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ =>
      sum_le_sum (s := univ) fun z _ => sum_le_sum (s := univ) fun w _ => (unit x y z w).2
    norm_num [U] at r
    exact r

private theorem side (a : Block) (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) :
    blue a.f*x^4 ≤ 63*rect a.f*(x^2*y^2) + 2621440*(x-y)^2 := by
  have q : 52*x^2 ≤ 63*y^2 + 320*(x-y)^2 := by
    nlinarith only [sq_nonneg (67*x-80*y),sq_nonneg y]
  have k := mul_le_mul_of_nonneg_right q (sq_nonneg x)
  have u : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
  have v := mul_le_mul_of_nonneg_left u (sq_nonneg (x-y))
  have t : 52*x^4 ≤ 63*x^2*y^2 + 320*(x-y)^2 := by linarith only [k,v]
  linarith only [mul_le_mul_of_nonneg_right (blue_cap a.ok) (show 0 ≤ x^4 from by positivity),
    mul_le_mul_of_nonneg_left t (range_rect a).1,
    mul_le_mul_of_nonneg_right (range_rect a).2 (sq_nonneg (x-y))]

-- Each square has two edges of each direction. The matrices f,l run
-- along the first direction, g,h along the second.
structure Square where
  f : Block
  g : Block
  h : Block
  l : Block

def loss (s : Square) (x y : ℝ) :=
  45 * (28*red s.f.f s.g.f s.h.f s.l.f*(x^2*y^2) -
    ((blue s.f.f + blue s.l.f)*x^4 + (blue s.g.f + blue s.h.f)*y^4)/12)

theorem weighted_face (s : Square) (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ loss s x y + 39321600*(x-y)^2 := by
  unfold loss
  have k := mul_le_mul_of_nonneg_right (red_cap s.f.ok s.g.ok s.h.ok s.l.ok)
    (mul_nonneg (sq_nonneg x) (sq_nonneg y))
  linarith only [k,side s.f x y hx,side s.l x y hx,side s.g y x hy,side s.h y x hy]

abbrev Layer := Fin 32 → Square

def sector (r : Layer) (x y : ℝ) := ∑ i, loss (r i) (1-x) (1-y)

private theorem sector_lower (r : Layer) (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ sector r x y + 1258291200*(x-y)^2 := by
  have h := sum_nonneg (s := univ) fun i _ => weighted_face (r i) (1-x) (1-y)
    ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold sector
  linarith only [h]

def spread (x y z w : ℝ) :=
  (x-y)^2 + (x-z)^2 + (x-w)^2 + (y-z)^2 + (y-w)^2 + (z-w)^2

def lowerModel (r : Fin 6 → Layer) (x y z w : ℝ) :=
  cost x y z w + sector (r 0) x y + sector (r 1) x z + sector (r 2) x w +
    sector (r 3) y z + sector (r 4) y w + sector (r 5) z w

/-- Even allowing unrelated edge matrices in all 192 squares, the counting
lower estimate exceeds the equal-parameter, unmodified reference cost.
The reduction of the graphon integral to this model is external. -/
theorem no_saving (r : Fin 6 → Layer) (x y z w : ℝ)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hz : 0 ≤ z ∧ z ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1) :
    let m := mid (mid x y) (mid z w)
    cost m m m m + 1818624000*spread x y z w ≤ lowerModel r x y z w := by
  intro m
  have h := average x y z w hx hy hz hw
  dsimp only at h
  unfold lowerModel spread m
  unfold mid at *
  linarith only [h,sector_lower (r 0) x y hx hy,sector_lower (r 1) x z hx hz,
    sector_lower (r 2) x w hx hw,sector_lower (r 3) y z hy hz,
    sector_lower (r 4) y w hy hw,sector_lower (r 5) z w hz hw]

#print axioms weighted_face
#print axioms no_saving
end
end UPhase
