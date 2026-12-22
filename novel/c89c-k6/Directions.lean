import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace K6Directions
noncomputable section
set_option maxHeartbeats 1200000

def tailCost (t : ℝ) :=
  1102970880*t^3 + 365690880*t^4 + 16416768*t^5 + 21626880*t^6 +
  491520*t^8 + 327680*t^9

def single (x : ℝ) :=
  80334028800*(1-x) + 14537195520*(1-x)^2 + tailCost (1-x) -
  1692794880*x^2 - 151388160*x^3

def cost (x y z w : ℝ) :=
  let s := x+y+z+w
  568560975872 + 704202670080 + 80469688320*s + 5037096960*s^2 +
  192675840*s^3 + 165150720*x*y*z*w +
  single x + single y + single z + single w

def mid (x y : ℝ) := (x+y)/2

private theorem powers (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    2*((x+y)/2)^n ≤ x^n+y^n := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    have h : 0 ≤ (x-y)*(x^n-y^n) := by
      rcases le_total x y with l|l
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l)
          (sub_nonpos.mpr (pow_le_pow_left₀ hx l n))
      exact mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (pow_le_pow_left₀ hy l n))
    rw [pow_succ,pow_succ,pow_succ]
    linarith only [h,mul_le_mul_of_nonneg_right ih (show 0 ≤ x+y by linarith)]

private theorem pair (x y z w : ℝ) (hx : x ≤ 1) (hy : y ≤ 1) (hzw : z*w ≤ 1) :
    cost (mid x y) (mid x y) z w + 6153830400*(x-y)^2 ≤ cost x y z w := by
  have p := powers (1-x) (1-y) (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  have e : 1-mid x y = ((1-x)+(1-y))/2 := by unfold mid; ring
  have t : 2*tailCost (1-mid x y) ≤ tailCost (1-x)+tailCost (1-y) := by
    rw [e]
    unfold tailCost
    linarith only [p 3,p 4,p 5,p 6,p 8,p 9]
  have h := mul_nonneg (sq_nonneg (x-y)) (sub_nonneg.mpr hzw)
  have l := mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ 2-x-y by linarith)
  unfold cost single mid at *
  linarith only [t,h,l]

private theorem swap (x y z w : ℝ) : cost x y z w = cost z w x y := by
  unfold cost; ring

/-- Equalizing the four direction probabilities at fixed mean is optimal.
The count connecting this polynomial to the construction is external. -/
theorem average (x y z w : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hz : 0 ≤ z ∧ z ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1) :
    let a := mid x y
    let b := mid z w
    let m := mid a b
    cost m m m m + 6153830400*((x-y)^2+(z-w)^2+2*(a-b)^2) ≤ cost x y z w := by
  intro a b m
  have ha : 0 ≤ a ∧ a ≤ 1 := by unfold a mid; constructor <;> linarith
  have hb : 0 ≤ b ∧ b ≤ 1 := by unfold b mid; constructor <;> linarith
  have hm : 0 ≤ m ∧ m ≤ 1 := by unfold m mid; constructor <;> linarith
  have prod {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) : u*v ≤ 1 :=
    (mul_le_of_le_one_right hu.1 hv.2).trans hu.2
  have sh : cost z w a a = cost a a z w := swap _ _ _ _
  have sh' : cost a a b b = cost a b a b := by unfold cost; ring
  linarith only [pair x y z w hx.2 hy.2 (prod hz hw),pair z w a a hz.2 hw.2 (prod ha ha),
    pair a b a b ha.2 hb.2 (prod ha hb),pair a b m m ha.2 hb.2 (prod hm hm),
    sh,sh',swap b b a a,swap m m a b]

theorem equality (x y z w : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hz : 0 ≤ z ∧ z ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1) :
    let m := mid (mid x y) (mid z w)
    cost m m m m = cost x y z w ↔ x = y ∧ y = z ∧ z = w := by
  intro m
  constructor
  · intro e
    have H := average x y z w hx hy hz hw
    dsimp only at H
    unfold m at e
    rw [e] at H
    have zero (a b : ℝ) (h : (a-b)^2 ≤ 0) : a = b := by
      by_contra ne
      exact (not_lt_of_ge h) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
    have loose := sq_nonneg (mid x y-mid z w)
    have xy := zero x y (by linarith only [H,loose,sq_nonneg (z-w)])
    have zw := zero z w (by linarith only [H,loose,sq_nonneg (x-y)])
    have ab := zero (mid x y) (mid z w) (by linarith only [H,sq_nonneg (x-y),sq_nonneg (z-w)])
    unfold mid at ab
    exact ⟨xy,by linarith,zw⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rw [show m = x by unfold m mid; ring]

#print axioms average
#print axioms equality
end
end K6Directions
