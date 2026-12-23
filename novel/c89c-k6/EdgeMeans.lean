import USaving
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace EdgeMeans
set_option maxHeartbeats 500000
noncomputable section

-- The residual is the product minus its first order Taylor polynomial.
def rem3 (q x y z : ℝ) := x*y*z - q^2*(x+y+z) + 2*q^3

private theorem one (q x y z : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x)
    (h : 0 ≤ (y-q)*(z-q)) :
    0 ≤ rem3 q x y z + 17/24*q*((x-q)^2+(y-q)^2+(z-q)^2) := by
  have e : 0 ≤ (x-q)*((y-q)+(z-q)) + 17/24*((x-q)^2+(y-q)^2+(z-q)^2) := by
    linarith only [sq_nonneg (12*(x-q)+17*(y-q)),sq_nonneg (12*(x-q)+17*(z-q)),sq_nonneg (x-q)]
  unfold rem3
  linarith only [mul_nonneg hx h,mul_nonneg hq e]

theorem triple (q x y z : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ rem3 q x y z + 17/24*q*((x-q)^2+(y-q)^2+(z-q)^2) := by
  by_cases a : 0 ≤ (y-q)*(z-q)
  · exact one q x y z hq hx a
  by_cases b : 0 ≤ (x-q)*(z-q)
  · have t := one q y x z hq hy b
    unfold rem3 at *
    linarith only [t]
  have c : 0 ≤ (x-q)*(y-q) := by
    rcases le_total z q with h|h
    · exact mul_nonneg (by by_contra! e; exact b (mul_nonneg_of_nonpos_of_nonpos e.le (by linarith)))
        (by by_contra! e; exact a (mul_nonneg_of_nonpos_of_nonpos e.le (by linarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (by by_contra! e; exact b (mul_nonneg e.le (by linarith)))
        (by by_contra! e; exact a (mul_nonneg e.le (by linarith)))
  have t := one q z x y hq hz c
  unfold rem3 at *
  linarith only [t]

theorem repeated (q x y : ℝ) (hx : 0 ≤ x) :
    2*q*((x-q)*(y-q)) ≤ rem3 q x y y := by
  unfold rem3
  linarith only [mul_nonneg hx (sq_nonneg (y-q))]

theorem powers (q x : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) (n : ℕ) :
    (n+1:ℝ)*q^n*(x-q) ≤ x^(n+1)-q^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ x (n+1),pow_succ q (n+1)]
    rw [pow_succ q n] at ih ⊢
    linarith only [mul_le_mul_of_nonneg_left ih hx,
      mul_nonneg (mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (pow_nonneg hq n)) (sq_nonneg (x-q))]

-- Each mixed product contributes at most one mean square per unordered
-- pair of positions, by telescoping and 2|ab| ≤ a²+b².
theorem pair_cost (a b t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    -(a^2+b^2) ≤ 2*t*a*b := by
  linarith only [mul_nonneg ht (sq_nonneg (a+b)),
    mul_nonneg (sub_nonneg.mpr ht') (add_nonneg (sq_nonneg a) (sq_nonneg b))]

/-- The twelve grouped contributions after subtracting the uniform tangent.
The enumeration and symmetries giving the hypotheses are external. -/
theorem margin (q V pure adj opp cross red3 blue3 layer3 cubes four mixed4 mixed5 rest : ℝ)
    (_lo : 43/100 ≤ q) (hi : q ≤ 44/100) (pos : 0 ≤ V)
    (a : (41964011520+112/100*1604321280+94/100*1246494720)*V ≤ pure)
    (b : -60445163520*V ≤ 3*adj)
    (c : -2312110080*V ≤ opp)
    (d : -(13872660480+13377208320)*V ≤ 7*cross)
    (e : -17/8*q*11560550400*V ≤ red3)
    (f : -2*(1-q)*660602880*V ≤ blue3)
    (g : -2*(1-q)*1981808640*V ≤ 7*layer3)
    (h : -17/8*165150720*V ≤ cubes)
    (i : -2*165150720*V ≤ four)
    (j : -2*(55050240+82575360+78643200)*V ≤ mixed4)
    (k : -4*(41287680+23592960)*V ≤ mixed5)
    (l : 0 ≤ rest) :
    (200000000+435*4096*2880)*V ≤ pure+adj+opp+cross+red3+blue3+layer3+cubes+four+mixed4+mixed5+rest := by
  linarith [mul_le_mul_of_nonneg_right _lo pos,mul_le_mul_of_nonneg_right hi pos]

#print axioms triple
def rem4 (s x y z w : ℝ) := x*y*z*w - s^3*(x+y+z+w) + 3*s^4

private theorem step4 (s x y z w : ℝ) (hs : 0 ≤ s)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    0 ≤ rem4 s x y z w - s^2*(x-s)*((y-s)+(z-s)+(w-s)) +
        17/24*s*((y-s)^2+(z-s)^2+(w-s)^2) := by
  have h := mul_le_mul_of_nonneg_left (triple s y z w hs hy hz hw) hx.1
  unfold rem3 at h
  unfold rem4
  linarith only [h, mul_nonneg (sub_nonneg.mpr hx.2)
    (show 0 ≤ s*((y-s)^2+(z-s)^2+(w-s)^2) by positivity)]

theorem quartic (s x y z w : ℝ) (hs : 0 ≤ s) (cap : s ≤ 57/100)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hz : 0 ≤ z ∧ z ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1) :
    0 ≤ rem4 s x y z w + 2/5*((x-s)^2+(y-s)^2+(z-s)^2+(w-s)^2) := by
  have a := step4 s x y z w hs hx hy.1 hz.1 hw.1
  have b := step4 s y x z w hs hy hx.1 hz.1 hw.1
  have c := step4 s z y x w hs hz hy.1 hx.1 hw.1
  have d := step4 s w y z x hs hw hy.1 hz.1 hx.1
  have e : 0 ≤ 8/5-s^2-17/8*s := by nlinarith
  unfold rem4 at *
  linarith only [a,b,c,d,sq_nonneg (s*((x-s)+(y-s)+(z-s)+(w-s))),
    mul_nonneg e (show 0 ≤ (x-s)^2+(y-s)^2+(z-s)^2+(w-s)^2 by positivity)]

theorem fourth_upper (s x : ℝ) (hs : 0 ≤ s) (cap : s ≤ 57/100)
    (hx : 0 ≤ x ∧ x ≤ 1) :
    52*x^4 ≤ 52*s^4 + 208*s^3*(x-s) + 162*(x-s)^2 := by
  have e : 0 ≤ 162-52*(x^2+2*x*s+3*s^2) := by
    nlinarith [hx.1,hx.2]
  linarith only [mul_nonneg e (sq_nonneg (x-s))]

-- The four coefficients are 208 I_i - 63 k for a nonempty subset
-- of size k. Its squared norm is 43264 k - 10332 k².
theorem face_linear (s k a b c d x y z w : ℝ) (hs : 0 ≤ s) (cap : s ≤ 57/100)
    (hk : 1 ≤ k) (norm : a^2+b^2+c^2+d^2 = 43264*k-10332*k^2) :
    s^3*(a*x+b*y+c*z+d*w) ≤ 11*k*s^4 +
      (273-126/5*k)*(x^2+y^2+z^2+w^2) := by
  have e : 0 ≤ 44*k*(273-126/5*k)-s^2*(a^2+b^2+c^2+d^2) := by
    have t : s^2 ≤ (57/100:ℝ)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right t
      (show 0 ≤ a^2+b^2+c^2+d^2 by positivity),norm,hk,
      mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ k by linarith)]
  apply le_of_mul_le_mul_left _ (show 0 < 44*k by linarith)
  linarith only [sq_nonneg (22*k*s^2-s*(a*x+b*y+c*z+d*w)),
    mul_nonneg e (show 0 ≤ x^2+y^2+z^2+w^2 by positivity),
    sq_nonneg (s*(a*y-b*x)),sq_nonneg (s*(a*z-c*x)),sq_nonneg (s*(a*w-d*x)),
    sq_nonneg (s*(b*z-c*y)),sq_nonneg (s*(b*w-d*y)),sq_nonneg (s*(c*w-d*z))]

#print axioms quartic
#print axioms fourth_upper
#print axioms face_linear
#print axioms repeated
#print axioms powers
#print axioms pair_cost
#print axioms margin
end
end EdgeMeans

namespace EdgeMeans
open UPhase Finset
theorem rect_bound (f : Mat) : rect f ≤ 4096 := by
  have h := sum_le_sum (s := univ) fun (x : U) _ => sum_le_sum (s := univ) fun (y : U) _ =>
    (show cut (row f f x y) (row f f x y) ≤ 64 by
      rw [cut_eq]
      linarith only [sq_nonneg (∑ z, row f f x y z)])
  unfold rect total
  norm_num [U] at h
  exact h

theorem combine (reference modified tangent V : ℝ)
    (h : (200000000+435*4096*2880)*V ≤ reference-tangent)
    (loss : reference-modified ≤ 435*4096*2880*V) :
    tangent + 200000000*V ≤ modified := by linarith

#print axioms rect_bound
#print axioms combine
end EdgeMeans
