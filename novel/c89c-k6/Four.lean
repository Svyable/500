import EdgeMeans
namespace Both
noncomputable section
set_option maxHeartbeats 2000000

private theorem skew (a b c v t : ℝ) (hv : v=a^2+b^2+c^2) :
    0 ≤ v + 6*t*a*b*c + t^2*v^2/3 := by
  rw [hv]
  linarith only [sq_nonneg (a+t*b*c),sq_nonneg (b+t*a*c),sq_nonneg (c+t*a*b),
    sq_nonneg (t*(a^2-b^2)),sq_nonneg (t*(a^2-c^2)),sq_nonneg (t*(c^2-b^2))]

private theorem moment (q m a b c : ℝ) (lo : 433/1000 ≤ q) (hi : q ≤ 434/1000)
    (hv : (q+m)^2+(a^2+b^2+c^2) ≤ 1) :
    0 ≤ (3*q+9/10+m)*m^2+(9/10-q-m)*(a^2+b^2+c^2)+2*a*b*c := by
  let v := a^2+b^2+c^2
  have p : 0 ≤ v := by unfold v; positivity
  change (q+m)^2+v ≤ 1 at hv
  change 0 ≤ (3*q+9/10+m)*m^2+(9/10-q-m)*v+2*a*b*c
  have t := skew a b c v 2 rfl
  rcases le_total m 0 with h|h
  · have r : 0 ≤ 3*q+9/10+m := by nlinarith
    have u : v ≤ 1 := by linarith [sq_nonneg (q+m)]
    linarith only [mul_nonneg r (sq_nonneg m),t,mul_le_mul_of_nonneg_right u p,
      mul_le_mul_of_nonneg_right hi p,mul_nonpos_of_nonpos_of_nonneg h p,p]
  · have u : v ≤ 82/100 := by nlinarith
    have r : 2 ≤ 3*q+9/10+m := by linarith
    linarith only [mul_le_mul_of_nonneg_right r (sq_nonneg m),t,mul_le_mul_of_nonneg_right u p,
      mul_le_mul_of_nonneg_right hi p,sq_nonneg (4*m-v),p]

/-- All four three-subsets together. Individual factors can be negative. -/
theorem four_triples (q x y z w : ℝ) (lo : 433/1000 ≤ q) (hi : q ≤ 434/1000)
    (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) (hz : z^2 ≤ 1) (hw : w^2 ≤ 1) :
    -(9/10)*((x-q)^2+(y-q)^2+(z-q)^2+(w-q)^2) ≤
      EdgeMeans.rem3 q x y z + EdgeMeans.rem3 q x y w +
      EdgeMeans.rem3 q x z w + EdgeMeans.rem3 q y z w := by
  have r := moment q ((x+y+z+w)/4-q) ((x+y-z-w)/4) ((x-y+z-w)/4) ((x-y-z+w)/4)
    lo hi (by linarith only [hx,hy,hz,hw])
  unfold EdgeMeans.rem3
  linarith only [r]

#print axioms four_triples
end
end Both
