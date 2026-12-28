module
public import Mathlib

@[expose] public section

/-!
# Sharp triangle stability (scalar specialization)

A direct, division-free upper-half-plane certificate and a constructive
upper-half-plane counterexample beyond the sharp interval. Inspired by Jouni
Helminen, *Cycle Traces and Hyperbolicity on Products of Curves*, Theorem 6.1,
Hexagon 2612.10132v1 (2026-12-28). No donor code copied.

This is the triangle spectral polynomial only; it does not identify any
synthetic arithmetic cohomology cycle defect.
-/

namespace TriangleStability

/-- Triangle matching polynomial, with three positive edge energies and a real shift. -/
def poly (A B C δ : ℝ) (x y z : ℂ) : ℂ :=
  x * y * z - (A : ℂ) * z - (B : ℂ) * y - (C : ℂ) * x + (δ : ℂ)

/-- Upper half-plane nonvanishing. -/
def Stable (A B C δ : ℝ) : Prop :=
  ∀ x y z : ℂ, 0 < x.im → 0 < y.im → 0 < z.im → poly A B C δ x y z ≠ 0

/-- The sharp real quadratic criterion for a Rayleigh difference. -/
theorem quadratic_iff (A B C δ : ℝ) (hA : 0 < A) :
    (∀ t : ℝ, 0 ≤ A * t^2 - δ * t + B*C) ↔ δ^2 ≤ 4*A*B*C := by
  constructor
  · intro h
    have ht := h (δ / (2*A))
    have hid : 4*A*(A*(δ/(2*A))^2 - δ*(δ/(2*A)) + B*C) =
        4*A*B*C - δ^2 := by
      field_simp [ne_of_gt hA]
      ring
    have hmul := mul_nonneg (show 0 ≤ 4*A by positivity) ht
    linarith
  · intro hd t
    have hid : 4*A*(A*t^2 - δ*t + B*C) =
        (2*A*t-δ)^2 + (4*A*B*C-δ^2) := by ring
    have hpos : 0 < 4*A := by positivity
    by_contra! hn
    have hmul := mul_neg_of_pos_of_neg hpos hn
    nlinarith [sq_nonneg (2*A*t-δ)]

/-- Rayleigh difference in the first two variables, evaluated at real arguments. -/
theorem rayleigh_identity (A B C δ x y z : ℝ) :
    (y*z-C)*(x*z-B) - z*(x*y*z-A*z-B*y-C*x+δ) =
      A*z^2-δ*z+B*C := by ring

/-- Signed cross product of real/imaginary parts. -/
def cross (N D : ℂ) : ℝ := N.im * D.re - N.re * D.im

/-- Clearing the denominator avoids assuming that it is nonzero. -/
theorem cross_mul (y D : ℂ) :
    cross (y*D) D = y.im * (D.re^2+D.im^2) := by
  simp only [cross, Complex.mul_re, Complex.mul_im]
  ring

/-- Imaginary cross product for the two-variable elimination of the triangle polynomial. -/
theorem cross_identity (A B C δ : ℝ) (x z : ℂ) :
    cross ((C : ℂ)*x+(A : ℂ)*z-(δ : ℂ)) (x*z-(B : ℂ)) =
      -z.im * (C*x.re^2 - δ*x.re + A*B + C*x.im^2)
      -x.im * (A*z.re^2 - δ*z.re + B*C + A*z.im^2) := by
  simp only [cross, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Every shift in the sharp interval gives genuine upper-half-plane nonvanishing. -/
theorem stable_of_bound (A B C δ : ℝ) (hA : 0 < A) (hC : 0 < C)
    (hd : δ^2 ≤ 4*A*B*C) : Stable A B C δ := by
  intro x y z hx hy hz hroot
  have h1 := (quadratic_iff C A B δ hC).2 (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hd) x.re
  have h2 := (quadratic_iff A B C δ hA).2 hd z.re
  have h1p : 0 < C*x.re^2-δ*x.re+A*B+C*x.im^2 :=
    add_pos_of_nonneg_of_pos h1 (mul_pos hC (pow_pos hx 2))
  have h2p : 0 < A*z.re^2-δ*z.re+B*C+A*z.im^2 :=
    add_pos_of_nonneg_of_pos h2 (mul_pos hA (pow_pos hz 2))
  have hneg : cross ((C : ℂ)*x+(A : ℂ)*z-(δ : ℂ)) (x*z-(B : ℂ)) < 0 := by
    rw [cross_identity]
    have k1 := mul_pos hz h1p
    have k2 := mul_pos hx h2p
    linarith
  have heq : y*(x*z-(B : ℂ)) = (C : ℂ)*x+(A : ℂ)*z-(δ : ℂ) := by
    unfold poly at hroot
    linear_combination hroot
  rw [← heq, cross_mul] at hneg
  exact (not_lt_of_ge (mul_nonneg hy.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))) hneg

/-- Beyond the discriminant bound we construct a zero with all three imaginary parts
strictly positive, not merely a real Rayleigh obstruction. -/
theorem unstable_witness (A B C δ : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hd : 4*A*B*C < δ^2) :
    ∃ x y z : ℂ, 0 < x.im ∧ 0 < y.im ∧ 0 < z.im ∧ poly A B C δ x y z = 0 := by
  let t : ℝ := δ/(2*A)
  let g : ℝ := δ*t-A*t^2-B*C
  have hg : 0 < g := by
    have hid : 4*A*g = δ^2-4*A*B*C := by
      dsimp [g,t]
      field_simp [ne_of_gt hA]
      ring
    by_contra! hn
    have hm := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*A by positivity) hn
    linarith
  let M : ℝ := C+A*B+A
  have hM : 0 < M := by dsimp [M]; positivity
  let e : ℝ := g/(2*(g+M))
  have hden : 0 < 2*(g+M) := by positivity
  have he : 0 < e := div_pos hg hden
  have he1 : e < 1 := by
    dsimp [e]
    apply (div_lt_iff₀ hden).2
    linarith
  have heg : e*M < g := by
    dsimp [e]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hden).2
    nlinarith [mul_pos hg hM, pow_pos hg 2]
  have he2 : A*e^2 ≤ A*e := by
    nlinarith [mul_nonneg (mul_nonneg hA.le he.le) (sub_nonneg.mpr he1.le)]
  have hsmall : (C+A*e)*(B+e) < δ*t-A*t^2 := by
    dsimp [M] at heg
    dsimp [g] at heg
    nlinarith only [heg,he2]
  let x : ℂ := ⟨0,1⟩
  let z : ℂ := ⟨t,e⟩
  let D : ℂ := x*z-(B : ℂ)
  let N : ℂ := (C : ℂ)*x+(A : ℂ)*z-(δ : ℂ)
  have hDr : D.re = -e-B := by
    simp [D,x,z,Complex.mul_re,Complex.sub_re]
  have hD : D ≠ 0 := by
    intro h
    have h0 := congrArg Complex.re h
    simp only [Complex.zero_re,hDr] at h0
    linarith
  have hc : 0 < cross N D := by
    dsimp [N,D]
    rw [cross_identity]
    change 0 < -e*(C*0^2-δ*0+A*B+C*1^2) -
      1*(A*t^2-δ*t+B*C+A*e^2)
    nlinarith only [hsmall]
  let y : ℂ := N/D
  have hy : 0 < y.im := by
    dsimp [y]
    rw [Complex.div_im, ← sub_div]
    exact div_pos hc (Complex.normSq_pos.mpr hD)
  refine ⟨x,y,z,by norm_num [x],hy,he,?_⟩
  have hm : y*D = N := div_mul_cancel₀ N hD
  dsimp [D,N] at hm
  unfold poly
  linear_combination hm

/-- Exact triangle stability, both directions including the boundary. -/
theorem stable_iff (A B C δ : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    Stable A B C δ ↔ δ^2 ≤ 4*A*B*C := by
  constructor
  · intro hs
    by_contra! hn
    obtain ⟨x,y,z,hx,hy,hz,hzero⟩ := unstable_witness A B C δ hA hB hC hn
    exact hs x y z hx hy hz hzero
  · exact stable_of_bound A B C δ hA hC

/-- Stability leaves distinct possible shifts, even for unit energies. -/
theorem unit_ambiguity : Stable 1 1 1 0 ∧ Stable 1 1 1 2 ∧ Stable 1 1 1 (-2) := by
  constructor
  · apply stable_of_bound <;> norm_num
  constructor
  · apply stable_of_bound <;> norm_num
  · apply stable_of_bound <;> norm_num

/-- A shift just outside the unit-energy interval is not stable. -/
theorem unit_outside : ¬ Stable 1 1 1 3 := by
  rw [stable_iff 1 1 1 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num

#print axioms quadratic_iff
#print axioms rayleigh_identity
#print axioms cross_mul
#print axioms cross_identity
#print axioms stable_of_bound
#print axioms unstable_witness
#print axioms stable_iff
#print axioms unit_ambiguity
#print axioms unit_outside

end TriangleStability
