import Init
set_option autoImplicit false
namespace Distinction.Repetition

-- A repeated two-level unitary gives a Bloch rotation. The score increments
-- are a sinusoid with cosine parameter c and squared amplitude ≤ (1-c)/2.
structure Three where
  c : Rat
  left : Rat
  mid : Rat
  right : Rat
  recurrence : left + right = 2*c*mid
  amplitude : 2*mid*mid ≤ 1-c

private theorem sq (a : Rat) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have b : 0 ≤ -a := by grind
    have := Rat.mul_nonneg b b
    grind

theorem cubic (c : Rat) (pos : 0 ≤ c) : 27*c*c*(1-c) ≤ 4 := by
  have cert := Rat.mul_nonneg (sq (3*c-2)) (show 0 ≤ 3*c+1 by grind)
  grind

theorem three_step (t : Three) (δ : Rat) (p : 0 < δ)
    (a : δ ≤ t.left) (b : δ ≤ t.mid) (d : δ ≤ t.right) :
    27*δ*δ ≤ 2 := by
  have recu := t.recurrence
  have amp := t.amplitude
  have hc : 0 ≤ t.c := by
    by_cases h : 0 ≤ t.c
    · exact h
    · have := Rat.mul_nonneg (show 0 ≤ -t.c by grind) (show 0 ≤ t.mid by grind)
      grind
  have h : δ ≤ t.c*t.mid := by grind
  have u := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt p)
  have v := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ t.c*t.mid by grind)
  have w := Rat.mul_le_mul_of_nonneg_left amp (sq t.c)
  have z := cubic t.c hc
  grind

theorem static_ceiling_impossible (t : Three) (a : 1/3 ≤ t.left)
    (b : 1/3 ≤ t.mid) (d : 1/3 ≤ t.right) : False := by
  have h := three_step t (1/3) (by decide +kernel) a b d
  grind

-- Exact squared certificate. At the centered phase the three increments
-- are c*A, A, c*A, with A² = (1-c)/2.
theorem optimum_square :
    let c : Rat := 2/3
    let amplitudeSq := (1-c)/2
    c*c*amplitudeSq = 2/27 ∧ amplitudeSq = 1/6 ∧ 2/27 < (1/3:Rat)*(1/3) := by
  decide +kernel

-- Even without a planar assumption, a saturated rank-one defect at
-- times 0,N forces every intermediate ray into the endpoint plane.
-- P and Q are its two squared endpoint overlaps.
theorem planar_budget (P Q residual : Rat) (nonneg : 0 ≤ residual)
    (budget : P+Q+residual = 1) (u : Rat) (hp : 1-u ≤ P) (hq : u ≤ Q) :
    residual = 0 ∧ P = 1-u ∧ Q = u := by grind

-- If a two-dimensional orbit first reaches an orthogonal endpoint at N,
-- the rotation axis is perpendicular to its initial Bloch vector.
-- The first two transition probabilities satisfy p2 = 4*p1*(1-p1).
theorem saturated_plane (N : Nat) (h : 2 < N) (p1 p2 : Rat)
    (first : N*p1 = 1) (second : N*p2 = 2)
    (repeatLaw : p2 = 4*p1*(1-p1)) : False := by
  have lt : (2:Rat) < N := Rat.natCast_lt_natCast.mpr h
  have a := congrArg (fun r : Rat => r * N) second
  have b := congrArg (fun r : Rat => r*r) first
  have c := congrArg (fun r : Rat => r*N) first
  grind
end Distinction.Repetition
