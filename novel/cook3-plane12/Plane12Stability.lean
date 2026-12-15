/- Atlas 320 order-12 residual: quantitative stability of the
   fractional collapse, core Lean, no Mathlib.

   The residual incidence N (130 x 40, entries in [0,1], row sums 4)
   collapses to integral when its squared mass is exactly 520.
   This file proves the quantitative version with a common
   denominator D (entry x = a / D, 0 <= a <= D):

     D * min(a, D - a) <= 2 * a * (D - a)          (entrywise, sharp)

   Summing over all 5200 entries and dividing by D^2 gives
     sum of min(x, 1 - x) <= 2 * (520 - sum of x^2) = 2 * delta,
   so a fractional residual whose Gram-trace defect is delta is
   within total rounding distance 2*delta of an integral matrix.
   In particular delta < 1/4 forces every row to round to sum 4
   and delta < 1/8 forces rounded Gram off-diagonals to 1
   (written translation in README).  The residual gap is therefore
   finite and certifiable: an exact rational candidate with defect
   below threshold rounds to a decomposition, or no candidate
   exists.  Order 12 is NOT decided. -/

/-- Rounding distance of a scaled entry `a / D` to `{0, 1}`, scaled
    back by `D`. -/
def distD (D a : Nat) : Nat := min a (D - a)

/-- Entrywise stability, sharp at `a = D / 2` (equality) and at the
    integral endpoints `a = 0`, `a = D` (both sides 0). -/
theorem entry_stability (D a : Nat) (ha : a ≤ D) :
    D * distD D a ≤ 2 * (a * (D - a)) := by
  unfold distD
  by_cases h : a ≤ D - a
  · rw [Nat.min_eq_left h]
    -- D * a <= 2 * (a * (D - a)), since D <= 2 * (D - a)
    have hD : D ≤ 2 * (D - a) := by omega
    calc D * a = a * D := Nat.mul_comm D a
      _ ≤ a * (2 * (D - a)) := Nat.mul_le_mul_left a hD
      _ = 2 * (a * (D - a)) := by ac_rfl
  · have h' : D - a ≤ a := by omega
    rw [Nat.min_eq_right h']
    -- D * (D - a) <= 2 * (a * (D - a)), since D <= 2 * a
    have hD : D ≤ 2 * a := by omega
    calc D * (D - a) ≤ (2 * a) * (D - a) :=
          Nat.mul_le_mul_right (D - a) hD
      _ = 2 * (a * (D - a)) := by ac_rfl

/-- Exact collapse endpoint: zero defect at an entry forces it
    integral.  (The sum version is the known collapse; stability
    above is the quantitative extension.) -/
theorem entry_collapse (D a : Nat) (ha : a ≤ D)
    (hdef : a * (D - a) = 0) : a = 0 ∨ a = D := by
  rcases Nat.mul_eq_zero.mp hdef with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

/-- Sum of rounding distances over a list of scaled entries. -/
def sumDist (D : Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => distD D a + sumDist D xs

/-- Sum of defects `a * (D - a)` over a list of scaled entries. -/
def sumDefect (D : Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => a * (D - a) + sumDefect D xs

/-- List stability: total scaled rounding distance is at most
    twice the total defect, for any finite entry list (in
    particular the 5200 residual entries). -/
theorem list_stability (D : Nat) (xs : List Nat)
    (hxs : ∀ a ∈ xs, a ≤ D) :
    D * sumDist D xs ≤ 2 * sumDefect D xs := by
  induction xs with
  | nil => simp [sumDist, sumDefect]
  | cons a xs ih =>
    have ha : a ≤ D := hxs a (by simp)
    have htail : ∀ b ∈ xs, b ≤ D :=
      fun b hb => hxs b (List.mem_cons_of_mem a hb)
    have h1 := entry_stability D a ha
    have h2 := ih htail
    simp only [sumDist, sumDefect]
    rw [Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add h1 h2

/-- Number of entries whose scaled rounding distance exceeds `t`. -/
def countFar (D t : Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => (if t < distD D a then 1 else 0) + countFar D t xs

/-- Markov bound: far entries are few.  Combined with stability,
    `t * countFar <= sumDist` and `D * sumDist <= 2 * sumDefect`
    bound the number of non-near-integral entries by the defect:
    a finite, checkable certificate size. -/
theorem countFar_le (D t : Nat) (xs : List Nat) :
    t * countFar D t xs ≤ sumDist D xs := by
  induction xs with
  | nil => simp [countFar, sumDist]
  | cons a xs ih =>
    simp only [countFar, sumDist]
    by_cases h : t < distD D a
    · simp only [h, ↓reduceIte, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (by omega) ih
    · simp only [h, ↓reduceIte, Nat.zero_add]
      exact Nat.le_add_left_of_le ih

/-- Residual counts (written setup): 40 residual lines, 130 exterior
    points, 520 incidences, 5200 entries. -/
example : 40 * 13 = 520 ∧ 130 * 4 = 520 ∧ 130 * 40 = 5200 := by decide

/-- Sharpness boundary: `D = 10, a = 5` is equality
    `10 * 5 = 2 * (5 * 5)`; endpoints are 0 = 0. -/
example : 10 * distD 10 5 = 2 * (5 * (10 - 5)) := by decide
example : 10 * distD 10 0 = 0 ∧ 10 * distD 10 10 = 0 := by decide

/-- Uniform fractional control `x = 1/10` (a = 1, D = 10): defect
    per entry 9, scaled distance 1; stability holds with slack,
    and its Gram off-diagonal 13/10 /= 1 is checked in the
    independent checker. -/
example : 10 * distD 10 1 ≤ 2 * (1 * (10 - 1)) := by decide

#print axioms entry_stability
#print axioms entry_collapse
#print axioms list_stability
#print axioms countFar_le
