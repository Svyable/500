/-!
Atlas #339 lane #4: Erdős matching (r, n, s) = (8, 25, 3), pattern core.

Core Lean only. Exact milestone arithmetic and the abstract dual-bound
step used by `check_pattern.py`: a componentwise-dominated list has no
larger sum. The dual certificate itself is checked in exact integers by
the Python checker; this file does not prove f(25; 8, 3) <= 591261.
-/
namespace ProofAtlas500.MatchingR8

/-- Binomial coefficient (core Lean, no Mathlib). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Clique C(23,8), 2-star C(25,8)-C(23,8); the star wins: 591261. -/
theorem target_arithmetic :
    binom 23 8 = 490314 ∧ binom 25 8 = 1081575 ∧
    binom 25 8 - binom 23 8 = 591261 ∧ 490314 < 591261 := by
  decide

/-- Scaled dual objective at D = 2 (weights in the certificate are
half-integers, stored doubled). -/
theorem scaled_target : 2 * 591261 = 1182522 := by decide

/-- Abstract dual-bound step: pointwise domination bounds the sum.
In the checker, `a` is A^T(2w) truncated against `2*cnt` via slacks;
this is the inequality that turns dual feasibility plus the objective
identity into the pattern bound. -/
inductive LeList : List Nat → List Nat → Prop
  | nil : LeList [] []
  | cons {x y : Nat} {a c : List Nat} :
      x ≤ y → LeList a c → LeList (x :: a) (y :: c)

theorem sum_le_of_leList {a c : List Nat}
    (h : LeList a c) : a.sum ≤ c.sum := by
  induction h with
  | nil => exact Nat.le_refl 0
  | cons hxy _ ih =>
      simp only [List.sum_cons]
      exact Nat.add_le_add hxy ih

/-- Pair-row shape: two pattern values in [0,1] with x + y <= 1 cannot
both exceed 1/2 (scaled by 2: the form the checker verifies). -/
theorem pair_not_both_large {x y : Nat} (h : x + y ≤ 2) :
    ¬ (2 ≤ x ∧ 2 ≤ y) := by omega

/-- Matching-row shape, scaled by 2: three values summing to at most 4
cannot all be at least 2. -/
theorem matching_not_all_large {x y z : Nat} (h : x + y + z ≤ 4) :
    ¬ (2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z) := by omega

#print axioms target_arithmetic
#print axioms scaled_target
#print axioms sum_le_of_leList
#print axioms pair_not_both_large
#print axioms matching_not_all_large

end ProofAtlas500.MatchingR8
