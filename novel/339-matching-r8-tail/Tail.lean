/-!
Atlas #339: Erdős matching (r, n, k) = (8, 25, 3), first-five/six-coordinate
pattern core.

Core Lean only (no Mathlib). Exact milestone arithmetic and the abstract
scaled dual-bound step used by `check.py`: for integer pattern values
`x i ∈ {0, 1}` (the fractional case is the same argument over ℝ), weighted
row coefficients `A i`, and pattern counts `cnt i`,

  ∑ cnt i * x i ≤ ∑ A i * x i + ∑ max 0 (cnt i - A i).

Combined with the row inequalities `∑ A i * x i ≤ R` (each certificate row
is valid: shift, canonical pair, or matching) this gives the pattern bound
`∑ cnt i * x i ≤ R + ∑ max 0 (cnt i - A i)`, which `check.py` evaluates in
exact integers to `D * 591261` for H = 5 (D = 32) and H = 6.

This file does not prove f(25; 8, 3) ≤ 591261 for arbitrary families.
-/
namespace ProofAtlas500.MatchingR8Tail

/-- Binomial coefficient (core Lean, no Mathlib). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Clique C(23,8), 2-star C(25,8) - C(23,8); the star wins: 591261. -/
theorem target_arithmetic :
    binom 23 8 = 490314 ∧ binom 25 8 = 1081575 ∧
    binom 25 8 - binom 23 8 = 591261 ∧ 490314 < 591261 := by
  decide

/-- Pattern counts: H = 5 heads C(22,5), H = 6 heads C(23,6). -/
theorem pattern_counts :
    binom 22 5 = 26334 ∧ binom 23 6 = 100947 ∧
    binom 24 7 = 346104 ∧ binom 25 8 = 1081575 := by
  decide

/-- Scaled target at the H = 5 certificate denominator D = 32. -/
theorem scaled_target_h5 : 32 * 591261 = 18920352 := by decide

/-- One pattern's slack step: if `0 ≤ x ≤ 1` is an integer indicator then
`(cnt - A) * x ≤ max 0 (cnt - A)`. -/
theorem slack_step {cnt A x : Int} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (cnt - A) * x ≤ max 0 (cnt - A) := by
  have hx : x = 0 ∨ x = 1 := by omega
  rcases hx with rfl | rfl
  · omega
  · omega

/-- Abstract dual-bound step over lists of (cnt, A, x) triples. -/
theorem dual_bound_step :
    ∀ (l : List (Int × Int × Int)),
      (∀ t ∈ l, 0 ≤ t.2.2 ∧ t.2.2 ≤ 1) →
      (l.map fun t => t.1 * t.2.2).sum ≤
        (l.map fun t => t.2.1 * t.2.2).sum +
          (l.map fun t => max 0 (t.1 - t.2.1)).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons t l ih =>
      intro h
      have ht := h t (by simp)
      have hl : ∀ u ∈ l, 0 ≤ u.2.2 ∧ u.2.2 ≤ 1 :=
        fun u hu => h u (List.mem_cons_of_mem t hu)
      have step := slack_step (cnt := t.1) (A := t.2.1) (x := t.2.2) ht.1 ht.2
      have rest := ih hl
      simp only [List.map_cons, List.sum_cons]
      -- t.1 * x = t.2.1 * x + (t.1 - t.2.1) * x
      have decomp : (t.1 - t.2.1) * t.2.2 = t.1 * t.2.2 - t.2.1 * t.2.2 :=
        Int.sub_mul t.1 t.2.1 t.2.2
      omega

/-- Pair-row shape: two values in [0,1] with x + y ≤ 1 cannot both
exceed 1/2 (scaled by 2). -/
theorem pair_not_both_large {x y : Nat} (h : x + y ≤ 2) :
    ¬ (2 ≤ x ∧ 2 ≤ y) := by omega

/-- Matching-row shape, scaled by 2: three values summing to at most 4
cannot all be at least 2. -/
theorem matching_not_all_large {x y z : Nat} (h : x + y + z ≤ 4) :
    ¬ (2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z) := by omega

/-- Full certificate scaled bound at D = 2048:
B = 1210903022 satisfies D*591261 < B < D*591262. -/
theorem scaled_full_bound :
    2048 * 591261 < 1210903022 ∧ 1210903022 < 2048 * 591262 := by
  omega

/-- Certificate-lemma conclusion: D*|F| <= B < D*591262 forces
|F| <= 591261. -/
theorem cert_conclusion {D B F : Nat} (h : D * F ≤ B)
    (hB : B < D * 591262) : F ≤ 591261 := by
  rcases Nat.lt_or_ge F 591262 with hF | hF
  · omega
  · have hmul := Nat.mul_le_mul_left D hF
    omega

#print axioms target_arithmetic
#print axioms pattern_counts
#print axioms scaled_target_h5
#print axioms slack_step
#print axioms dual_bound_step
#print axioms pair_not_both_large
#print axioms matching_not_all_large
#print axioms scaled_full_bound
#print axioms cert_conclusion

end ProofAtlas500.MatchingR8Tail
