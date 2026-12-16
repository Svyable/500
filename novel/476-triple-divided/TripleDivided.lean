/-!
# Rota rank six, characteristic three: triple-repartition divided count
# (core-only Lean)

This file certifies the abstract / arithmetic core of the lane described
in `README.md`.  It does **not** prove Rota's basis conjecture in
dimension six in characteristic three, and it does not address arbitrary
rank-six matroids.

Setup (written part, `README.md`): for three rainbow bases
`B1, B2, B3` (columns indexed by colour `i = 0, …, 5`), a triple
repartition is `π = (π_0, …, π_5) ∈ (S₃)⁶`, where new basis `k` gets
column `v^{(π_i(k))}_i` in colour `i`.  The signed count is

  `F = Σ_π (∏ i, sgn (π_i)) · ∏ k, det (new basis k)`.

Cyclically permuting the new-basis labels `k` preserves every weight
(a `3`-cycle is even) and acts freely, so `F = 3 · D` where `D` sums
over orbit representatives (`π_0 ∈ {id, (0 1)}`: `2 · 6^5 = 15552`
representatives).  The exact coefficient computation (`check.cpp`,
all conjugacy representatives) gives the stronger divisibility
`F = 48 · G` for an integer polynomial `G`, hence `D = 16 · G`.

What Lean certifies here:

* the orbit / representative arithmetic `46656 = 3 · 15552`;
* the abstract sufficient-test lemma: if the divided count satisfies
  `D - 2 · detprod ≢ 0 (mod 3)` (the two constant-`π` representatives
  each contribute `detprod = det B1 · det B2 · det B3`), then some
  nonconstant representative has weight `≢ 0 (mod 3)`, i.e. all three
  new determinants are nonzero mod `3` — a genuine nonconstant triple
  repartition into rainbow bases in characteristic three;
* the reduction of that test, using `D = 16 · G`, to
  `G + detprod ≢ 0 (mod 3)`;
* constant-`π` sign arithmetic `s^6 = 1` for `s = ±1`;
* the coefficient values `{0, 48, -48}` are divisible by `48`, and the
  comparison with the prior six-mark table: `E(a)` mod `3` lives on
  cycle types `2²·1²` and `4·1²` (with fixed points), while the triple
  support types `{(2,2,2), (3,3), (4,2), (6)}` are fixed-point-free.
-/

namespace TripleDivided

/-- Orbit arithmetic: `(S₃)⁶` has `46656` elements, the free cyclic
action on new-basis labels has orbits of size `3`, and there are
`2 · 6^5 = 15552` orbit representatives. -/
theorem orbit_arithmetic :
    6 ^ 6 = 46656 ∧ 46656 = 3 * 15552 ∧ 2 * 6 ^ 5 = 15552 := by
  decide

/-- A constant repartition `π_i = τ` for all `i` contributes sign
`(sgn τ)^6 = 1`, for either sign value. -/
theorem constant_sign (s : Int) (h : s = 1 ∨ s = -1) : s ^ 6 = 1 := by
  rcases h with rfl | rfl <;> decide

/-- If every term of a list is `0 mod 3`, so is the sum. -/
theorem sum_emod_three_eq_zero :
    ∀ l : List Int, (∀ x ∈ l, x % 3 = 0) → l.sum % 3 = 0
  | [], _ => by decide
  | x :: xs, h => by
      have hx : x % 3 = 0 := h x (by simp)
      have hxs : xs.sum % 3 = 0 :=
        sum_emod_three_eq_zero xs (fun y hy => h y (by simp [hy]))
      simp only [List.sum_cons]
      omega

/-- Contrapositive form: a sum that is nonzero mod `3` has a term that
is nonzero mod `3`.  Constructive induction; no choice. -/
theorem exists_emod_three_ne_zero :
    ∀ l : List Int, l.sum % 3 ≠ 0 → ∃ x ∈ l, x % 3 ≠ 0
  | [], h => by simp at h
  | x :: xs, h => by
      by_cases hx : x % 3 = 0
      · have hxs : xs.sum % 3 ≠ 0 := by
          intro hsum
          apply h
          simp only [List.sum_cons]
          omega
        obtain ⟨y, hy, hy3⟩ := exists_emod_three_ne_zero xs hxs
        exact ⟨y, by simp [hy], hy3⟩
      · exact ⟨x, by simp, hx⟩

/-- **Sufficient test (abstract core).**  Let `others` be the weights of
the nonconstant orbit representatives and `detprod` the common weight
of the two constant representatives, so the divided count is
`D = 2 * detprod + others.sum`.  If `D - 2 * detprod ≢ 0 (mod 3)` then
some nonconstant representative has weight `≢ 0 (mod 3)`; in the
geometric setting that weight is `±` a product of three determinants,
so all three new bases are bases mod `3`. -/
theorem sufficient_test (detprod : Int) (others : List Int)
    (h : (2 * detprod + others.sum - 2 * detprod) % 3 ≠ 0) :
    ∃ w ∈ others, w % 3 ≠ 0 := by
  apply exists_emod_three_ne_zero
  have : (2 * detprod + others.sum - 2 * detprod) = others.sum := by omega
  rw [this] at h
  exact h

/-- Using the coefficient theorem `F = 48 * G`, the divided count is
`D = F / 3 = 16 * G`, and the sufficient test
`D - 2 * detprod ≢ 0 (mod 3)` is equivalent to
`G + detprod ≢ 0 (mod 3)`. -/
theorem test_reduction (G detprod : Int) :
    (16 * G - 2 * detprod) % 3 = (G + detprod) % 3 := by
  omega

/-- The exact coefficient values found by `check.cpp` are all divisible
by `48`; this is the arithmetic content of `F = 48 * G`. -/
theorem coeff_values_divisible :
    ∀ c ∈ ([0, 48, -48] : List Int), c % 48 = 0 := by
  decide

/-- Prior six-mark coefficients by cycle type
`1^6, 2·1^4, 3·1^3, 2^2·1^2, 4·1^2, 3·2·1, 5·1, 2^3, 4·2, 3^2, 6`
(recomputed in `novel/476-char23-divided`).  Mod `3` only the
`2^2·1^2` coefficient `2` and the `4·1^2` coefficient `1` survive:
the characteristic-three form `E(a)` lives on cycle types with fixed
points, disjoint in flavour from the fixed-point-free triple support
types `{(2,2,2), (3,3), (4,2), (6)}`.  No identity between `G` and
`E(a)` is claimed. -/
def sixMarkCoeffs : List Int :=
  [1536, 1536, 0, -1024, 256, -1152, 576, 6144, 768, 5376, -384]

theorem six_mark_mod_three :
    sixMarkCoeffs.map (fun c => c % 3) =
      [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0] := by
  decide

/-- The triple support cycle types, as partitions of `6`, are
fixed-point-free: no part equals `1`. -/
theorem support_types_fixed_point_free :
    ∀ t ∈ ([[2, 2, 2], [3, 3], [4, 2], [6]] : List (List Nat)),
      (∀ p ∈ t, p ≠ 1) ∧ t.sum = 6 := by
  decide

#print axioms orbit_arithmetic
#print axioms constant_sign
#print axioms sum_emod_three_eq_zero
#print axioms exists_emod_three_ne_zero
#print axioms sufficient_test
#print axioms test_reduction
#print axioms coeff_values_divisible
#print axioms six_mark_mod_three
#print axioms support_types_fixed_point_free

end TripleDivided
