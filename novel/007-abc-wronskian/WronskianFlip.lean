/-!
# abc Wronskian flip — exact multiplier, height dichotomy, overshoot wall

Continuation of `novel/007-abc-wronskian` (deficit accounting + lattice
cancellation).  **No abc claim**: every theorem is a conditional
implication / exact obstruction; nothing bounds coprime `A + B = C`
unconditionally, and Alpöge abc remains CLAIM (definition unpublished).

Beginners backwards from the flip.  The residual flip lemma is: for
every coprime triple, exhibit a combination `L = u·W₁ + v·W₂ ≠ 0`
(arithmetic-derivative `W₁`, Buium `δ₃` `W₂`, or any pair with
`defect ∣ W₂`) with `defect ∣ L` and `|L| ≤ A·B·K`, `K = o(C)`.
Geometry first: `L` lives on a 2D lattice; divisibility is one
congruence condition, smallness is one archimedean ball.  This file
pins exactly what the congruence costs in coefficient height and
what the ball costs in cancellation — the two prices cannot both
be avoided:

1. **Exact minimal multiplier** (`dvd_mul_iff_of_split`,
   `multiplier_sharp`): write `defect = g·e'`, `|W₁| = g·w'` with
   `gcd(e', w') = 1` (so `g = gcd(defect, |W₁|)`,
   `e' = defect / gcd(defect, |W₁|)`).  Then
   `defect ∣ u·W₁ ⟺ e' ∣ u`.  The earlier sufficient condition
   (multiplier a multiple of the unpaid deficit `e`) is sharpened:
   `e'` is necessary, and `e' ∣ e` (`e'_dvd_e_of_partial`), so the
   exact penalty is `e'`, never worse than `e`, sometimes better.
2. **Height dichotomy** (`combo_multiplier_dvd`, `height_of_ne_zero`,
   `small_combo_classification`): any defect-divisible combination
   `L = u·W₁ + v·W₂` with `defect ∣ W₂` has `e' ∣ u`.  Hence either
   `u = 0` or `|u| ≥ e'`.  Coefficient height at least `e'` is
   forced — `e'` is unbounded in general (checker: `e' = 4` at
   `(1,7,8)`, census maximum reported in README), so no fixed
   small-coefficient template uniformizes.
3. **Overshoot wall** (`overshoot`, `no_cancellation_of_bounded_height`,
   `cancellation_mandatory`): if `v ≠ 0` and `|L| ≤ M` then
   `|W₂| ≤ M + |u|·|W₁|`.  Cancelling the huge `W₂` down to size
   `M` forces `|u| ≥ (|W₂| − M)/|W₁|` — height again, now priced
   by the size ratio.  If instead `v = 0`, then `|L| ≥ e'·|W₁|`:
   the penalty `e'` is paid in size.  **Exact wall:** a small
   defect-divisible `L ≠ 0` pays `e'` in size, or pays
   `(|W₂| − M)/|W₁|` in coefficient height to cancel, or is a
   multiple of `W₂` alone.  There is no fourth option for this
   two-generator lattice; a real squeeze object must change the
   lattice (new derivation / geometry), not tune coefficients.

Controls: rescue `(4,5,9)` saturates the height bound (`e' = 3`,
`u = −3`) and nearly saturates overshoot (`60 ≤ 20 + 48`);
`(1,7,8)` is the falsifier shape (`e' = 4`, `W₁ = 1`, `W₂ = −112`:
no `u` with `0 < |u| ≤ 3` is defect-divisible at any `v`, and
cancellation at `K = 1` needs `|u| ≥ 105`).

Labels: conditional implications + exact obstruction, PURE
(core Lean 4.36, no Mathlib).  Finite census in checker is
computational, not a uniform theorem.
-/

namespace WronskianFlip

/-! ## 1. Exact minimal multiplier -/

/-- Exact multiplier classification.  With `defect = g·e'`,
`W = g·w'`, `gcd(e', w') = 1`, `g > 0`:
`defect ∣ u·W ⟺ e' ∣ u`.  Necessity is the new content; the
previous lane had only sufficiency for the coarser deficit `e`. -/
theorem dvd_mul_iff_of_split
    (g e' w' u : Nat) (hg : 0 < g) (hcop : Nat.Coprime e' w') :
    (g * e' ∣ u * (g * w')) ↔ e' ∣ u := by
  constructor
  · intro h
    have h1 : g * e' ∣ g * (u * w') := by
      have : u * (g * w') = g * (u * w') := by ac_rfl
      rwa [this] at h
    have h2 : e' ∣ u * w' := Nat.dvd_of_mul_dvd_mul_left hg h1
    exact Nat.Coprime.dvd_of_dvd_mul_right hcop h2
  · intro h
    obtain ⟨t, ht⟩ := h
    refine ⟨t * w', ?_⟩
    rw [ht]
    ac_rfl

/-- Sharpness: multiplier `u = e'` itself works, so `e'` is the
exact minimum positive multiplier buying full divisibility. -/
theorem multiplier_sharp
    (g e' w' : Nat) (hg : 0 < g) (hcop : Nat.Coprime e' w') :
    g * e' ∣ e' * (g * w') :=
  (dvd_mul_iff_of_split g e' w' e' hg hcop).mpr (Nat.dvd_refl e')

/-- Sharper penalty divides the old penalty: if partial divisibility
`d ∣ W` with `defect = d·e` holds, then the exact multiplier
`e' ∣ e`.  Deficit accounting with `e'` in place of `e` is never
worse and is exact. -/
theorem e'_dvd_e_of_partial
    (g e' w' d e : Nat) (hg : 0 < g) (hcop : Nat.Coprime e' w')
    (hdefect : g * e' = d * e) (hd : d ∣ g * w') :
    e' ∣ e := by
  apply (dvd_mul_iff_of_split g e' w' e hg hcop).mp
  obtain ⟨s, hs⟩ := hd
  refine ⟨s, ?_⟩
  rw [hdefect, hs]
  ac_rfl

/-! ## 2. Height dichotomy for combinations -/

/-- Any defect-divisible combination `L = u·W₁ + v·W₂` with
`defect ∣ W₂` forces `e' ∣ |u|`, where `defect = g·e'`,
`|W₁| = g·w'`, `gcd(e', w') = 1`.  The `W₂` term cannot help
divisibility at all — it is already divisible — so the whole
congruence cost lands on the coefficient `u`. -/
theorem combo_multiplier_dvd
    (g e' w' : Nat) (u v W₁ W₂ : Int)
    (hg : 0 < g) (hcop : Nat.Coprime e' w')
    (hW₁ : W₁.natAbs = g * w')
    (h₂ : ((g * e' : Nat) : Int) ∣ W₂)
    (hL : ((g * e' : Nat) : Int) ∣ u * W₁ + v * W₂) :
    e' ∣ u.natAbs := by
  have hdiv : ((g * e' : Nat) : Int) ∣ u * W₁ := by
    have hv : ((g * e' : Nat) : Int) ∣ v * W₂ :=
      Int.dvd_mul_of_dvd_right h₂ (b := v)
    have hsub := Int.dvd_sub hL hv
    have heq : (u * W₁ + v * W₂) - v * W₂ = u * W₁ := by omega
    rwa [heq] at hsub
  obtain ⟨q, hq⟩ := hdiv
  have hnat : g * e' ∣ u.natAbs * (g * w') := by
    refine ⟨q.natAbs, ?_⟩
    have h1 : (u * W₁).natAbs = u.natAbs * (g * w') := by
      rw [Int.natAbs_mul, hW₁]
    have h2 : (u * W₁).natAbs = (g * e') * q.natAbs := by
      rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
    rw [← h1, h2]
  exact (dvd_mul_iff_of_split g e' w' u.natAbs hg hcop).mp hnat

/-- Height floor: a nonzero coefficient in a defect-divisible
combination has `|u| ≥ e'` (when `e' > 0`). -/
theorem height_of_ne_zero
    (e' : Nat) (u : Int) (hu : u ≠ 0)
    (hdvd : e' ∣ u.natAbs) :
    e' ≤ u.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr hu) hdvd

/-! ## 3. Overshoot wall -/

/-- Overshoot: cancelling `v·W₂` (`v ≠ 0`) down to `L` forces
`|W₂| ≤ |L| + |u|·|W₁|`.  Coefficient height must cover the size
ratio `|W₂| / |W₁|`; bounded coefficients cannot cancel a huge
second Wronskian. -/
theorem overshoot
    (u v W₁ W₂ : Int) (hv : v ≠ 0) :
    W₂.natAbs ≤ (u * W₁ + v * W₂).natAbs + u.natAbs * W₁.natAbs := by
  have h1 : W₂.natAbs ≤ (v * W₂).natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left W₂.natAbs (Int.natAbs_pos.mpr hv)
  have h2 : (v * W₂).natAbs
      ≤ (u * W₁ + v * W₂).natAbs + (u * W₁).natAbs := by
    have heq : v * W₂ = (u * W₁ + v * W₂) - u * W₁ := by omega
    have hle := Int.natAbs_sub_le (u * W₁ + v * W₂) (u * W₁)
    rwa [← heq] at hle
  have h3 : (u * W₁).natAbs = u.natAbs * W₁.natAbs := Int.natAbs_mul u W₁
  rw [h3] at h2
  exact Nat.le_trans h1 h2

/-- Exact wall / classification.  A defect-divisible combination
with `|L| ≤ M` satisfies `e' ∣ |u|` and one of:
(a) `v = 0` and (`u = 0` or penalty paid in size: `e'·|W₁| ≤ M`);
(b) `v ≠ 0` and overshoot bound `|W₂| ≤ M + |u|·|W₁|`
    (height paid to cancel; includes `u = 0`, i.e. `L` a multiple
    of `W₂` alone, forcing `|W₂| ≤ M`).
No fourth option exists for this lattice. -/
theorem small_combo_classification
    (g e' w' M : Nat) (u v W₁ W₂ : Int)
    (hg : 0 < g) (hcop : Nat.Coprime e' w')
    (hW₁ : W₁.natAbs = g * w')
    (h₂ : ((g * e' : Nat) : Int) ∣ W₂)
    (hL : ((g * e' : Nat) : Int) ∣ u * W₁ + v * W₂)
    (hsize : (u * W₁ + v * W₂).natAbs ≤ M) :
    e' ∣ u.natAbs ∧
    ((v = 0 ∧ (u = 0 ∨ e' * W₁.natAbs ≤ M)) ∨
     (v ≠ 0 ∧ W₂.natAbs ≤ M + u.natAbs * W₁.natAbs)) := by
  have hdvd := combo_multiplier_dvd g e' w' u v W₁ W₂ hg hcop hW₁ h₂ hL
  refine ⟨hdvd, ?_⟩
  by_cases hv : v = 0
  · left
    refine ⟨hv, ?_⟩
    by_cases hu : u = 0
    · exact Or.inl hu
    · right
      have hheight : e' ≤ u.natAbs := height_of_ne_zero e' u hu hdvd
      have hLsize : (u * W₁ + v * W₂).natAbs = u.natAbs * W₁.natAbs := by
        rw [hv, Int.zero_mul, Int.add_zero, Int.natAbs_mul]
      rw [hLsize] at hsize
      exact Nat.le_trans
        (Nat.mul_le_mul_right W₁.natAbs hheight) hsize
  · right
    refine ⟨hv, ?_⟩
    exact Nat.le_trans (overshoot u v W₁ W₂ hv)
      (Nat.add_le_add_right hsize _)

/-- Bounded-height obstruction: if `M + U·|W₁| < |W₂|` and
`|u| ≤ U`, cancellation is impossible — `v = 0`, so the penalty
must be paid in size (`u = 0` or `e'·|W₁| ≤ M`).  This kills every
fixed-coefficient rescue template wherever `|W₂|` outgrows
`M + U·|W₁|`, which the checker shows is the generic case. -/
theorem no_cancellation_of_bounded_height
    (g e' w' M U : Nat) (u v W₁ W₂ : Int)
    (hg : 0 < g) (hcop : Nat.Coprime e' w')
    (hW₁ : W₁.natAbs = g * w')
    (h₂ : ((g * e' : Nat) : Int) ∣ W₂)
    (hL : ((g * e' : Nat) : Int) ∣ u * W₁ + v * W₂)
    (hsize : (u * W₁ + v * W₂).natAbs ≤ M)
    (hU : u.natAbs ≤ U)
    (hbig : M + U * W₁.natAbs < W₂.natAbs) :
    v = 0 ∧ (u = 0 ∨ e' * W₁.natAbs ≤ M) := by
  obtain ⟨_, hclass⟩ := small_combo_classification g e' w' M u v W₁ W₂
    hg hcop hW₁ h₂ hL hsize
  rcases hclass with h | ⟨hv, hover⟩
  · exact h
  · exfalso
    have hle : M + u.natAbs * W₁.natAbs ≤ M + U * W₁.natAbs :=
      Nat.add_le_add_left (Nat.mul_le_mul_right W₁.natAbs hU) M
    exact Nat.not_lt.mpr (Nat.le_trans hover hle) hbig

/-- Cancellation mandatory: if the size penalty alone busts the
budget (`M < e'·|W₁|`) and `L ≠ 0` is small and defect-divisible,
then `v ≠ 0` and height must satisfy the overshoot bound.
Together with `height_of_ne_zero`: `e' ∣ u`, `|u| ≥ e'`, and
`|W₂| ≤ M + |u|·|W₁|` — both prices are visible at once. -/
theorem cancellation_mandatory
    (g e' w' M : Nat) (u v W₁ W₂ : Int)
    (hg : 0 < g) (hcop : Nat.Coprime e' w')
    (hW₁ : W₁.natAbs = g * w')
    (h₂ : ((g * e' : Nat) : Int) ∣ W₂)
    (hL : ((g * e' : Nat) : Int) ∣ u * W₁ + v * W₂)
    (hsize : (u * W₁ + v * W₂).natAbs ≤ M)
    (hne : u * W₁ + v * W₂ ≠ 0)
    (hpenalty : M < e' * W₁.natAbs) :
    v ≠ 0 ∧ W₂.natAbs ≤ M + u.natAbs * W₁.natAbs ∧ e' ∣ u.natAbs := by
  obtain ⟨hdvd, hclass⟩ := small_combo_classification g e' w' M u v W₁ W₂
    hg hcop hW₁ h₂ hL hsize
  rcases hclass with ⟨hv, hu⟩ | ⟨hv, hover⟩
  · exfalso
    rcases hu with hu0 | hle
    · apply hne
      rw [hu0, hv, Int.zero_mul, Int.zero_mul, Int.add_zero]
    · exact Nat.not_lt.mpr hle hpenalty
  · exact ⟨hv, hover, hdvd⟩

/-! ## 4. Controls -/

/-- Positive control `(4,5,9)`: `defect = 6 = 2·3`, `|W₁| = 16 = 2·8`,
`gcd(3,8) = 1`, so `e' = 3`.  Rescue coefficient `u = −3` saturates
the height floor `|u| ≥ e'` exactly; overshoot `60 ≤ 20 + 3·16 = 68`
is near-tight.  Values recomputed by checker. -/
theorem control_rescue_saturates_height :
    Nat.Coprime 3 8 ∧ (3 : Nat) ∣ (-3 : Int).natAbs ∧
    (-3 : Int).natAbs = 3 ∧ (60 : Nat) ≤ 20 + 3 * 16 := by decide

/-- Negative control: multipliers `1, 2` at `(4,5,9)` cannot buy
divisibility (`3 ∤ 1`, `3 ∤ 2`), at any `v` — the `W₂` term is
already divisible and cannot repair the congruence. -/
theorem control_small_multipliers_fail (v : Int) :
    ¬ ((6 : Nat) : Int) ∣ 1 * (-16) + v * (-60) ∧
    ¬ ((6 : Nat) : Int) ∣ 2 * (-16) + v * (-60) := by
  constructor
  · intro h
    have hdvd := combo_multiplier_dvd 2 3 8 1 v (-16) (-60)
      (by decide) (by decide) (by decide) (by decide) h
    exact absurd hdvd (by decide)
  · intro h
    have hdvd := combo_multiplier_dvd 2 3 8 2 v (-16) (-60)
      (by decide) (by decide) (by decide) (by decide) h
    exact absurd hdvd (by decide)

/-- Falsifier shape `(1,7,8)`: `defect = 4 = 1·4`, `W₁ = 1 = 1·1`,
`e' = 4`, `W₂ = −112`.  No coefficient `u ∈ {1,2,3}` gives a
defect-divisible combination at any `v`; height at least `4` is
forced before size is even discussed. -/
theorem control_falsifier_height (v : Int) :
    ¬ ((4 : Nat) : Int) ∣ 1 * 1 + v * (-112) ∧
    ¬ ((4 : Nat) : Int) ∣ 2 * 1 + v * (-112) ∧
    ¬ ((4 : Nat) : Int) ∣ 3 * 1 + v * (-112) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · have hdvd := combo_multiplier_dvd 1 4 1 1 v 1 (-112)
      (by decide) (by decide) (by decide) (by decide) h
    exact absurd hdvd (by decide)
  · have hdvd := combo_multiplier_dvd 1 4 1 2 v 1 (-112)
      (by decide) (by decide) (by decide) (by decide) h
    exact absurd hdvd (by decide)
  · have hdvd := combo_multiplier_dvd 1 4 1 3 v 1 (-112)
      (by decide) (by decide) (by decide) (by decide) h
    exact absurd hdvd (by decide)

/-- Boundary control: `u = 0` pays with `W₂` alone.  At `(4,5,9)`,
`L = W₂ = −60` is defect-divisible but needs `K = 3`
(`60 > 4·5·1`, `60 ≤ 4·5·3`); height dichotomy's `u = 0` branch
is exactly the uncancelled huge Wronskian. -/
theorem control_u_zero_branch :
    ((6 : Nat) : Int) ∣ 0 * (-16) + 1 * (-60) ∧
    ¬ (60 : Nat) ≤ 4 * 5 * 1 ∧ (60 : Nat) ≤ 4 * 5 * 3 := by decide

/-- Boundary: `e' = defect` when `W₁` is coprime to the defect
(`g = 1`): the full defect must divide `u`.  At `(1,7,8)`,
`u = 4` is the first multiplier that works: `4 ∣ 4·1`. -/
theorem control_full_defect_multiplier :
    (4 : Nat) ∣ 4 * (1 * 1) ∧ ¬ (4 : Nat) ∣ 3 * (1 * 1) := by decide

end WronskianFlip

#print axioms WronskianFlip.dvd_mul_iff_of_split
#print axioms WronskianFlip.multiplier_sharp
#print axioms WronskianFlip.e'_dvd_e_of_partial
#print axioms WronskianFlip.combo_multiplier_dvd
#print axioms WronskianFlip.height_of_ne_zero
#print axioms WronskianFlip.overshoot
#print axioms WronskianFlip.small_combo_classification
#print axioms WronskianFlip.no_cancellation_of_bounded_height
#print axioms WronskianFlip.cancellation_mandatory
#print axioms WronskianFlip.control_rescue_saturates_height
#print axioms WronskianFlip.control_small_multipliers_fail
#print axioms WronskianFlip.control_falsifier_height
#print axioms WronskianFlip.control_u_zero_branch
#print axioms WronskianFlip.control_full_defect_multiplier
