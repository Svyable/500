/-!
# abc Wronskian squeeze — lattice cancellation + deficit accounting

Novel mechanism only.  **No abc claim**: nothing here proves, or assumes,
any bound for coprime `A + B = C`; every theorem is a conditional
implication whose hypotheses are the whole content.

Background shape (Mason–Stothers transport): a derivation `D` gives a
Wronskian `W = A·D B − D A·B`.  If `defect = ABC / rad(ABC)` divides a
nonzero `W` with `|W| ≤ A·B·K`, then `C ≤ rad·K`.  The two classical
candidates split the hypotheses: the arithmetic derivative has small
`|W|` but fails full divisibility (C-side) and can vanish; Buium's
`δ_p` has exact divisibility but `|W|` is huge.

This file isolates three mechanisms that neither candidate alone sees:

1. **Deficit accounting** (`partial_deficit_squeeze`): partial
   divisibility is not worthless.  If only `d ∣ W` where
   `defect = d·e`, the conclusion survives with the unpaid deficit
   `e` as an exact multiplicative penalty: `C ≤ rad·K·e`.
   Full divisibility is the case `e = 1`; a vacuous bound is exactly
   the case where `K·e` is large.  The penalty is sharp
   (`squeeze_sharp`).

2. **Lattice cancellation** (`squeeze_of_lattice`): the squeeze object
   need not be a single Wronskian.  Any integer combination
   `L = u·W₁ + v·W₂` that is nonzero, defect-divisible, and small
   squeezes.  A multiplier can kill a residue class modulo the defect
   (`defect_dvd_mul_of_split`: if `defect = d·e`, `d ∣ W`, `e ∣ u`,
   then `defect ∣ u·W`), and a second, huge-but-divisible Wronskian
   can cancel the archimedean size the multiplier creates.
   Concrete control `(A,B,C) = (4,5,9)`: arithmetic `W₁ = −16`
   (defect `6 ∤ 16`), `δ₃` Wronskian `W₂ = −60` (`6 ∣ 60` but
   `K = 3`), yet `−3·W₁ + W₂ = −12` is defect-divisible with
   `12 ≤ A·B·1`, i.e. `K = 1` — strictly better than either input.
   Checker: this rescue is rare (unique up to swap for `C ≤ 300`,
   `|u| ≤ 5`, `|v| ≤ 2`, `K ≤ 1`), so it is a mechanism to exploit,
   not a theorem that it always fires.

3. **No free lunch** (`scaling_cost`, `combo_can_vanish`): scaling a
   Wronskian by `m` to buy divisibility scales its size by exactly
   `m`; and lattice cancellation can overshoot to `L = 0`, where
   divisibility holds trivially and squeezes nothing.  Any proposed
   squeeze object must pay for its multiplier in `K` and prove
   `L ≠ 0`.  Promotion test for a definition (integer derivative,
   shtuka, …): exhibit `Wᵢ, uᵢ` with `L ≠ 0`, `defect ∣ L`, and
   `|L| ≤ A·B·K` for `K = o(C)` — for every coprime triple.

Labels: conditional implications PURE (core Lean 4.36, no Mathlib).
-/

namespace WronskianSqueeze

/-- Wronskian of a candidate derivation `D` at `(A, B)`. -/
def wronskian (D : Nat → Int) (A B : Nat) : Int :=
  (A : Int) * D B - D A * (B : Int)

/-! ## 1. Deficit accounting -/

/-- Partial divisibility squeezes with exact penalty `e`.
`defect = d * e`, only `d ∣ L` assumed; conclusion `C ≤ rad * K * e`.
`e = 1` is the full Mason–Stothers-shape squeeze; `e > 1` prices
exactly what a partial (e.g. A,B-side-only) divisibility leaves unpaid.
Note coprimality and `A + B = C` are not needed: the algebra is
`defect * rad = A * B * C` plus `d ≤ |L| ≤ A * B * K`. -/
theorem partial_deficit_squeeze
    (A B C rad defect d e L K : Nat)
    (hprod : defect * rad = A * B * C)
    (hsplit : defect = d * e)
    (hdvd : d ∣ L)
    (hL : 0 < L)
    (hsize : L ≤ A * B * K)
    (hAB : 0 < A * B) :
    C ≤ rad * K * e := by
  have hd : d ≤ A * B * K := Nat.le_trans (Nat.le_of_dvd hL hdvd) hsize
  have hmul : (A * B) * C ≤ (A * B) * (rad * K * e) := by
    have h1 : defect * rad ≤ (A * B * K * e) * rad := by
      rw [hsplit]
      have h2 : d * e * rad ≤ (A * B * K) * e * rad :=
        Nat.mul_le_mul_right rad (Nat.mul_le_mul_right e hd)
      calc d * e * rad ≤ (A * B * K) * e * rad := h2
        _ = (A * B * K * e) * rad := by ac_rfl
    rw [hprod] at h1
    have e1 : A * B * C = (A * B) * C := by ac_rfl
    have e2 : A * B * K * e * rad = (A * B) * (rad * K * e) := by ac_rfl
    rw [e1, e2] at h1
    exact h1
  exact Nat.le_of_mul_le_mul_left hmul hAB

/-- Full squeeze is deficit `e = 1`. -/
theorem full_squeeze
    (A B C rad defect L K : Nat)
    (hprod : defect * rad = A * B * C)
    (hdvd : defect ∣ L) (hL : 0 < L)
    (hsize : L ≤ A * B * K) (hAB : 0 < A * B) :
    C ≤ rad * K := by
  have h := partial_deficit_squeeze A B C rad defect defect 1 L K
    hprod (by rw [Nat.mul_one]) hdvd hL hsize hAB
  rwa [Nat.mul_one] at h

/-- Sharpness: the penalty cannot be improved in general.
`A = B = 1, C = 6, rad = 2, defect = 3 = 3 * 1, L = 3, K = 3`
attains `C = rad * K * e` exactly. -/
theorem squeeze_sharp :
    (6 : Nat) = 2 * 3 * 1 ∧ (3 : Nat) ∣ 3 ∧ (3 : Nat) ≤ 1 * 1 * 3 ∧
    (3 : Nat) * 2 = 1 * 1 * 6 := by decide

/-- Contrapositive gate: if `rad * K * e < C`, no such `L` exists.
A proposed squeeze object with parameters below this line is refuted
before any geometry is discussed. -/
theorem no_squeeze_of_lt
    (A B C rad defect d e L K : Nat)
    (hprod : defect * rad = A * B * C)
    (hsplit : defect = d * e)
    (hdvd : d ∣ L) (hL : 0 < L)
    (hsize : L ≤ A * B * K) (hAB : 0 < A * B)
    (hlt : rad * K * e < C) : False :=
  Nat.not_lt.mpr
    (partial_deficit_squeeze A B C rad defect d e L K
      hprod hsplit hdvd hL hsize hAB) hlt

/-! ## 2. Lattice cancellation -/

/-- Residue-killing multiplier: if `defect = d * e`, `d ∣ W`, and the
multiplier `u` is a multiple of the deficit `e`, then `defect ∣ u * W`.
This is how a partially-divisible small Wronskian buys full
divisibility; `scaling_cost` prices the purchase. -/
theorem defect_dvd_mul_of_split
    (defect d e u W : Nat)
    (hsplit : defect = d * e) (hd : d ∣ W) (he : e ∣ u) :
    defect ∣ u * W := by
  obtain ⟨s, hs⟩ := hd
  obtain ⟨t, ht⟩ := he
  refine ⟨t * s, ?_⟩
  rw [hsplit, hs, ht]
  ac_rfl

/-- If the defect divides both Wronskians it divides every integer
combination — cancellation can only shrink the squeeze object. -/
theorem defect_dvd_combo
    (defect : Nat) (u v W₁ W₂ : Int)
    (h₁ : (defect : Int) ∣ W₁) (h₂ : (defect : Int) ∣ W₂) :
    (defect : Int) ∣ u * W₁ + v * W₂ :=
  Int.dvd_add (Int.dvd_mul_of_dvd_right (b := u) h₁)
    (Int.dvd_mul_of_dvd_right (b := v) h₂)

/-- Lattice squeeze: one small, nonzero, defect-divisible combination
`L = u·W₁ + v·W₂` suffices; neither `W₁` nor `W₂` need squeeze alone.
This is the promotion test stated in the header. -/
theorem squeeze_of_lattice
    (A B C rad defect K : Nat) (u v W₁ W₂ : Int)
    (hprod : defect * rad = A * B * C)
    (hdvd : (defect : Int) ∣ u * W₁ + v * W₂)
    (hne : u * W₁ + v * W₂ ≠ 0)
    (hsize : (u * W₁ + v * W₂).natAbs ≤ A * B * K)
    (hAB : 0 < A * B) :
    C ≤ rad * K := by
  have hdvd' : defect ∣ (u * W₁ + v * W₂).natAbs := by
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q.natAbs, ?_⟩
    rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
  exact full_squeeze A B C rad defect _ K hprod hdvd'
    (Int.natAbs_pos.mpr hne) hsize hAB

/-- Gcd squeeze: defect dividing both Wronskians divides their gcd,
which is no larger than either — the best input wins automatically,
and any common factor of the two Wronskians is free size reduction. -/
theorem defect_dvd_gcd (defect W₁ W₂ : Nat)
    (h₁ : defect ∣ W₁) (h₂ : defect ∣ W₂) :
    defect ∣ Nat.gcd W₁ W₂ :=
  Nat.dvd_gcd h₁ h₂

theorem gcd_le_both (W₁ W₂ : Nat) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    Nat.gcd W₁ W₂ ≤ W₁ ∧ Nat.gcd W₁ W₂ ≤ W₂ :=
  ⟨Nat.gcd_le_left W₂ h₁, Nat.gcd_le_right W₁ h₂⟩

/-- Resonance breaking: if `W₁` vanishes (arithmetic-derivative
resonance, e.g. `(4,27)`) but `W₂` does not, every combination with
`v ≠ 0` is nonzero.  Nonvanishing is a codimension-one condition on
the coefficient lattice, not a property one derivation must carry. -/
theorem combo_ne_zero_of_resonance_break
    (u v W₂ : Int) (hv : v ≠ 0) (h₂ : W₂ ≠ 0) :
    u * 0 + v * W₂ ≠ 0 := by
  rw [Int.mul_zero, Int.zero_add]
  exact Int.mul_ne_zero hv h₂

/-! ## 3. No free lunch -/

/-- Scaling cost, exact: buying divisibility with multiplier `m`
multiplies size by `m`.  If `m * |W| ≤ A * B * K` then that lower
bound on `A * B * K` is unavoidable; there is no multiplier discount. -/
theorem scaling_cost (m : Nat) (W : Int) :
    ((m : Int) * W).natAbs = m * W.natAbs := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]

/-- Boundary falsifier: cancellation can overshoot to zero.
`6 ∣ 6 + (−6) = 0` and `0` is as small as possible, yet it squeezes
nothing — `L ≠ 0` is an independent hypothesis, not a formality. -/
theorem combo_can_vanish :
    (6 : Int) ∣ (1 : Int) * 6 + 1 * (-6) ∧
    (1 : Int) * 6 + 1 * (-6) = 0 := by decide

/-! ## 4. Concrete control: `(4, 5, 9)` lattice rescue

Arithmetic derivative: `D(4) = 4`, `D(5) = 1`, so
`W₁ = 4·1 − 4·5 = −16`.  `δ₃` Wronskian:
`W₂ = A·B·(A² − B²)/3 = 20·(−9)/3 = −60`.
`rad = 2·5·3 = 30`, `defect = 180/30 = 6`.
`6 ∤ 16` (arithmetic fails), `|W₂| = 60 > A·B·1` (`δ₃` needs `K = 3`),
but `−3·W₁ + W₂ = −12`, `6 ∣ 12`, `12 ≤ 20·1`: `K = 1` squeeze.
Values recomputed from prime factorisation by `check_squeeze.py`. -/

theorem control_inputs :
    ¬ (6 : Int) ∣ (-16) ∧ (6 : Int) ∣ (-60) ∧
    ¬ (60 : Nat) ≤ 4 * 5 * 1 ∧ (60 : Nat) ≤ 4 * 5 * 3 := by decide

theorem control_lattice_rescue :
    (-3 : Int) * (-16) + 1 * (-60) = -12 ∧
    (6 : Int) ∣ (-12) ∧ (12 : Nat) ≤ 4 * 5 * 1 := by decide

/-- The rescue fires the lattice squeeze: `C = 9 ≤ rad * K = 30 * 1`.
(Weak numerically — `rad` is large here; the point is `K = 1`
strictly beats both inputs' `K`, not that this triple is hard.) -/
theorem control_squeeze_fires : (9 : Nat) ≤ 30 * 1 :=
  squeeze_of_lattice 4 5 9 30 6 1 (-3) 1 (-16) (-60)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Negative control: the arithmetic Wronskian alone cannot fire at
any `K`, because divisibility itself fails — size is irrelevant. -/
theorem control_arith_alone_fails : ¬ (6 : Nat) ∣ 16 := by decide

/-- Boundary control: deficit split of the same triple.
`defect = 6 = 2 * 3`, `2 ∣ 16`, multiplier `3` is the deficit:
`6 ∣ 3 * 16` — residue-killing, before `δ₃` cancels the size. -/
theorem control_deficit_split : (6 : Nat) ∣ 3 * 16 :=
  defect_dvd_mul_of_split 6 2 3 3 16 (by decide) (by decide) (by decide)

end WronskianSqueeze

#print axioms WronskianSqueeze.partial_deficit_squeeze
#print axioms WronskianSqueeze.full_squeeze
#print axioms WronskianSqueeze.squeeze_sharp
#print axioms WronskianSqueeze.no_squeeze_of_lt
#print axioms WronskianSqueeze.defect_dvd_mul_of_split
#print axioms WronskianSqueeze.defect_dvd_combo
#print axioms WronskianSqueeze.squeeze_of_lattice
#print axioms WronskianSqueeze.defect_dvd_gcd
#print axioms WronskianSqueeze.combo_ne_zero_of_resonance_break
#print axioms WronskianSqueeze.scaling_cost
#print axioms WronskianSqueeze.combo_can_vanish
#print axioms WronskianSqueeze.control_lattice_rescue
#print axioms WronskianSqueeze.control_squeeze_fires
