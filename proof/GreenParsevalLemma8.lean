/-
Erdős #241 — Green B₃: exact ZMod Parseval, additive-energy identity,
and Lemma 8 discretisation bridge.

Label: THEOREM (classical Fourier identities + Lemma 8, Green Acta
Arith. 100 (2001) §2 and §5) + remaining assembly wall.  NOT a complete
B₃ upper bound and NOT a priority claim.  Definitions match
`GreenFourierCore.fhat` exactly: `f̂(r) = Σ_x f(x) ω^{rx}` with
`ω = exp(2πi/M)` and no conjugation.

This file proves, unconditionally:
* exact root-of-unity orthogonality on `ZMod M`;
* Parseval `Σ_r |f̂(r)|² = M Σ_x |f(x)|²`;
* circular convolution and `f̂(f ⋆ g) = f̂(f) f̂(g)`;
* the 4th-moment identity `Σ_r |f̂(r)|⁴ = M Σ_z |(f ⋆ f)(z)|²`;
* no-wraparound: for `A ⊆ {1,…,N}` embedded in `ZMod (2N+v)` with
  `v > 0`, circular additive energy equals `GreenB3.energyCount`;
* Green Lemma 8, with `4 ∣ v` and the Lipschitz hypotheses on `p`
  written into the statement;
* negative controls: Parseval on `M = 2`, the zero function, and
  wraparound when `M ≤ 2N`.

Exact remaining wall: the smoothing assembly (19)–(24) from Parseval
+ Lemma 8 + Lemma 9/10 into Theorem 6/12, then the parameter choice
consuming Lemma 16 and `γ(p) > 1/7`.  Theorem 12 is not claimed.
-/
module
public import GreenFourierCore
public import GreenGamma
public import GreenLemma16
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open Finset Real
open scoped ComplexConjugate

namespace Green241Parseval

noncomputable section

/-! ## Roots of unity matching `GreenFourierCore.fhat` -/

/-- The same root of unity used by `GreenFourierCore.fhat`. -/
def omega (M : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / M)

lemma omega_eq_fhat (M : ℕ) :
    omega M = Complex.exp (2 * Real.pi * Complex.I / M) :=
  rfl

lemma omega_pow (M k : ℕ) :
    omega M ^ k = Complex.exp (2 * Real.pi * Complex.I * k / M) := by
  rw [omega, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma norm_omega {M : ℕ} (_hM : 0 < M) : ‖omega M‖ = 1 := by
  rw [omega, show (2 * Real.pi * Complex.I / M : ℂ) =
      ((2 * Real.pi / M : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma star_omega_pow {M : ℕ} (hM : 0 < M) (k : ℕ) :
    starRingEnd ℂ (omega M ^ k) = (omega M ^ k)⁻¹ := by
  have hnorm : ‖omega M ^ k‖ = 1 := by
    rw [norm_pow, norm_omega hM, one_pow]
  exact (Complex.inv_eq_conj hnorm).symm

lemma omega_pow_M {M : ℕ} (hM : 0 < M) : omega M ^ M = 1 :=
  (Complex.isPrimitiveRoot_exp M hM.ne').pow_eq_one

lemma omega_pow_mod {M : ℕ} (hM : 0 < M) (k : ℕ) :
    omega M ^ k = omega M ^ (k % M) := by
  conv_lhs => rw [← Nat.mod_add_div k M]
  rw [pow_add, pow_mul, omega_pow_M hM, one_pow, mul_one]

lemma star_omega_pow_mul {M : ℕ} (hM : 0 < M) (r x y : ℕ) :
    omega M ^ (r * x) * starRingEnd ℂ (omega M ^ (r * y))
      = omega M ^ (r * x) * (omega M ^ (r * y))⁻¹ := by
  rw [star_omega_pow hM]

lemma omega_ne_zero {M : ℕ} (hM : 0 < M) : omega M ≠ 0 := by
  intro h
  have := norm_omega hM
  simp [h] at this

/-! ## Summation over `ZMod M` versus `Finset.range M` -/

lemma sum_zmod_eq_range {M : ℕ} [NeZero M] {α : Type*} [AddCommMonoid α]
    (f : ZMod M → α) :
    ∑ x : ZMod M, f x = ∑ n ∈ Finset.range M, f n := by
  classical
  refine Finset.sum_nbij (fun x : ZMod M => x.val) ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro x _ y _ h; exact ZMod.val_injective M h
  · intro n hn
    refine ⟨n, Finset.mem_univ _, ZMod.val_cast_of_lt (Finset.mem_range.mp hn)⟩
  · intro x _; simp

lemma fhat_eq_zmod {M : ℕ} [NeZero M] (f : ZMod M → ℂ) (r : ZMod M) :
    Green241Fourier.fhat f r =
      ∑ x : ZMod M, f x * omega M ^ (r.val * x.val) := by
  rw [Green241Fourier.fhat, sum_zmod_eq_range]
  refine Finset.sum_congr rfl ?_
  intro x hx
  have hxM : x < M := Finset.mem_range.mp hx
  simp [omega, ZMod.val_cast_of_lt hxM]

lemma stdAddChar_nat_mul {M : ℕ} [NeZero M] (r x : ℕ) :
    ZMod.stdAddChar ((r * x : ℕ) : ZMod M) = omega M ^ (r * x) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast, omega_pow]

lemma stdAddChar_mul_val {M : ℕ} [NeZero M] (r x : ZMod M) :
    ZMod.stdAddChar (r * x) = omega M ^ (r.val * x.val) := by
  have : r * x = ((r.val * x.val : ℕ) : ZMod M) := by
    simp
  rw [this, stdAddChar_nat_mul]

lemma star_stdAddChar {M : ℕ} [NeZero M] (k : ZMod M) :
    starRingEnd ℂ (ZMod.stdAddChar k) = ZMod.stdAddChar (-k) := by
  have hnorm : ‖ZMod.stdAddChar k‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  rw [← Complex.inv_eq_conj hnorm, ← AddChar.map_neg_eq_inv]

/-! ## 1. Exact character orthogonality -/

/-- Orthogonality of the standard character: `Σ_r ω^{r k} = M` iff
`k ≡ 0 (mod M)`. -/
theorem sum_stdAddChar_mul {M : ℕ} [NeZero M] (k : ZMod M) :
    ∑ r : ZMod M, ZMod.stdAddChar (r * k) =
      if k = 0 then (M : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := M)) k
    (ZMod.isPrimitive_stdAddChar M)
  simpa [ZMod.card] using h

/-- **Exact root-of-unity sum** matching `fhat`.  For `M > 0` and
natural frequencies `x, y`,
`Σ_{r<M} ω^{r x} conj(ω^{r y}) = M` if `x ≡ y (mod M)`, else `0`. -/
theorem ortho_root_unity {M : ℕ} (hM : 0 < M) (x y : ℕ) :
    ∑ r ∈ Finset.range M,
        omega M ^ (r * x) * starRingEnd ℂ (omega M ^ (r * y)) =
      if x % M = y % M then (M : ℂ) else 0 := by
  have : NeZero M := ⟨hM.ne'⟩
  have hsum :
      ∑ r ∈ Finset.range M,
          omega M ^ (r * x) * starRingEnd ℂ (omega M ^ (r * y)) =
        ∑ r : ZMod M, ZMod.stdAddChar (r * ((x : ZMod M) - (y : ZMod M))) := by
    rw [sum_zmod_eq_range]
    refine Finset.sum_congr rfl ?_
    intro r hr
    have hrM : r < M := Finset.mem_range.mp hr
    have hrval : (r : ZMod M).val = r := ZMod.val_cast_of_lt hrM
    have hx : omega M ^ (r * x) = ZMod.stdAddChar ((r : ZMod M) * (x : ZMod M)) := by
      have hmul : ((r : ZMod M) * (x : ZMod M)) = ((r * x : ℕ) : ZMod M) := by
        simp
      rw [hmul, stdAddChar_nat_mul]
    have hy : omega M ^ (r * y) = ZMod.stdAddChar ((r : ZMod M) * (y : ZMod M)) := by
      have hmul : ((r : ZMod M) * (y : ZMod M)) = ((r * y : ℕ) : ZMod M) := by
        simp
      rw [hmul, stdAddChar_nat_mul]
    rw [hx, hy, star_stdAddChar, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [hsum, sum_stdAddChar_mul]
  have hxy : ((x : ZMod M) - (y : ZMod M) = 0) ↔ x % M = y % M := by
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff']
  simp [hxy]

/-! ## 2. Exact Parseval identity -/

lemma star_fhat {M : ℕ} [NeZero M] (f : ZMod M → ℂ) (r : ZMod M) :
    starRingEnd ℂ (Green241Fourier.fhat f r) =
      ∑ x : ZMod M, starRingEnd ℂ (f x) * ZMod.stdAddChar (-(r * x)) := by
  rw [fhat_eq_zmod, map_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [map_mul, ← stdAddChar_mul_val, star_stdAddChar]

lemma norm_sq_eq_mul_star (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Parseval** on `ZMod M`, aligned with `GreenFourierCore.fhat`. -/
theorem parseval_fhat {M : ℕ} [NeZero M] (f : ZMod M → ℂ) :
    ∑ r : ZMod M, ‖Green241Fourier.fhat f r‖ ^ 2 =
      (M : ℝ) * ∑ x : ZMod M, ‖f x‖ ^ 2 := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hC :
      ∑ r : ZMod M, ((‖Green241Fourier.fhat f r‖ ^ 2 : ℝ) : ℂ) =
        (M : ℂ) * ∑ x : ZMod M, ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [norm_sq_eq_mul_star]
    have hfhat :
        ∑ r : ZMod M,
            Green241Fourier.fhat f r *
              starRingEnd ℂ (Green241Fourier.fhat f r) =
          ∑ r : ZMod M,
            (∑ x : ZMod M, f x * omega M ^ (r.val * x.val)) *
              ∑ y : ZMod M, starRingEnd ℂ (f y) *
                ZMod.stdAddChar (-(r * y)) := by
      refine Finset.sum_congr rfl ?_
      intro r _
      rw [star_fhat, fhat_eq_zmod]
    rw [hfhat]
    -- Expand the product of sums and apply orthogonality.
    have hexpand :
        ∑ r : ZMod M,
            (∑ x : ZMod M, f x * omega M ^ (r.val * x.val)) *
              ∑ y : ZMod M, starRingEnd ℂ (f y) *
                ZMod.stdAddChar (-(r * y)) =
          ∑ x : ZMod M, ∑ y : ZMod M, f x * starRingEnd ℂ (f y) *
            ∑ r : ZMod M,
              omega M ^ (r.val * x.val) *
                starRingEnd ℂ (omega M ^ (r.val * y.val)) := by
      simp_rw [Finset.sum_mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro y _
      refine Finset.sum_congr rfl ?_
      intro r _
      rw [← star_stdAddChar, ← stdAddChar_mul_val, ← stdAddChar_mul_val]
      ring
    rw [hexpand]
    have hortho : ∀ x y : ZMod M,
        ∑ r : ZMod M,
            omega M ^ (r.val * x.val) *
              starRingEnd ℂ (omega M ^ (r.val * y.val)) =
          if x = y then (M : ℂ) else 0 := by
      intro x y
      have h := ortho_root_unity hM x.val y.val
      have hrange :
          ∑ r : ZMod M,
              omega M ^ (r.val * x.val) *
                starRingEnd ℂ (omega M ^ (r.val * y.val)) =
            ∑ n ∈ Finset.range M,
              omega M ^ (n * x.val) *
                starRingEnd ℂ (omega M ^ (n * y.val)) := by
        rw [sum_zmod_eq_range]
        refine Finset.sum_congr rfl ?_
        intro n hn
        simp [ZMod.val_cast_of_lt (Finset.mem_range.mp hn)]
      rw [hrange, h]
      have hx : x.val % M = x.val := Nat.mod_eq_of_lt (ZMod.val_lt x)
      have hy : y.val % M = y.val := Nat.mod_eq_of_lt (ZMod.val_lt y)
      simp [hx, hy]
      exact if_congr ⟨fun hxy => ZMod.val_injective M hxy, fun hxy => congrArg ZMod.val hxy⟩
        rfl rfl
    simp_rw [hortho]
    simp_rw [mul_ite, mul_zero]
    simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro x _
    ring
  exact_mod_cast hC

/-- Polarised Parseval, matching Green §2. -/
theorem parseval_polarised {M : ℕ} [NeZero M] (f g : ZMod M → ℂ) :
    ∑ r : ZMod M,
        Green241Fourier.fhat f r * starRingEnd ℂ (Green241Fourier.fhat g r) =
      (M : ℂ) * ∑ x : ZMod M, f x * starRingEnd ℂ (g x) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hfhat :
      ∑ r : ZMod M,
          Green241Fourier.fhat f r *
            starRingEnd ℂ (Green241Fourier.fhat g r) =
        ∑ r : ZMod M,
          (∑ x : ZMod M, f x * omega M ^ (r.val * x.val)) *
            ∑ y : ZMod M, starRingEnd ℂ (g y) *
              ZMod.stdAddChar (-(r * y)) := by
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [star_fhat, fhat_eq_zmod]
  rw [hfhat]
  have hexpand :
      ∑ r : ZMod M,
          (∑ x : ZMod M, f x * omega M ^ (r.val * x.val)) *
            ∑ y : ZMod M, starRingEnd ℂ (g y) *
              ZMod.stdAddChar (-(r * y)) =
        ∑ x : ZMod M, ∑ y : ZMod M, f x * starRingEnd ℂ (g y) *
          ∑ r : ZMod M,
            omega M ^ (r.val * x.val) *
              starRingEnd ℂ (omega M ^ (r.val * y.val)) := by
    simp_rw [Finset.sum_mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro y _
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [← star_stdAddChar, ← stdAddChar_mul_val, ← stdAddChar_mul_val]
    ring
  rw [hexpand]
  have hortho : ∀ x y : ZMod M,
      ∑ r : ZMod M,
          omega M ^ (r.val * x.val) *
            starRingEnd ℂ (omega M ^ (r.val * y.val)) =
        if x = y then (M : ℂ) else 0 := by
    intro x y
    have h := ortho_root_unity hM x.val y.val
    have hrange :
        ∑ r : ZMod M,
            omega M ^ (r.val * x.val) *
              starRingEnd ℂ (omega M ^ (r.val * y.val)) =
          ∑ n ∈ Finset.range M,
            omega M ^ (n * x.val) *
              starRingEnd ℂ (omega M ^ (n * y.val)) := by
      rw [sum_zmod_eq_range]
      refine Finset.sum_congr rfl ?_
      intro n hn
      simp [ZMod.val_cast_of_lt (Finset.mem_range.mp hn)]
    rw [hrange, h]
    have hx : x.val % M = x.val := Nat.mod_eq_of_lt (ZMod.val_lt x)
    have hy : y.val % M = y.val := Nat.mod_eq_of_lt (ZMod.val_lt y)
    simp [hx, hy]
    exact if_congr ⟨fun hxy => ZMod.val_injective M hxy, fun hxy => congrArg ZMod.val hxy⟩
      rfl rfl
  simp_rw [hortho]
  simp_rw [mul_ite, mul_zero]
  simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  ring

/-! ## 3. Circular convolution and the 4th-moment identity -/

/-- Circular convolution `(f ⋆ g)(z) = Σ_x f(x) g(z-x)` on `ZMod M`. -/
def conv {M : ℕ} [NeZero M] (f g : ZMod M → ℂ) : ZMod M → ℂ :=
  fun z => ∑ x : ZMod M, f x * g (z - x)

lemma omega_pow_val_add {M : ℕ} [NeZero M] (r x y : ZMod M) :
    omega M ^ (r.val * (x + y).val) =
      omega M ^ (r.val * x.val) * omega M ^ (r.val * y.val) := by
  have h : omega M ^ (r.val * (x + y).val) =
      ZMod.stdAddChar (r * (x + y)) := by
    rw [stdAddChar_mul_val]
  rw [h, mul_add, AddChar.map_add_eq_mul, stdAddChar_mul_val, stdAddChar_mul_val]

/-- Fourier transform converts circular convolution into a product. -/
theorem fhat_conv {M : ℕ} [NeZero M] (f g : ZMod M → ℂ) (r : ZMod M) :
    Green241Fourier.fhat (conv f g) r =
      Green241Fourier.fhat f r * Green241Fourier.fhat g r := by
  rw [fhat_eq_zmod, fhat_eq_zmod, fhat_eq_zmod]
  simp_rw [conv]
  -- Σ_z (Σ_x f x g(z-x)) ω^{r z} = Σ_x f x ω^{r x} Σ_z g(z-x) ω^{r (z-x)}
  have hswap :
      ∑ z : ZMod M, (∑ x : ZMod M, f x * g (z - x)) * omega M ^ (r.val * z.val) =
        ∑ x : ZMod M, ∑ z : ZMod M,
          f x * g (z - x) * omega M ^ (r.val * z.val) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hswap]
  have hshift : ∀ x : ZMod M,
      ∑ z : ZMod M, f x * g (z - x) * omega M ^ (r.val * z.val) =
        (f x * omega M ^ (r.val * x.val)) *
          ∑ w : ZMod M, g w * omega M ^ (r.val * w.val) := by
    intro x
    have hre :
        ∑ z : ZMod M, f x * g (z - x) * omega M ^ (r.val * z.val) =
          ∑ w : ZMod M, f x * g w * omega M ^ (r.val * (w + x).val) := by
      refine Fintype.sum_equiv (Equiv.subRight x) _ _ ?_
      intro z
      simp [Equiv.subRight, sub_add_cancel]
    rw [hre]
    simp_rw [omega_pow_val_add]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro w _
    ring
  simp_rw [hshift]
  rw [← Finset.sum_mul]

lemma norm_mul_self_sq (z : ℂ) : ‖z * z‖ ^ 2 = ‖z‖ ^ 4 := by
  rw [norm_mul]
  ring

/-- Exact 4th-moment / additive-energy identity. -/
theorem parseval_fourth_moment {M : ℕ} [NeZero M] (f : ZMod M → ℂ) :
    ∑ r : ZMod M, ‖Green241Fourier.fhat f r‖ ^ 4 =
      (M : ℝ) * ∑ z : ZMod M, ‖conv f f z‖ ^ 2 := by
  have hP := parseval_fhat (M := M) (conv f f)
  rw [← hP]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [fhat_conv, norm_mul_self_sq]

/-! ## No-wraparound: circular energy equals integer energy -/

/-- Indicator of `A ⊆ ℕ` on `ZMod M`, using the standard residue. -/
def indicatorZMod (M : ℕ) (A : Finset ℕ) : ZMod M → ℂ :=
  fun z => if z.val ∈ A then 1 else 0

lemma indicator_natCast {M : ℕ} [NeZero M] {A : Finset ℕ} {a : ℕ}
    (ha : a < M) :
    indicatorZMod M A (a : ZMod M) = if a ∈ A then 1 else 0 := by
  simp [indicatorZMod, ZMod.val_cast_of_lt ha]

/-- Pair-sum representation count on `ZMod M`. -/
def circPairCount {M : ℕ} [NeZero M] (A : Finset ℕ) (z : ZMod M) : ℕ :=
  ((Finset.univ : Finset (ZMod M)).filter fun x =>
      x.val ∈ A ∧ (z - x).val ∈ A).card

lemma conv_indicator_eq_count {M : ℕ} [NeZero M] (A : Finset ℕ) (z : ZMod M) :
    conv (indicatorZMod M A) (indicatorZMod M A) z =
      (circPairCount A z : ℂ) := by
  classical
  simp only [conv, indicatorZMod, circPairCount]
  have hterm : ∀ x : ZMod M,
      (if x.val ∈ A then (1 : ℂ) else 0) *
          (if (z - x).val ∈ A then 1 else 0) =
        if x.val ∈ A ∧ (z - x).val ∈ A then 1 else 0 := by
    intro x
    split_ifs <;> simp_all
  simp_rw [hterm]
  rw [Finset.sum_boole]

lemma mem_Icc_lt_mod {N v a : ℕ} (hv : 0 < v) (ha : a ∈ Finset.Icc 1 N) :
    a < 2 * N + v := by
  have : a ≤ N := (Finset.mem_Icc.mp ha).2
  omega

/-- If `A ⊆ {1,…,N}` and `M = 2N+v` with `v > 0`, circular pair sums do
not wrap: `a + b < M` for `a,b ∈ A`. -/
lemma no_wrap_sum {N v : ℕ} (hv : 0 < v) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) :
    a + b < 2 * N + v := by
  have haN : a ≤ N := (Finset.mem_Icc.mp (hA ha)).2
  have hbN : b ≤ N := (Finset.mem_Icc.mp (hA hb)).2
  omega

lemma circPairCount_eq_pairSum {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (z : ZMod (2 * N + v)) :
    circPairCount A z =
      GreenB3.pairSumCount (A.image fun n : ℕ => (n : ℤ)) (z.val : ℤ) := by
  classical
  let M := 2 * N + v
  let S := (Finset.univ : Finset (ZMod M)).filter fun x =>
      x.val ∈ A ∧ (z - x).val ∈ A
  let T := ((A.image fun n : ℕ => (n : ℤ)) ×ˢ (A.image fun n : ℕ => (n : ℤ))).filter
      fun p => p.1 + p.2 = (z.val : ℤ)
  suffices hcard : S.card = T.card by
    exact hcard
  refine Finset.card_nbij'
      (fun x : ZMod M => ((x.val : ℤ), ((z - x).val : ℤ)))
      (fun p : ℤ × ℤ => (p.1.toNat : ZMod M)) ?_ ?_ ?_ ?_
  · intro x hx
    have hxS : x ∈ S := by simpa [S] using hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
    obtain ⟨hxA, hyA⟩ := hxS
    have hsumlt : x.val + (z - x).val < M := no_wrap_sum hv hA hxA hyA
    have hsumeq : x.val + (z - x).val = z.val := by
      have hval : (x + (z - x)).val = x.val + (z - x).val :=
        ZMod.val_add_of_lt hsumlt
      have : x + (z - x) = z := by ring
      rw [← hval, this]
    simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image]
    refine ⟨⟨⟨x.val, hxA, rfl⟩, ⟨(z - x).val, hyA, rfl⟩⟩, ?_⟩
    exact_mod_cast hsumeq
  · intro p hp
    have hpT : p ∈ T := by simpa [T] using hp
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hpT
    obtain ⟨⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩, hsum⟩ := hpT
    have haM : a < M := mem_Icc_lt_mod hv (hA ha)
    have hbM : b < M := mem_Icc_lt_mod hv (hA hb)
    have hp1 : p.1.toNat = a := by rw [← hae]; exact Int.toNat_natCast a
    have hzval : z.val = a + b := by
      have : (z.val : ℤ) = (a : ℤ) + b := by rw [← hsum, ← hae, ← hbe]
      exact_mod_cast this
    have hz : z = ((a + b : ℕ) : ZMod M) := by
      rw [← ZMod.natCast_zmod_val z, hzval]
    have hsub : z - (a : ZMod M) = (b : ZMod M) := by
      rw [hz]; simp [Nat.cast_add]
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · simp [hp1, ZMod.val_cast_of_lt haM, ha]
    · simp [hp1, hsub, ZMod.val_cast_of_lt hbM, hb]
  · intro x hx
    have hxS : x ∈ S := by simpa [S] using hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
    change ((x.val : ℤ).toNat : ZMod M) = x
    rw [Int.toNat_natCast, ZMod.natCast_zmod_val]
  · intro p hp
    have hpT : p ∈ T := by simpa [T] using hp
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hpT
    obtain ⟨⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩, hsum⟩ := hpT
    have haM : a < M := mem_Icc_lt_mod hv (hA ha)
    have hbM : b < M := mem_Icc_lt_mod hv (hA hb)
    have hp1 : p.1.toNat = a := by rw [← hae]; exact Int.toNat_natCast a
    have hzval : z.val = a + b := by
      have : (z.val : ℤ) = (a : ℤ) + b := by rw [← hsum, ← hae, ← hbe]
      exact_mod_cast this
    have hsub : (z - (a : ZMod M)).val = b := by
      have hz : z = ((a + b : ℕ) : ZMod M) := by
        rw [← ZMod.natCast_zmod_val z, hzval]
      have : z - (a : ZMod M) = (b : ZMod M) := by
        rw [hz]; simp [Nat.cast_add]
      simp [this, ZMod.val_cast_of_lt hbM]
    ext
    · simp [hp1, ZMod.val_cast_of_lt haM, hae]
    · simp [hp1, hsub, hbe]

/-- Circular additive energy of `1_A` equals integer additive energy. -/
theorem circular_energy_eq_energyCount {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    ∑ z : ZMod (2 * N + v),
        ‖conv (indicatorZMod (2 * N + v) A)
            (indicatorZMod (2 * N + v) A) z‖ ^ 2 =
      (GreenB3.energyCount (A.image fun n : ℕ => (n : ℤ)) : ℝ) := by
  classical
  have hcount : ∀ z : ZMod (2 * N + v),
      ‖conv (indicatorZMod (2 * N + v) A)
          (indicatorZMod (2 * N + v) A) z‖ ^ 2 =
        (GreenB3.pairSumCount (A.image fun n : ℕ => (n : ℤ)) (z.val : ℤ) : ℝ) ^ 2 := by
    intro z
    rw [conv_indicator_eq_count, circPairCount_eq_pairSum hv hA]
    simp
  simp_rw [hcount]
  set AZ := A.image fun n : ℕ => (n : ℤ)
  set Sums := (AZ ×ˢ AZ).image (fun p => p.1 + p.2)
  have hval : ∀ n ∈ Finset.range (2 * N + v),
      ((n : ZMod (2 * N + v)).val : ℤ) = n := by
    intro n hn
    rw [ZMod.val_cast_of_lt (Finset.mem_range.mp hn)]
  have hsum :
      ∑ z : ZMod (2 * N + v), (GreenB3.pairSumCount AZ (z.val : ℤ) : ℝ) ^ 2 =
        ∑ s ∈ Sums, (GreenB3.pairSumCount AZ s : ℝ) ^ 2 := by
    rw [sum_zmod_eq_range]
    have hcongr :
        ∑ n ∈ Finset.range (2 * N + v),
            (GreenB3.pairSumCount AZ ((n : ZMod (2 * N + v)).val : ℤ) : ℝ) ^ 2 =
          ∑ n ∈ Finset.range (2 * N + v),
            (GreenB3.pairSumCount AZ (n : ℤ) : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      rw [hval n hn]
    rw [hcongr]
    have hsub : Sums ⊆ (Finset.range (2 * N + v)).image (fun n : ℕ => (n : ℤ)) := by
      intro s hs
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hp1
      obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hp2
      have hab : a + b < 2 * N + v := no_wrap_sum hv hA ha hb
      refine Finset.mem_image.mpr ⟨a + b, Finset.mem_range.mpr hab, ?_⟩
      simp [hae, hbe]
    have hzero : ∀ n ∈ Finset.range (2 * N + v), (n : ℤ) ∉ Sums →
        GreenB3.pairSumCount AZ (n : ℤ) = 0 := by
      intro n hn hns
      rw [GreenB3.pairSumCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp hsum
      exact hns (Finset.mem_image.mpr ⟨p, hp, hsum⟩)
    have hsplit :=
      Finset.sum_subset
        (s₁ := (Finset.range (2 * N + v)).filter fun n : ℕ => (n : ℤ) ∈ Sums)
        (s₂ := Finset.range (2 * N + v))
        (f := fun n : ℕ => (GreenB3.pairSumCount AZ (n : ℤ) : ℝ) ^ 2)
        (Finset.filter_subset _ _)
        (fun n hn hnf => by
          have hnot : (n : ℤ) ∉ Sums := by
            intro hmem
            exact hnf (Finset.mem_filter.mpr ⟨hn, hmem⟩)
          simp [hzero n hn hnot])
    rw [← hsplit]
    refine Finset.sum_nbij (fun n : ℕ => (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      exact (Finset.mem_filter.mp hn).2
    · intro n1 hn1 n2 hn2 h
      exact Nat.cast_injective h
    · intro s hs
      obtain ⟨n, hn, hns⟩ := Finset.mem_image.mp (hsub hs)
      refine ⟨n, Finset.mem_filter.mpr ⟨hn, ?_⟩, hns⟩
      simpa [hns] using hs
    · intro n _; rfl
  rw [hsum]
  have := GreenB3.sum_pairSumCount_sq AZ
  exact_mod_cast this

/-- B₃ sets inherit the circular energy bound from Lemma 16, once
`v > 0` kills wraparound. -/
theorem circular_energy_le_of_isBr3 {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hB : Erdos241Counting.IsBr 3 A) :
    ∑ z : ZMod (2 * N + v),
        ‖conv (indicatorZMod (2 * N + v) A)
            (indicatorZMod (2 * N + v) A) z‖ ^ 2 ≤
      (2 * A.card * (1 + A.card) : ℝ) := by
  rw [circular_energy_eq_energyCount hv hA]
  exact_mod_cast GreenB3.energy_le_of_isBr3 hB

/-! ## 4. Green Lemma 8: discretisation of `Ĝ` -/

/-- Half-modulus `N + v/2`.  Requires `2 ∣ v`, which follows from `4 ∣ v`. -/
def halfMod (N v : ℕ) : ℕ := N + v / 2

lemma two_mul_halfMod {N v : ℕ} (hv4 : 4 ∣ v) :
    2 * halfMod N v = 2 * N + v := by
  obtain ⟨k, rfl⟩ := hv4
  simp [halfMod]
  omega

lemma halfMod_pos {N v : ℕ} [NeZero (2 * N + v)] (hv4 : 4 ∣ v) :
    0 < halfMod N v := by
  have h2 : 2 * halfMod N v = 2 * N + v := two_mul_halfMod hv4
  have hM : 0 < 2 * N + v := Nat.pos_of_ne_zero (NeZero.ne _)
  omega

/-- Green's discretised weight `G` on `ZMod (2N+v)`, eq. (16)–(17).
The hypothesis `p 0 = 0` makes `G` equal to `1` at the midpoint
`x = N+v/2`. -/
def greenG (N v : ℕ) (p : ℝ → ℝ) : ZMod (2 * N + v) → ℂ :=
  fun x =>
    let L := halfMod N v
    if x.val < L then 1
    else (1 - p ((x.val : ℝ) / L - 1) : ℂ)

lemma greenG_half {N v : ℕ} [NeZero (2 * N + v)] (hv4 : 4 ∣ v)
    {p : ℝ → ℝ} (hp0 : p 0 = 0) :
    greenG N v p (halfMod N v : ZMod (2 * N + v)) = 1 := by
  have hLpos : 0 < halfMod N v := halfMod_pos (N := N) hv4
  have hLM : halfMod N v < 2 * N + v := by
    have := two_mul_halfMod (N := N) hv4
    omega
  have hnot : ¬ halfMod N v < halfMod N v := lt_irrefl _
  have hdiv : (halfMod N v : ℝ) / halfMod N v - 1 = 0 := by
    have : (halfMod N v : ℝ) ≠ 0 := by exact_mod_cast hLpos.ne'
    simp [this]
  simp [greenG, ZMod.val_cast_of_lt hLM, hdiv, hp0]

/-- Interval indicator `I = 1_{1,…,v/4}`. -/
def greenI (N v : ℕ) : ZMod (2 * N + v) → ℂ :=
  fun x => if 1 ≤ x.val ∧ x.val ≤ v / 4 then 1 else 0

/-- Smoothed weight `H = (4/v)² G ⋆ (I ⋆ I)`, eq. (18), using the
circular convolution of this file. -/
def greenH (N v : ℕ) [NeZero (2 * N + v)] (p : ℝ → ℝ) :
    ZMod (2 * N + v) → ℂ :=
  fun x => ((4 / v : ℝ) : ℂ) ^ 2 *
    conv (greenG N v p) (conv (greenI N v) (greenI N v)) x

lemma omega_pow_half {N v r : ℕ} [NeZero (2 * N + v)] (hv4 : 4 ∣ v) :
    omega (2 * N + v) ^ (r * halfMod N v) = (-1 : ℂ) ^ r := by
  have hL : 2 * halfMod N v = 2 * N + v := two_mul_halfMod hv4
  have hM : 0 < 2 * N + v := Nat.pos_of_ne_zero (NeZero.ne _)
  rw [omega_pow]
  have hL0 : (halfMod N v : ℂ) ≠ 0 := by
    exact_mod_cast (halfMod_pos (N := N) hv4).ne'
  have hden : ((2 * N + v : ℕ) : ℂ) = 2 * (halfMod N v : ℂ) := by
    exact_mod_cast hL.symm
  have hexp : (2 * Real.pi * Complex.I * ((r * halfMod N v : ℕ) : ℂ) /
      ((2 * N + v : ℕ) : ℂ) : ℂ) = (r : ℂ) * (Real.pi * Complex.I) := by
    rw [hden]
    push_cast
    field_simp [hL0]
  rw [hexp, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

lemma sum_omega_eq_zero {M : ℕ} [NeZero M] {r : ZMod M} (hr : r ≠ 0) :
    ∑ x : ZMod M, omega M ^ (r.val * x.val) = 0 := by
  have h := sum_stdAddChar_mul (M := M) r
  simp [hr] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [stdAddChar_mul_val, mul_comm r.val]

/-- For `r ≠ 0`, `|Ĝ(r)|` equals the modulus of the Riemann sum of
`p(x) e^{π i r x}`.  Hypotheses: `4 ∣ v` and `p(0) = 0`. -/
theorem norm_fhat_greenG {N v : ℕ} [NeZero (2 * N + v)]
    (hv4 : 4 ∣ v) {p : ℝ → ℝ} (_hp0 : p 0 = 0)
    {r : ZMod (2 * N + v)} (hr : r ≠ 0) :
    ‖Green241Fourier.fhat (greenG N v p) r‖ =
      ‖∑ y ∈ Finset.range (halfMod N v),
          (p ((y : ℝ) / halfMod N v) : ℂ) *
            omega (2 * N + v) ^ (r.val * y)‖ := by
  let M := 2 * N + v
  let L := halfMod N v
  have hML : 2 * L = M := two_mul_halfMod hv4
  have hLpos : 0 < L := halfMod_pos (N := N) hv4
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  rw [fhat_eq_zmod]
  -- Split the sum into `[0,L)` and `[L,2L)`.
  have hsplit :
      ∑ x : ZMod M, greenG N v p x * omega M ^ (r.val * x.val) =
        ∑ n ∈ Finset.range M,
          greenG N v p n * omega M ^ (r.val * n) := by
    rw [sum_zmod_eq_range]
    refine Finset.sum_congr rfl ?_
    intro n hn
    simp [ZMod.val_cast_of_lt (Finset.mem_range.mp hn)]
  rw [hsplit]
  have hG0 : ∀ n < L, greenG N v p (n : ZMod M) = 1 := by
    intro n hn
    have hnM : n < M := by omega
    simp [greenG, L, ZMod.val_cast_of_lt hnM, hn]
  have hG1 : ∀ n, L ≤ n → n < M →
      greenG N v p (n : ZMod M) =
        (1 - p (((n : ℝ) / L) - 1) : ℂ) := by
    intro n hn hnM
    have : ¬ n < L := not_lt.mpr hn
    simp [greenG, L, ZMod.val_cast_of_lt hnM, this]
  -- Rewrite the full sum.
  have hsumG :
      ∑ n ∈ Finset.range M, greenG N v p n * omega M ^ (r.val * n) =
        ∑ n ∈ Finset.range L, omega M ^ (r.val * n) +
          ∑ n ∈ Finset.Ico L M,
            (1 - p (((n : ℝ) / L) - 1) : ℂ) * omega M ^ (r.val * n) := by
    have hunion : Finset.range M = Finset.range L ∪ Finset.Ico L M := by
      ext n; simp [Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range L) (Finset.Ico L M) := by
      refine Finset.disjoint_left.mpr ?_
      intro n hn hn'
      simp [Finset.mem_range] at hn
      simp [Finset.mem_Ico] at hn'
      omega
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro n hn
      have hnL : n < L := Finset.mem_range.mp hn
      simp [hG0 n hnL]
    · refine Finset.sum_congr rfl ?_
      intro n hn
      have hnI := Finset.mem_Ico.mp hn
      simp [hG1 n hnI.1 hnI.2]
  rw [hsumG]
  -- Second half: `n = y+L`.
  have hsecond :
      ∑ n ∈ Finset.Ico L M,
          (1 - p (((n : ℝ) / L) - 1) : ℂ) * omega M ^ (r.val * n) =
        ∑ y ∈ Finset.range L,
          (1 - p ((y : ℝ) / L) : ℂ) *
            omega M ^ (r.val * (y + L)) := by
    refine Finset.sum_nbij (fun n => n - L) ?_ ?_ ?_ ?_
    · intro n hn
      have := Finset.mem_Ico.mp hn
      exact Finset.mem_range.mpr (by omega)
    · intro n1 hn1 n2 hn2 h
      have h1 := Finset.mem_Ico.mp hn1
      have h2 := Finset.mem_Ico.mp hn2
      have hsub : n1 - L = n2 - L := h
      calc n1 = n1 - L + L := (Nat.sub_add_cancel h1.1).symm
        _ = n2 - L + L := by rw [hsub]
        _ = n2 := Nat.sub_add_cancel h2.1
    · intro y hy
      have hyL : y < L := Finset.mem_range.mp hy
      refine ⟨y + L, Finset.mem_Ico.mpr ⟨Nat.le_add_left _ _, ?_⟩, Nat.add_sub_cancel _ _⟩
      omega
    · intro n hn
      have hnI := Finset.mem_Ico.mp hn
      have : ((n : ℝ) / L - 1) = ((n - L : ℕ) : ℝ) / L := by
        have hnL : L ≤ n := hnI.1
        field_simp [hLpos.ne']
        rw [Nat.cast_sub hnL]
      simp [this, Nat.sub_add_cancel hnI.1]
  rw [hsecond]
  -- Expand `(1-p) ω^{r(y+L)}` and use `Σ_all ω = 0`.
  have hωL : ∀ y, omega M ^ (r.val * (y + L)) =
      omega M ^ (r.val * y) * omega M ^ (r.val * L) := by
    intro y
    rw [mul_add, pow_add]
  simp_rw [hωL]
  have hfull :
      ∑ n ∈ Finset.range M, omega M ^ (r.val * n) = 0 := by
    have := sum_omega_eq_zero (M := M) hr
    rw [sum_zmod_eq_range] at this
    refine Eq.trans ?_ this
    refine Finset.sum_congr rfl ?_
    intro n hn
    simp [ZMod.val_cast_of_lt (Finset.mem_range.mp hn)]
  have hsplitω :
      ∑ n ∈ Finset.range M, omega M ^ (r.val * n) =
        ∑ n ∈ Finset.range L, omega M ^ (r.val * n) +
          ∑ y ∈ Finset.range L, omega M ^ (r.val * (y + L)) := by
    have hunion : Finset.range M = Finset.range L ∪ Finset.Ico L M := by
      ext n; simp [Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range L) (Finset.Ico L M) := by
      refine Finset.disjoint_left.mpr ?_
      intro n hn hn'
      simp [Finset.mem_range] at hn
      simp [Finset.mem_Ico] at hn'
      omega
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    refine Finset.sum_nbij (fun n => n - L) ?_ ?_ ?_ ?_
    · intro n hn
      have := Finset.mem_Ico.mp hn
      exact Finset.mem_range.mpr (by omega)
    · intro n1 hn1 n2 hn2 h
      have h1 := Finset.mem_Ico.mp hn1
      have h2 := Finset.mem_Ico.mp hn2
      have hsub : n1 - L = n2 - L := h
      calc n1 = n1 - L + L := (Nat.sub_add_cancel h1.1).symm
        _ = n2 - L + L := by rw [hsub]
        _ = n2 := Nat.sub_add_cancel h2.1
    · intro y hy
      have hyL : y < L := Finset.mem_range.mp hy
      refine ⟨y + L, Finset.mem_Ico.mpr ⟨Nat.le_add_left _ _, by omega⟩,
        Nat.add_sub_cancel _ _⟩
    · intro n hn
      simp [Nat.sub_add_cancel (Finset.mem_Ico.mp hn).1]
  have hfirst :
      ∑ n ∈ Finset.range L, omega M ^ (r.val * n) +
          ∑ y ∈ Finset.range L,
            (1 - p ((y : ℝ) / L) : ℂ) *
              (omega M ^ (r.val * y) * omega M ^ (r.val * L)) =
        - omega M ^ (r.val * L) *
          ∑ y ∈ Finset.range L,
            (p ((y : ℝ) / L) : ℂ) * omega M ^ (r.val * y) := by
    have hones :
        ∑ y ∈ Finset.range L,
            (1 - p ((y : ℝ) / L) : ℂ) *
              (omega M ^ (r.val * y) * omega M ^ (r.val * L)) =
          omega M ^ (r.val * L) *
            ∑ y ∈ Finset.range L, omega M ^ (r.val * y) -
          omega M ^ (r.val * L) *
            ∑ y ∈ Finset.range L,
              (p ((y : ℝ) / L) : ℂ) * omega M ^ (r.val * y) := by
      simp_rw [sub_mul, one_mul]
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl ?_
        intro y _; ring
      · refine Finset.sum_congr rfl ?_
        intro y _; ring
    rw [hones]
    have hzero : ∑ n ∈ Finset.range L, omega M ^ (r.val * n) +
        omega M ^ (r.val * L) *
          ∑ y ∈ Finset.range L, omega M ^ (r.val * y) = 0 := by
      have := hsplitω
      rw [hfull] at this
      simp_rw [hωL] at this
      convert this.symm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro y _; ring
    linear_combination hzero
  rw [hfirst, norm_mul, norm_neg]
  have hnormω : ‖omega M ^ (r.val * L)‖ = 1 := by
    rw [norm_pow, norm_omega hMpos, one_pow]
  rw [hnormω, one_mul]

/-! ### Discretisation via Lemma 7 -/

/-- Real-line Fourier transform of a weight `p`, at frequency `π s`. -/
def ptildeOf (p : ℝ → ℝ) (s : ℕ) : ℂ :=
  ∫ x in (0 : ℝ)..1, (p x : ℂ) * Complex.exp ((π * s * x : ℝ) * Complex.I)

lemma ptildeOf_green (s : ℕ) : ptildeOf Green241.p s = Green241.ptilde s :=
  rfl

/-- Centered absolute frequency on `ZMod M`. -/
def absFreq {M : ℕ} (r : ZMod M) : ℕ :=
  min r.val (M - r.val)

lemma absFreq_pos {M : ℕ} [NeZero M] {r : ZMod M} (hr : r ≠ 0) :
    0 < absFreq r := by
  have hval : r.val ≠ 0 := by
    intro h; exact hr ((ZMod.val_eq_zero r).mp h)
  have hlt : r.val < M := ZMod.val_lt r
  unfold absFreq
  exact Nat.lt_min.mpr ⟨Nat.pos_of_ne_zero hval, Nat.sub_pos_of_lt hlt⟩

lemma omega_pow_half_phase {N v s y : ℕ} [NeZero (2 * N + v)] (hv4 : 4 ∣ v) :
    omega (2 * N + v) ^ (s * y) =
      Complex.exp ((π * (s * y : ℝ) / halfMod N v : ℝ) * Complex.I) := by
  have hL : 2 * halfMod N v = 2 * N + v := two_mul_halfMod hv4
  have hL0 : (halfMod N v : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (halfMod_pos (N := N) hv4).ne'
  rw [omega_pow]
  congr 1
  have hden : ((2 * N + v : ℕ) : ℂ) = 2 * (halfMod N v : ℂ) := by
    exact_mod_cast hL.symm
  rw [hden]
  push_cast
  field_simp [hL0]

lemma omega_pow_complement {M : ℕ} (hM : 0 < M) {s : ℕ} (hs : s ≤ M) (y : ℕ) :
    omega M ^ ((M - s) * y) = starRingEnd ℂ (omega M ^ (s * y)) := by
  have hmul : omega M ^ ((M - s) * y) * omega M ^ (s * y) = 1 := by
    rw [← pow_add]
    have : (M - s) * y + s * y = M * y := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hs]
    rw [this, pow_mul, omega_pow_M hM, one_pow]
  have hnorm : ‖omega M ^ (s * y)‖ = 1 := by
    rw [norm_pow, norm_omega hM, one_pow]
  have hinv : starRingEnd ℂ (omega M ^ (s * y)) * omega M ^ (s * y) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hne : omega M ^ (s * y) ≠ 0 := by
    intro h; simp [h] at hnorm
  exact mul_right_cancel₀ hne (hmul.trans hinv.symm)

lemma riemann_norm_absFreq {N v : ℕ} [NeZero (2 * N + v)]
    {p : ℝ → ℝ} (r : ZMod (2 * N + v)) :
    ‖∑ y ∈ Finset.range (halfMod N v),
        (p ((y : ℝ) / halfMod N v) : ℂ) *
          omega (2 * N + v) ^ (r.val * y)‖ =
      ‖∑ y ∈ Finset.range (halfMod N v),
        (p ((y : ℝ) / halfMod N v) : ℂ) *
          omega (2 * N + v) ^ (absFreq r * y)‖ := by
  have hM : 0 < 2 * N + v := Nat.pos_of_ne_zero (NeZero.ne _)
  by_cases hle : r.val ≤ (2 * N + v) - r.val
  · simp [absFreq, min_eq_left hle]
  · have hge : (2 * N + v) - r.val ≤ r.val := le_of_not_ge hle
    have habs : absFreq r = (2 * N + v) - r.val := min_eq_right hge
    have hs : absFreq r ≤ 2 * N + v := by
      rw [habs]; exact Nat.sub_le _ _
    have hcomp : ∀ y, omega (2 * N + v) ^ (r.val * y) =
        starRingEnd ℂ (omega (2 * N + v) ^ (absFreq r * y)) := by
      intro y
      have : r.val = (2 * N + v) - absFreq r := by
        rw [habs, Nat.sub_sub_self (ZMod.val_lt r).le]
      rw [this, omega_pow_complement hM hs]
    simp_rw [hcomp]
    have hstar :
        ∑ y ∈ Finset.range (halfMod N v),
            (p ((y : ℝ) / halfMod N v) : ℂ) *
              starRingEnd ℂ (omega (2 * N + v) ^ (absFreq r * y)) =
          starRingEnd ℂ
            (∑ y ∈ Finset.range (halfMod N v),
              (p ((y : ℝ) / halfMod N v) : ℂ) *
                omega (2 * N + v) ^ (absFreq r * y)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro y _
      rw [map_mul, Complex.conj_ofReal]
    rw [hstar, Complex.norm_conj]

lemma continuous_phase (p : ℝ → ℝ) (hp : Continuous p) (s : ℕ) :
    Continuous fun x : ℝ =>
      (p x : ℂ) * Complex.exp ((π * s * x : ℝ) * Complex.I) := by
  fun_prop

lemma lipschitz_re_phase {p : ℝ → ℝ} {Kp Mp : ℝ}
    (_hKp : 0 ≤ Kp) (hMp : 0 ≤ Mp)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |p x - p y| ≤ Kp * |x - y|)
    (hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |p x| ≤ Mp)
    (s : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |p x * Real.cos (π * s * x) - p y * Real.cos (π * s * y)| ≤
      (Kp + π * s * Mp) * |x - y| := by
  have hcos : |Real.cos (π * s * x)| ≤ 1 := Real.abs_cos_le_one _
  have hsplit :
      |p x * Real.cos (π * s * x) - p y * Real.cos (π * s * y)| ≤
        |p x - p y| * |Real.cos (π * s * x)| +
          |p y| * |Real.cos (π * s * x) - Real.cos (π * s * y)| := by
    have := abs_sub_le (p x * Real.cos (π * s * x))
      (p y * Real.cos (π * s * x)) (p y * Real.cos (π * s * y))
    convert this using 2
    · rw [← sub_mul, abs_mul]
    · rw [← mul_sub, abs_mul]
  refine le_trans hsplit ?_
  have h1 : |p x - p y| * |Real.cos (π * s * x)| ≤ Kp * |x - y| := by
    refine le_trans (mul_le_mul_of_nonneg_left hcos (abs_nonneg _)) ?_
    simpa using hlip x hx y hy
  have h2 : |p y| * |Real.cos (π * s * x) - Real.cos (π * s * y)| ≤
      Mp * (π * s * |x - y|) := by
    have hpy : |p y| ≤ Mp := hbd y hy
    have hΔ : |Real.cos (π * s * x) - Real.cos (π * s * y)| ≤
        |π * s * x - π * s * y| := Real.abs_cos_sub_cos_le _ _
    have harg : |π * s * x - π * s * y| = π * s * |x - y| := by
      rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg Real.pi_pos.le,
        abs_of_nonneg (Nat.cast_nonneg s)]
    have hΔ' : |Real.cos (π * s * x) - Real.cos (π * s * y)| ≤
        π * s * |x - y| := hΔ.trans_eq harg
    calc |p y| * |Real.cos (π * s * x) - Real.cos (π * s * y)|
        ≤ Mp * (π * s * |x - y|) :=
          mul_le_mul hpy hΔ' (abs_nonneg _) hMp
      _ = Mp * (π * s * |x - y|) := rfl
  calc |p x - p y| * |Real.cos _| + |p y| * |Real.cos _ - Real.cos _|
      ≤ Kp * |x - y| + Mp * (π * s * |x - y|) := add_le_add h1 h2
    _ = (Kp + π * s * Mp) * |x - y| := by ring

lemma lipschitz_im_phase {p : ℝ → ℝ} {Kp Mp : ℝ}
    (_hKp : 0 ≤ Kp) (hMp : 0 ≤ Mp)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |p x - p y| ≤ Kp * |x - y|)
    (hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |p x| ≤ Mp)
    (s : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |p x * Real.sin (π * s * x) - p y * Real.sin (π * s * y)| ≤
      (Kp + π * s * Mp) * |x - y| := by
  have hsin : |Real.sin (π * s * x)| ≤ 1 := Real.abs_sin_le_one _
  have hsplit :
      |p x * Real.sin (π * s * x) - p y * Real.sin (π * s * y)| ≤
        |p x - p y| * |Real.sin (π * s * x)| +
          |p y| * |Real.sin (π * s * x) - Real.sin (π * s * y)| := by
    have := abs_sub_le (p x * Real.sin (π * s * x))
      (p y * Real.sin (π * s * x)) (p y * Real.sin (π * s * y))
    convert this using 2
    · rw [← sub_mul, abs_mul]
    · rw [← mul_sub, abs_mul]
  refine le_trans hsplit ?_
  have h1 : |p x - p y| * |Real.sin (π * s * x)| ≤ Kp * |x - y| := by
    refine le_trans (mul_le_mul_of_nonneg_left hsin (abs_nonneg _)) ?_
    simpa using hlip x hx y hy
  have h2 : |p y| * |Real.sin (π * s * x) - Real.sin (π * s * y)| ≤
      Mp * (π * s * |x - y|) := by
    have hpy : |p y| ≤ Mp := hbd y hy
    have hΔ : |Real.sin (π * s * x) - Real.sin (π * s * y)| ≤
        |π * s * x - π * s * y| := Real.abs_sin_sub_sin_le _ _
    have harg : |π * s * x - π * s * y| = π * s * |x - y| := by
      rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg Real.pi_pos.le,
        abs_of_nonneg (Nat.cast_nonneg s)]
    have hΔ' : |Real.sin (π * s * x) - Real.sin (π * s * y)| ≤
        π * s * |x - y| := hΔ.trans_eq harg
    calc |p y| * |Real.sin (π * s * x) - Real.sin (π * s * y)|
        ≤ Mp * (π * s * |x - y|) :=
          mul_le_mul hpy hΔ' (abs_nonneg _) hMp
      _ = Mp * (π * s * |x - y|) := rfl
  calc |p x - p y| * |Real.sin _| + |p y| * |Real.sin _ - Real.sin _|
      ≤ Kp * |x - y| + Mp * (π * s * |x - y|) := add_le_add h1 h2
    _ = (Kp + π * s * Mp) * |x - y| := by ring

lemma norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  simpa [Real.norm_eq_abs] using Complex.norm_le_abs_re_add_abs_im z

lemma re_phase (p : ℝ → ℝ) (s : ℕ) (x : ℝ) :
    ((p x : ℂ) * Complex.exp ((π * s * x : ℝ) * Complex.I)).re =
      p x * Real.cos (π * s * x) := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

lemma im_phase (p : ℝ → ℝ) (s : ℕ) (x : ℝ) :
    ((p x : ℂ) * Complex.exp ((π * s * x : ℝ) * Complex.I)).im =
      p x * Real.sin (π * s * x) := by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]

/-- Riemann-sum comparison for `p(x) e^{π i s x}` on `L` panels. -/
theorem riemann_ptilde_bound {L s : ℕ} (hL : 0 < L)
    {p : ℝ → ℝ} (hp : Continuous p)
    {Kp Mp : ℝ} (hKp : 0 ≤ Kp) (hMp : 0 ≤ Mp)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |p x - p y| ≤ Kp * |x - y|)
    (hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |p x| ≤ Mp) :
    ‖∑ y ∈ Finset.range L,
        (p ((y : ℝ) / L) : ℂ) *
          Complex.exp ((π * s * ((y : ℝ) / L) : ℝ) * Complex.I)‖ ≤
      (L : ℝ) * ‖ptildeOf p s‖ + 2 * (Kp + π * s * Mp) := by
  let K := Kp + π * s * Mp
  have hK : 0 ≤ K := by positivity
  let fre : ℝ → ℝ := fun x => p x * Real.cos (π * s * x)
  let fim : ℝ → ℝ := fun x => p x * Real.sin (π * s * x)
  have hcre : Continuous fre := by fun_prop
  have hcim : Continuous fim := by fun_prop
  have hre := Green241Fourier.lemma7_lipschitz hK hcre
    (fun x hx y hy => lipschitz_re_phase hKp hMp hlip hbd s hx hy) hL
  have him := Green241Fourier.lemma7_lipschitz hK hcim
    (fun x hx y hy => lipschitz_im_phase hKp hMp hlip hbd s hx hy) hL
  have hφ : Continuous fun x : ℝ =>
      (p x : ℂ) * Complex.exp ((π * s * x : ℝ) * Complex.I) :=
    continuous_phase p hp s
  have hint : IntervalIntegrable
      (fun x : ℝ => (p x : ℂ) * Complex.exp ((π * s * x : ℝ) * Complex.I))
      MeasureTheory.volume 0 1 :=
    hφ.intervalIntegrable _ _
  have hreI : (ptildeOf p s).re = ∫ x in (0 : ℝ)..1, fre x := by
    have h := intervalIntegral.intervalIntegral_re (𝕜 := ℂ) hint
    have hre : (ptildeOf p s).re =
        ∫ x in (0 : ℝ)..1, RCLike.re
          ((p x : ℂ) * Complex.exp ((π * s * x : ℝ) * Complex.I)) := by
      simpa [ptildeOf] using h.symm
    rw [hre]
    refine intervalIntegral.integral_congr ?_
    intro x _; exact re_phase p s x
  have himI : (ptildeOf p s).im = ∫ x in (0 : ℝ)..1, fim x := by
    have h := intervalIntegral.intervalIntegral_im (𝕜 := ℂ) hint
    have him : (ptildeOf p s).im =
        ∫ x in (0 : ℝ)..1, RCLike.im
          ((p x : ℂ) * Complex.exp ((π * s * x : ℝ) * Complex.I)) := by
      simpa [ptildeOf] using h.symm
    rw [him]
    refine intervalIntegral.integral_congr ?_
    intro x _; exact im_phase p s x
  let S : ℂ := ∑ y ∈ Finset.range L,
      (p ((y : ℝ) / L) : ℂ) *
        Complex.exp ((π * s * ((y : ℝ) / L) : ℝ) * Complex.I)
  have hSre : S.re = ∑ y ∈ Finset.range L, fre ((y : ℝ) / L) := by
    simp only [S, Complex.re_sum]
    refine Finset.sum_congr rfl ?_
    intro y _; exact re_phase p s _
  have hSim : S.im = ∑ y ∈ Finset.range L, fim ((y : ℝ) / L) := by
    simp only [S, Complex.im_sum]
    refine Finset.sum_congr rfl ?_
    intro y _; exact im_phase p s _
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hdiff :
      ‖ptildeOf p s - (1 / L : ℂ) * S‖ ≤ 2 * (K / L) := by
    have hnorm := norm_le_abs_re_add_abs_im (ptildeOf p s - (1 / L : ℂ) * S)
    have hreΔ : |(ptildeOf p s - (1 / L : ℂ) * S).re| ≤ K / L := by
      have : (ptildeOf p s - (1 / L : ℂ) * S).re =
          (∫ x in (0 : ℝ)..1, fre x) - (1 / L) * ∑ y ∈ Finset.range L, fre (y / L) := by
        simp [Complex.sub_re, Complex.mul_re, hreI, hSre]
      rw [this]
      exact hre
    have himΔ : |(ptildeOf p s - (1 / L : ℂ) * S).im| ≤ K / L := by
      have : (ptildeOf p s - (1 / L : ℂ) * S).im =
          (∫ x in (0 : ℝ)..1, fim x) - (1 / L) * ∑ y ∈ Finset.range L, fim (y / L) := by
        simp [Complex.sub_im, Complex.mul_im, himI, hSim]
      rw [this]
      exact him
    linarith
  have hS : ‖S‖ ≤ (L : ℝ) * ‖ptildeOf p s‖ + 2 * K := by
    have hmul : ‖S‖ = (L : ℝ) * ‖(1 / L : ℂ) * S‖ := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      field_simp [hL']
    have htri : ‖(1 / L : ℂ) * S‖ ≤ ‖ptildeOf p s‖ + ‖ptildeOf p s - (1 / L : ℂ) * S‖ := by
      have h := norm_sub_le (ptildeOf p s) (ptildeOf p s - (1 / L : ℂ) * S)
      simpa [sub_sub_cancel] using h
    calc ‖S‖ = (L : ℝ) * ‖(1 / L : ℂ) * S‖ := hmul
      _ ≤ (L : ℝ) * (‖ptildeOf p s‖ + ‖ptildeOf p s - (1 / L : ℂ) * S‖) :=
          mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg _)
      _ ≤ (L : ℝ) * (‖ptildeOf p s‖ + 2 * (K / L)) := by
          gcongr
      _ = (L : ℝ) * ‖ptildeOf p s‖ + 2 * K := by
          field_simp [hL']
  simpa [S, K] using hS

lemma riemann_sum_eq_phase {N v s : ℕ} [NeZero (2 * N + v)] (hv4 : 4 ∣ v)
    (p : ℝ → ℝ) :
    ∑ y ∈ Finset.range (halfMod N v),
        (p ((y : ℝ) / halfMod N v) : ℂ) *
          omega (2 * N + v) ^ (s * y) =
      ∑ y ∈ Finset.range (halfMod N v),
        (p ((y : ℝ) / halfMod N v) : ℂ) *
          Complex.exp ((π * s * ((y : ℝ) / halfMod N v) : ℝ) * Complex.I) := by
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [omega_pow_half_phase hv4]
  congr 2
  push_cast
  ring

/-- Green Lemma 8, discretisation half: for `r ≠ 0`,
`|Ĝ(r)| ≤ (N+v) |p̃(π |r|)| + C |r|`, with
`C = 2 (Kp + π Mp)` coming from Lemma 7 applied to the real and
imaginary parts of `p(x) e^{π i |r| x}`.  Hypotheses `4 ∣ v`,
`p(0)=0`, continuity, Lipschitz and boundedness of `p` are explicit. -/
theorem lemma8_G_bound {N v : ℕ} [NeZero (2 * N + v)]
    (hv4 : 4 ∣ v) {p : ℝ → ℝ} (hp0 : p 0 = 0) (hp : Continuous p)
    {Kp Mp : ℝ} (hKp : 0 ≤ Kp) (hMp : 0 ≤ Mp)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |p x - p y| ≤ Kp * |x - y|)
    (hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |p x| ≤ Mp)
    {r : ZMod (2 * N + v)} (hr : r ≠ 0) :
    ‖Green241Fourier.fhat (greenG N v p) r‖ ≤
      (N + v : ℝ) * ‖ptildeOf p (absFreq r)‖ +
        (2 * Kp + 2 * π * Mp) * absFreq r := by
  have hLpos : 0 < halfMod N v := halfMod_pos (N := N) hv4
  have hs : 1 ≤ absFreq r := absFreq_pos hr
  rw [norm_fhat_greenG hv4 hp0 hr, riemann_norm_absFreq,
    riemann_sum_eq_phase hv4]
  have hR := riemann_ptilde_bound (L := halfMod N v) (s := absFreq r)
    hLpos hp hKp hMp hlip hbd
  have hLle : (halfMod N v : ℝ) ≤ N + v := by
    have : halfMod N v ≤ N + v := by
      unfold halfMod; omega
    exact_mod_cast this
  have hK : 2 * (Kp + π * absFreq r * Mp) ≤
      (2 * Kp + 2 * π * Mp) * absFreq r := by
    have hsR : (1 : ℝ) ≤ absFreq r := by exact_mod_cast hs
    nlinarith [hKp, hMp, Real.pi_pos, hsR]
  calc ‖∑ y ∈ Finset.range (halfMod N v),
          (p ((y : ℝ) / halfMod N v) : ℂ) *
            Complex.exp ((π * absFreq r * ((y : ℝ) / halfMod N v) : ℝ) *
              Complex.I)‖
      ≤ (halfMod N v : ℝ) * ‖ptildeOf p (absFreq r)‖ +
          2 * (Kp + π * absFreq r * Mp) := hR
    _ ≤ (N + v : ℝ) * ‖ptildeOf p (absFreq r)‖ +
          (2 * Kp + 2 * π * Mp) * absFreq r := by
        have hpnorm : 0 ≤ ‖ptildeOf p (absFreq r)‖ := norm_nonneg _
        nlinarith [hLle, hK, hpnorm]

/-! ### `|Ĥ| ≤ |Ĝ|` from the trivial interval bound `|Î| ≤ v/4` -/

lemma fhat_smul {M : ℕ} (c : ℂ) (f : ZMod M → ℂ) (r : ZMod M) :
    Green241Fourier.fhat (fun x => c * f x) r =
      c * Green241Fourier.fhat f r := by
  simp [Green241Fourier.fhat, Finset.mul_sum, mul_assoc]

lemma fhat_greenH {N v : ℕ} [NeZero (2 * N + v)] (p : ℝ → ℝ)
    (r : ZMod (2 * N + v)) :
    Green241Fourier.fhat (greenH N v p) r =
      ((4 / v : ℝ) : ℂ) ^ 2 *
        Green241Fourier.fhat (greenG N v p) r *
        Green241Fourier.fhat (greenI N v) r *
        Green241Fourier.fhat (greenI N v) r := by
  have hfun : greenH N v p =
      fun x => ((4 / v : ℝ) : ℂ) ^ 2 *
        conv (greenG N v p) (conv (greenI N v) (greenI N v)) x :=
    rfl
  rw [hfun, fhat_smul, fhat_conv, fhat_conv]
  ring

lemma card_greenI_support {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) :
    ((Finset.univ : Finset (ZMod (2 * N + v))).filter
        fun x => 1 ≤ x.val ∧ x.val ≤ v / 4).card = v / 4 := by
  have hv4le : 4 ≤ v := Nat.le_of_dvd hv hv4
  have hdiv : 1 ≤ v / 4 := Nat.div_pos hv4le (by decide)
  have hlt : v / 4 < 2 * N + v := by omega
  let S := (Finset.Icc 1 (v / 4)).image fun n : ℕ => (n : ZMod (2 * N + v))
  have hS : ((Finset.univ : Finset (ZMod (2 * N + v))).filter
        fun x => 1 ≤ x.val ∧ x.val ≤ v / 4) = S := by
    ext x
    simp [S, Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro hx
      refine ⟨x.val, hx, ZMod.natCast_zmod_val x⟩
    · rintro ⟨n, hn, rfl⟩
      have hnlt : n < 2 * N + v := lt_of_le_of_lt hn.2 hlt
      simpa [ZMod.val_cast_of_lt hnlt] using hn
  rw [hS]
  have hinj : Set.InjOn (fun n : ℕ => (n : ZMod (2 * N + v)))
      (Finset.Icc 1 (v / 4)) := by
    intro a ha b hb hab
    have ha' : a < 2 * N + v :=
      lt_of_le_of_lt (Finset.mem_Icc.mp ha).2 hlt
    have hb' : b < 2 * N + v :=
      lt_of_le_of_lt (Finset.mem_Icc.mp hb).2 hlt
    have := congrArg ZMod.val hab
    simpa [ZMod.val_cast_of_lt ha', ZMod.val_cast_of_lt hb'] using this
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
  omega

lemma norm_fhat_greenI_le {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) (r : ZMod (2 * N + v)) :
    ‖Green241Fourier.fhat (greenI N v) r‖ ≤ (v / 4 : ℝ) := by
  have hM : 0 < 2 * N + v := Nat.pos_of_ne_zero (NeZero.ne _)
  rw [fhat_eq_zmod]
  refine le_trans (norm_sum_le _ _) ?_
  have hterm : ∀ x : ZMod (2 * N + v),
      ‖greenI N v x * omega (2 * N + v) ^ (r.val * x.val)‖ =
        if 1 ≤ x.val ∧ x.val ≤ v / 4 then 1 else 0 := by
    intro x
    rw [norm_mul, norm_pow, norm_omega hM, one_pow, mul_one]
    simp [greenI]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_boole]
  have := card_greenI_support (N := N) hv hv4
  rw [this]
  have hv4le : 4 ≤ v := Nat.le_of_dvd hv hv4
  have : ((v / 4 : ℕ) : ℝ) = (v : ℝ) / 4 := by
    have : 4 ∣ v := hv4
    exact Nat.cast_div this (by norm_num)
  rw [this]

/-- `|Ĥ(r)| ≤ |Ĝ(r)|`, from (20) and `|Î(r)| ≤ v/4`. -/
theorem norm_fhat_greenH_le_greenG {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) (p : ℝ → ℝ) (r : ZMod (2 * N + v)) :
    ‖Green241Fourier.fhat (greenH N v p) r‖ ≤
      ‖Green241Fourier.fhat (greenG N v p) r‖ := by
  rw [fhat_greenH, norm_mul, norm_mul, norm_mul]
  have hI := norm_fhat_greenI_le (N := N) hv hv4 r
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hscale : ‖((4 / v : ℝ) : ℂ) ^ 2‖ = (4 / v) ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    positivity
  rw [hscale]
  have hI2 : ‖Green241Fourier.fhat (greenI N v) r‖ ^ 2 ≤ (v / 4) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hI 2
  have hfac : (4 / v) ^ 2 * ‖Green241Fourier.fhat (greenI N v) r‖ ^ 2 ≤ 1 := by
    have : (4 / (v : ℝ)) ^ 2 * (v / 4) ^ 2 = 1 := by
      field_simp [hvR.ne']
    calc (4 / v) ^ 2 * ‖Green241Fourier.fhat (greenI N v) r‖ ^ 2
        ≤ (4 / v) ^ 2 * (v / 4) ^ 2 :=
          mul_le_mul_of_nonneg_left hI2 (by positivity)
      _ = 1 := this
  calc (4 / v) ^ 2 * ‖Green241Fourier.fhat (greenG N v p) r‖ *
          ‖Green241Fourier.fhat (greenI N v) r‖ *
          ‖Green241Fourier.fhat (greenI N v) r‖
      = ((4 / v) ^ 2 * ‖Green241Fourier.fhat (greenI N v) r‖ ^ 2) *
          ‖Green241Fourier.fhat (greenG N v p) r‖ := by ring
    _ ≤ 1 * ‖Green241Fourier.fhat (greenG N v p) r‖ :=
        mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
    _ = ‖Green241Fourier.fhat (greenG N v p) r‖ := one_mul _

/-- **Green Lemma 8.**  `|Ĥ(r)| ≤ |Ĝ(r)| ≤ (N+v)|p̃(π|r|)| + C|r|`.
The hypotheses `v > 0`, `4 ∣ v`, `p(0)=0`, and the Lipschitz /
boundedness data for `p` are written into the statement. -/
theorem lemma8_discretization {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) {p : ℝ → ℝ} (hp0 : p 0 = 0)
    (hp : Continuous p)
    {Kp Mp : ℝ} (hKp : 0 ≤ Kp) (hMp : 0 ≤ Mp)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |p x - p y| ≤ Kp * |x - y|)
    (hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |p x| ≤ Mp)
    {r : ZMod (2 * N + v)} (hr : r ≠ 0) :
    ‖Green241Fourier.fhat (greenH N v p) r‖ ≤
        ‖Green241Fourier.fhat (greenG N v p) r‖ ∧
      ‖Green241Fourier.fhat (greenG N v p) r‖ ≤
        (N + v : ℝ) * ‖ptildeOf p (absFreq r)‖ +
          (2 * Kp + 2 * π * Mp) * absFreq r :=
  ⟨norm_fhat_greenH_le_greenG hv hv4 p r,
    lemma8_G_bound hv4 hp0 hp hKp hMp hlip hbd hr⟩

/-! ## 5. Negative controls -/

lemma omega_two : omega 2 = -1 := by
  rw [omega]
  have h : (2 * π * Complex.I / (2 : ℂ)) = π * Complex.I := by ring
  rw [show (2 : ℕ) = (2 : ℂ) from rfl, h, Complex.exp_pi_mul_I]

/-- Nonzero test function on `ZMod 2`. -/
def fTwo : ZMod 2 → ℂ := fun x => if x = 0 then 1 else 0

lemma sum_zmod_two {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  rw [sum_zmod_eq_range, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  simp

lemma fhat_fTwo_zero : Green241Fourier.fhat fTwo (0 : ZMod 2) = 1 := by
  rw [fhat_eq_zmod, sum_zmod_two]
  simp [fTwo]

lemma fhat_fTwo_one : Green241Fourier.fhat fTwo (1 : ZMod 2) = 1 := by
  rw [fhat_eq_zmod, sum_zmod_two]
  have h1 : (1 : ZMod 2).val = 1 := rfl
  simp [fTwo, h1]

/-- Parseval on the concrete modulus `M = 2` and a nonzero function. -/
theorem parseval_M2 :
    ∑ r : ZMod 2, ‖Green241Fourier.fhat fTwo r‖ ^ 2 = 2 ∧
      (2 : ℝ) * ∑ x : ZMod 2, ‖fTwo x‖ ^ 2 = 2 := by
  have hsumf : ∑ x : ZMod 2, ‖fTwo x‖ ^ 2 = 1 := by
    rw [sum_zmod_two (fun x => ‖fTwo x‖ ^ 2)]
    simp [fTwo]
  constructor
  · have hP := parseval_fhat (M := 2) fTwo
    rw [hP, hsumf]
    norm_num
  · rw [hsumf]
    norm_num

/-- Zero-function control: Parseval is `0 = 0`. -/
theorem parseval_zero {M : ℕ} [NeZero M] :
    ∑ r : ZMod M, ‖Green241Fourier.fhat (0 : ZMod M → ℂ) r‖ ^ 2 = 0 ∧
      (M : ℝ) * ∑ x : ZMod M, ‖(0 : ZMod M → ℂ) x‖ ^ 2 = 0 := by
  constructor
  · simp [parseval_fhat]
  · simp

/-- Wraparound control: for `N = 3`, `A = {1,2,3}` and modulus `M = 4 ≤ 2N`,
circular energy differs from integer additive energy.  Thus a positive
padding `v` in `M = 2N+v` is load-bearing. -/
theorem wraparound_fails_of_M_le_two_mul_N :
    (4 : ℕ) ≤ 2 * 3 ∧
      (∑ z : ZMod 4, circPairCount ({1, 2, 3} : Finset ℕ) z ^ 2) ≠
        GreenB3.energyCount (({1, 2, 3} : Finset ℕ).image fun n : ℕ => (n : ℤ)) := by
  constructor
  · decide
  · decide

end

end Green241Parseval

#print axioms Green241Parseval.ortho_root_unity
#print axioms Green241Parseval.parseval_fhat
#print axioms Green241Parseval.parseval_polarised
#print axioms Green241Parseval.fhat_conv
#print axioms Green241Parseval.parseval_fourth_moment
#print axioms Green241Parseval.circular_energy_eq_energyCount
#print axioms Green241Parseval.circular_energy_le_of_isBr3
#print axioms Green241Parseval.norm_fhat_greenG
#print axioms Green241Parseval.lemma8_G_bound
#print axioms Green241Parseval.norm_fhat_greenH_le_greenG
#print axioms Green241Parseval.lemma8_discretization
#print axioms Green241Parseval.parseval_M2
#print axioms Green241Parseval.parseval_zero
#print axioms Green241Parseval.wraparound_fails_of_M_le_two_mul_N



