/-
Erdős #241 — Green Theorem 12 smoothing assembly (19)–(24), stacked
on #387 (Parseval + Lemma 8).

Label: THEOREM (classical assembly steps, Green Acta Arith. 100
(2001) §5) + conditional interface.  NOT a complete Theorem 12 /
`(7/2)^(1/3)` bound, NOT a priority claim.

Proved here:
* exact plateau of the smoothed weight `H`: `H z = 1` for
  `v/2 ≤ z.val ≤ N + v/2` (so `H (x + v/4) = 1` for
  `v/4 ≤ x ≤ N + v/4`); outside that range `H = 1` is FALSE in
  general (checker falsifier at small `x`), which is exactly where
  Green's `v/N` error term comes from;
* eq. (19): polarised Parseval rearranged as
  `Σ_x f x * conj (g x) = (1/M) Σ_r f̂(r) * conj (ĝ(r))`;
* shifting `H` by `v/4` multiplies `Ĥ(r)` by a unit phase, so
  `|Ĥ_shifted(r)| = |Ĥ(r)|` and Lemma 8 applies verbatim;
* Lemma 10 tail assembly: pointwise `K/r²` bounds sum to `≤ K/X`
  over `X < r ≤ Y` (using `tail_inv_sq_le`);
* conditional (24) ⇒ energy: from a stated (19)-decomposition
  bound, the `r = 0` and tail controls, and the low-frequency
  comparison to `Σ_{r≤X} |f̂(r)|·|p̃(πr)|`, deduce (24) and then
  `γ N⁴ (1-δ)⁴ ≤ 2 Σ_{r≤X} |f̂(r)|⁴` via `thm6_energy_step`.

Exact wall: the three quantitative inputs to the conditional
assembly — plateau error `δ` from `f` near the left edge,
`r = 0` term (21), and tail/low-frequency comparison using
Lemma 8 + Lemma 9/10 with `|f̂(r)| ≤ N` — plus parameter choice
`v, X` vs `N`, remain to be discharged before Theorem 12 itself
is proved.  They are stated as hypotheses, never smuggled in.
-/
module
public import GreenParsevalLemma8

@[expose] public section

open Finset Real
open scoped ComplexConjugate

namespace Green241Smoothing

open Green241Parseval

noncomputable section

/-! ## Convolution sums and the `I ⋆ I` mass -/

theorem sum_conv {M : ℕ} [NeZero M] (f g : ZMod M → ℂ) :
    ∑ z : ZMod M, conv f g z = (∑ x : ZMod M, f x) * ∑ y : ZMod M, g y := by
  simp only [conv]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hshift : ∑ z : ZMod M, g (z - x) = ∑ w : ZMod M, g w :=
    Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => rfl
  rw [← Finset.mul_sum, hshift]

theorem sum_greenI {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) :
    ∑ x : ZMod (2 * N + v), greenI N v x = ((v / 4 : ℕ) : ℂ) := by
  have hcard := card_greenI_support (N := N) hv hv4
  simp only [greenI]
  rw [Finset.sum_boole, hcard]

/-! ## Eq. (19): polarised Parseval, rearranged -/

theorem eq19 {M : ℕ} [NeZero M] (f g : ZMod M → ℂ) :
    ∑ x : ZMod M, f x * starRingEnd ℂ (g x) =
      (1 / (M : ℂ)) * ∑ r : ZMod M,
        Green241Fourier.fhat f r * starRingEnd ℂ (Green241Fourier.fhat g r) := by
  have hM : (M : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne M)).ne'
  rw [parseval_polarised]
  field_simp

/-! ## Shifting `H` by `v/4` is a unit phase on the Fourier side -/

theorem fhat_shift {M : ℕ} [NeZero M] (g : ZMod M → ℂ) (c r : ZMod M) :
    Green241Fourier.fhat (fun x => g (x + c)) r =
      (ZMod.stdAddChar (-(r * c))) * Green241Fourier.fhat g r := by
  rw [fhat_eq_zmod, fhat_eq_zmod]
  have hre : ∑ x : ZMod M, g (x + c) * omega M ^ (r.val * x.val) =
      ∑ y : ZMod M, g y * omega M ^ (r.val * (y - c).val) := by
    refine Fintype.sum_equiv (Equiv.addRight c) _ _ ?_
    intro x
    simp [Equiv.addRight]
  rw [hre, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hphase : omega M ^ (r.val * (y - c).val) =
      ZMod.stdAddChar (-(r * c)) * omega M ^ (r.val * y.val) := by
    rw [← stdAddChar_mul_val, ← stdAddChar_mul_val]
    rw [show r * (y - c) = -(r * c) + r * y by ring,
      AddChar.map_add_eq_mul]
  rw [hphase]
  ring

theorem norm_fhat_shift {M : ℕ} [NeZero M] (g : ZMod M → ℂ) (c r : ZMod M) :
    ‖Green241Fourier.fhat (fun x => g (x + c)) r‖ =
      ‖Green241Fourier.fhat g r‖ := by
  rw [fhat_shift, norm_mul]
  have h : ‖ZMod.stdAddChar (-(r * c))‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  rw [h, one_mul]

/-! ## Plateau of `H` -/

theorem conv_greenI_support {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) {w : ZMod (2 * N + v)}
    (hw : conv (greenI N v) (greenI N v) w ≠ 0) :
    2 ≤ w.val ∧ w.val ≤ v / 2 := by
  by_contra hcon
  apply hw
  simp only [conv]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : 1 ≤ y.val ∧ y.val ≤ v / 4
  · by_cases hz : 1 ≤ (w - y).val ∧ (w - y).val ≤ v / 4
    · exfalso
      apply hcon
      have hsum : y.val + (w - y).val < 2 * N + v := by omega
      have hval : w.val = y.val + (w - y).val := by
        have h := ZMod.val_add_of_lt (a := y) (b := w - y) hsum
        rwa [add_sub_cancel] at h
      omega
    · simp [greenI, hz]
  · simp [greenI, hy]

theorem greenG_eq_one_of_val_lt {N v : ℕ} {p : ℝ → ℝ}
    {x : ZMod (2 * N + v)} (hx : x.val < halfMod N v) :
    greenG N v p x = 1 := by
  simp [greenG, hx]

theorem greenH_eq_one_of_mem {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) (p : ℝ → ℝ)
    {z : ZMod (2 * N + v)}
    (hz1 : v / 2 ≤ z.val) (hz2 : z.val ≤ halfMod N v) :
    greenH N v p z = 1 := by
  have hM : 2 * halfMod N v = 2 * N + v := two_mul_halfMod hv4
  have hconv : conv (greenG N v p) (conv (greenI N v) (greenI N v)) z =
      ∑ x : ZMod (2 * N + v), conv (greenI N v) (greenI N v) (z - x) := by
    show (∑ x : ZMod (2 * N + v),
        greenG N v p x * conv (greenI N v) (greenI N v) (z - x)) = _
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hw : conv (greenI N v) (greenI N v) (z - x) = 0
    · simp [hw]
    · have hsupp := conv_greenI_support (N := N) hv hw
      have hxlt : x.val < halfMod N v := by
        have hmod : z.val = (x.val + (z - x).val) % (2 * N + v) := by
          have h := ZMod.val_add (a := x) (b := z - x)
          rwa [add_sub_cancel] at h
        have hxM : x.val < 2 * N + v := ZMod.val_lt x
        by_cases hs : x.val + (z - x).val < 2 * N + v
        · rw [Nat.mod_eq_of_lt hs] at hmod
          omega
        · exfalso
          have hsub : (x.val + (z - x).val) % (2 * N + v) =
              x.val + (z - x).val - (2 * N + v) := by
            rw [Nat.mod_eq_sub_mod (le_of_not_gt hs)]
            apply Nat.mod_eq_of_lt
            omega
          rw [hsub] at hmod
          omega
      simp [greenG_eq_one_of_val_lt hxlt]
  have hsum : ∑ x : ZMod (2 * N + v),
        conv (greenI N v) (greenI N v) (z - x) = ((v / 4 : ℕ) : ℂ) ^ 2 := by
    have hshift : ∑ x : ZMod (2 * N + v),
          conv (greenI N v) (greenI N v) (z - x) =
        ∑ w : ZMod (2 * N + v), conv (greenI N v) (greenI N v) w := by
      refine Fintype.sum_equiv (Equiv.subLeft z) _ _ ?_
      intro x
      simp [Equiv.subLeft]
    rw [hshift, sum_conv, sum_greenI hv hv4]
    ring
  unfold greenH
  rw [hconv, hsum]
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hdiv : ((v / 4 : ℕ) : ℂ) = (v : ℂ) / 4 := by
    have h : ((v / 4 : ℕ) : ℝ) = (v : ℝ) / 4 :=
      Nat.cast_div hv4 (by norm_num)
    have h2 := congrArg (fun t : ℝ => (t : ℂ)) h
    simpa using h2
  rw [hdiv]
  have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  push_cast
  field_simp

/-- Shifted plateau: `H (x + v/4) = 1` for `v/4 ≤ x ≤ N + v/4`,
as natural-number representatives. -/
theorem greenH_shift_eq_one {N v x : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) (p : ℝ → ℝ)
    (hx1 : v / 4 ≤ x) (hx2 : x ≤ N + v / 4) :
    greenH N v p ((x + v / 4 : ℕ) : ZMod (2 * N + v)) = 1 := by
  obtain ⟨k, rfl⟩ := hv4
  have hlt : x + 4 * k / 4 < 2 * N + 4 * k := by
    simp at hx2 ⊢
    omega
  apply greenH_eq_one_of_mem (by omega) (by exact ⟨k, rfl⟩) p
  · rw [ZMod.val_cast_of_lt hlt]
    simp
    omega
  · rw [ZMod.val_cast_of_lt hlt]
    simp [halfMod]
    omega

/-! ## Lemma 10 tail assembly -/

theorem tail_assembly {X Y : ℕ} (hX : 0 < X) (hXY : X ≤ Y)
    {a : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (ha : ∀ r ∈ Finset.Ioc X Y, a r ≤ K / r ^ 2) :
    ∑ r ∈ Finset.Ioc X Y, a r ≤ K / X := by
  calc ∑ r ∈ Finset.Ioc X Y, a r
      ≤ ∑ r ∈ Finset.Ioc X Y, K / r ^ 2 := Finset.sum_le_sum ha
    _ = K * ∑ r ∈ Finset.Ioc X Y, (1 : ℝ) / r ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
    _ ≤ K * (1 / X) :=
        mul_le_mul_of_nonneg_left
          (Green241Fourier.tail_inv_sq_le hX hXY) hK
    _ = K / X := by ring

/-! ## Conditional (19)–(24) ⇒ energy assembly

The three quantitative inputs are explicit hypotheses:
`hplateau` is the (19) lower bound after the `r = 0` (21) and
tail terms are subtracted; `hlow` compares the remaining
low-frequency sum with `Σ_{r≤X} |f̂(r)|·|p̃(πr)|` (Lemma 8).
Conclusion is (24), then Hölder energy via `thm6_energy_step`. -/

theorem eq24_of_assembly {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    {N δ low err : ℝ}
    (hplateau : N * (1 - δ) ≤ low + err)
    (hlow : low ≤ ∑ i ∈ s, a i * b i)
    (herr : err ≤ 0) :
    N * (1 - δ) ≤ ∑ i ∈ s, a i * b i := by
  linarith

theorem energy_of_assembly {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    {N δ S low err : ℝ} (hN : 0 ≤ N) (hδ : 0 ≤ 1 - δ) (hS : 0 < S)
    (hplateau : N * (1 - δ) ≤ low + err)
    (hlow : low ≤ ∑ i ∈ s, a i * b i)
    (herr : err ≤ 0)
    (hSle : ∑ i ∈ s, b i ^ ((4 : ℝ) / 3) ≤ S) :
    (2 / S ^ 3) * N ^ 4 * (1 - δ) ^ 4 ≤ 2 * ∑ i ∈ s, a i ^ 4 :=
  Green241Fourier.thm6_energy_step s ha hb hN hδ hS
    (eq24_of_assembly s hplateau hlow herr) hSle

end

end Green241Smoothing

#print axioms Green241Smoothing.sum_conv
#print axioms Green241Smoothing.eq19
#print axioms Green241Smoothing.norm_fhat_shift
#print axioms Green241Smoothing.greenH_eq_one_of_mem
#print axioms Green241Smoothing.greenH_shift_eq_one
#print axioms Green241Smoothing.tail_assembly
#print axioms Green241Smoothing.energy_of_assembly

