/-
Erdős #241 — Green Theorem 12 smoothing assembly (19)–(24).

Label: THEOREM for the smoothing assembly and Theorem 12, with
explicit support `{1,…,N}`, mass `∑ f = N`, and `4 ∣ v`.
EXACT WALL for Green's `(7/2)^{1/3}` counting bound: that step is
the §6 interval assembly, named `GreenB3IntervalAssembly`.
NOT a priority claim.

Existing `greenH` uses standard circular convolution, so its plateau
is `v/2 ≤ z.val ≤ N+v/2`.  The paper's shift by `v/4` matches Green's
*correlation* smoother; for the landed `greenH` the load-bearing shift
on `{1,…,N}` is `v/2`.  Both facts are proved below, together with a
left-edge falsifier for the `v/4` shift.
-/
module
public import GreenSmoothing

@[expose] public section

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

open Finset Real
open scoped ComplexConjugate

namespace Green241Assembly

open Green241Parseval Green241Smoothing

noncomputable section

/-! ## Green's test function: the Lemma 8 hypotheses -/

lemma p_zero : Green241.p 0 = 0 := by
  simp [Green241.p]
  norm_num

lemma continuous_p : Continuous Green241.p := by
  unfold Green241.p
  fun_prop

lemma abs_sub_half_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |x - 1 / 2| ≤ 1 / 2 := by
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]

lemma p_nonneg_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ Green241.p x := by
  have habs := abs_sub_half_le hx
  have hpow : (x - 1 / 2) ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) habs 4
    rwa [← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (x - 1 / 2) ^ 4)] at this
  have hmul : 40 * (x - 1 / 2) ^ 4 ≤ 40 * (1 / 2 : ℝ) ^ 4 :=
    mul_le_mul_of_nonneg_left hpow (by norm_num)
  simp only [Green241.p]
  norm_num at hmul ⊢
  linarith

lemma p_le_five_halves (x : ℝ) : Green241.p x ≤ 5 / 2 := by
  simp only [Green241.p]
  have : 0 ≤ 40 * (x - 1 / 2) ^ 4 := by positivity
  linarith

lemma p_abs_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |Green241.p x| ≤ 5 / 2 := by
  rw [abs_of_nonneg (p_nonneg_of_mem hx)]
  exact p_le_five_halves x

lemma p_lipschitz {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |Green241.p x - Green241.p y| ≤ 20 * |x - y| := by
  have ha := abs_sub_half_le hx
  have hb := abs_sub_half_le hy
  set a := x - 1 / 2
  set b := y - 1 / 2
  have hdiff : Green241.p x - Green241.p y = -40 * (a ^ 4 - b ^ 4) := by
    simp [Green241.p, a, b]
    ring
  have hfact : a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by
    ring
  have hsum : |a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3| ≤ 1 / 2 := by
    have ha3 : |a| ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) ha 3
    have hb3 : |b| ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hb 3
    have ha2b : |a| ^ 2 * |b| ≤ (1 / 2 : ℝ) ^ 3 := by
      have := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha 2) hb
        (abs_nonneg _) (by positivity)
      convert this using 1
      ring
    have hab2 : |a| * |b| ^ 2 ≤ (1 / 2 : ℝ) ^ 3 := by
      have := mul_le_mul ha (pow_le_pow_left₀ (abs_nonneg _) hb 2)
        (by positivity) (by positivity)
      convert this using 1
      ring
    have h1 := abs_add_le (a ^ 3) (a ^ 2 * b)
    have h2 := abs_add_le (a ^ 3 + a ^ 2 * b) (a * b ^ 2)
    have h3 := abs_add_le (a ^ 3 + a ^ 2 * b + a * b ^ 2) (b ^ 3)
    have e1 : |a ^ 3| = |a| ^ 3 := abs_pow _ _
    have e2 : |a ^ 2 * b| = |a| ^ 2 * |b| := by rw [abs_mul, abs_pow]
    have e3 : |a * b ^ 2| = |a| * |b| ^ 2 := by rw [abs_mul, abs_pow]
    have e4 : |b ^ 3| = |b| ^ 3 := abs_pow _ _
    linarith
  rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 40), hfact,
    abs_mul]
  have habsxy : |a - b| = |x - y| := by simp [a, b]
  rw [habsxy]
  have : 40 * (|x - y| * |a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3|) ≤
      40 * (|x - y| * (1 / 2)) := by
    gcongr
  linarith

/-! ## Frequency and modulus helpers -/

lemma two_mul_half {v : ℕ} (hv4 : 4 ∣ v) : 2 * (v / 2) = v := by
  obtain ⟨k, rfl⟩ := hv4
  have : 4 * k / 2 = 2 * k := by omega
  omega

lemma half_shift_lt {N v x : ℕ} (hM : 0 < 2 * N + v) (hx : x ≤ N) :
    x + v / 2 < 2 * N + v := by
  have h1 : x + v / 2 ≤ N + v / 2 := Nat.add_le_add_right hx _
  have h2 : N + v / 2 < 2 * N + v := by
    cases N with
    | zero =>
      have hv : 0 < v := by omega
      have : v / 2 < v := Nat.div_lt_self hv (by decide : 1 < 2)
      simpa using this
    | succ N =>
      have hdiv : v / 2 ≤ v := Nat.div_le_self v 2
      have hle : N.succ + v / 2 ≤ N.succ + v := Nat.add_le_add_left hdiv _
      have hlt : N.succ + v < 2 * N.succ + v := by omega
      exact lt_of_le_of_lt hle hlt
  exact lt_of_le_of_lt h1 h2

lemma val_add_half {N v x : ℕ} [NeZero (2 * N + v)] (_hv4 : 4 ∣ v)
    (_hx1 : 1 ≤ x) (hx2 : x ≤ N) :
    (((x + v / 2 : ℕ) : ZMod (2 * N + v))).val = x + v / 2 :=
  ZMod.val_cast_of_lt (half_shift_lt (Nat.pos_of_ne_zero (NeZero.ne _)) hx2)

lemma absFreq_le_halfMod {N v : ℕ} [NeZero (2 * N + v)] (hv4 : 4 ∣ v)
    (r : ZMod (2 * N + v)) : absFreq r ≤ halfMod N v := by
  have hM : 2 * halfMod N v = 2 * N + v := two_mul_halfMod hv4
  unfold absFreq
  have hlt : r.val < 2 * N + v := ZMod.val_lt r
  by_cases h : r.val ≤ (2 * N + v) - r.val
  · have : r.val ≤ halfMod N v := by
      have : 2 * r.val ≤ 2 * N + v := by omega
      omega
    exact min_le_of_left_le this
  · have : (2 * N + v) - r.val ≤ halfMod N v := by
      have : 2 * ((2 * N + v) - r.val) ≤ 2 * N + v := by omega
      omega
    exact min_le_of_right_le this

/-! ## Window: `H(x + v/2) = 1` on `{1,…,N}` -/

/-- For the landed standard-convolution smoother, the plateau covering
`{1,…,N}` is the shift by `v/2`. -/
theorem H_eq_one_on_Icc {N v x : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) (hx1 : 1 ≤ x) (hx2 : x ≤ N) :
    greenH N v Green241.p ((x + v / 2 : ℕ) : ZMod (2 * N + v)) = 1 := by
  have hval := val_add_half (N := N) hv4 hx1 hx2
  apply greenH_eq_one_of_mem hv hv4 Green241.p
  · rw [hval]
    exact Nat.le_add_left _ _
  · rw [hval]
    simp [halfMod]
    omega

/-- The paper's `v/4` shift *does* land on the plateau once
`v/4 ≤ x`.  Combined with `H_eq_one_on_Icc`, this is the corrected
window statement for the landed smoother. -/
theorem H_eq_one_on_Icc_shift_quarter {N v x : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) (hx1 : v / 4 ≤ x) (hx2 : x ≤ N) :
    greenH N v Green241.p ((x + v / 4 : ℕ) : ZMod (2 * N + v)) = 1 :=
  greenH_shift_eq_one hv hv4 Green241.p hx1 (by omega)

/-! ## `G ≤ 1` and a structural left-edge falsifier -/

lemma greenG_re_le_one {N v : ℕ} [NeZero (2 * N + v)] (hv4 : 4 ∣ v)
    (x : ZMod (2 * N + v)) : (greenG N v Green241.p x).re ≤ 1 := by
  have hL : 0 < halfMod N v := halfMod_pos (N := N) hv4
  by_cases hx : x.val < halfMod N v
  · simp [greenG, hx]
  · have hxL : halfMod N v ≤ x.val := le_of_not_gt hx
    have hxM : x.val < 2 * N + v := ZMod.val_lt x
    have hML : 2 * halfMod N v = 2 * N + v := two_mul_halfMod hv4
    have hy : (x.val : ℝ) / halfMod N v - 1 ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · have : (halfMod N v : ℝ) ≤ x.val := by exact_mod_cast hxL
        have hL0 : (0 : ℝ) < halfMod N v := by exact_mod_cast hL
        rw [sub_nonneg, le_div_iff₀ hL0]
        linarith
      · have : (x.val : ℝ) < 2 * halfMod N v := by
          exact_mod_cast (by omega : x.val < 2 * halfMod N v)
        have hL0 : (0 : ℝ) < halfMod N v := by exact_mod_cast hL
        rw [sub_le_iff_le_add, div_le_iff₀ hL0]
        linarith
    have hp := p_nonneg_of_mem hy
    have hG : greenG N v Green241.p x =
        (1 - Green241.p ((x.val : ℝ) / halfMod N v - 1) : ℂ) := by
      simp [greenG, hx]
    rw [hG, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    linarith

lemma conv_II_re_nonneg {N v : ℕ} [NeZero (2 * N + v)]
    (w : ZMod (2 * N + v)) :
    0 ≤ (conv (greenI N v) (greenI N v) w).re := by
  simp only [conv, Complex.re_sum, greenI]
  refine Finset.sum_nonneg ?_
  intro x _
  split_ifs <;> simp

lemma greenG_im {N v : ℕ} (x : ZMod (2 * N + v)) :
    (greenG N v Green241.p x).im = 0 := by
  by_cases hx : x.val < halfMod N v
  · simp [greenG, hx]
  · simp [greenG, hx, Complex.sub_im, Complex.ofReal_im]

lemma conv_II_im {N v : ℕ} [NeZero (2 * N + v)]
    (w : ZMod (2 * N + v)) :
    (conv (greenI N v) (greenI N v) w).im = 0 := by
  simp only [conv, Complex.im_sum, greenI]
  refine Finset.sum_eq_zero ?_
  intro x _
  split_ifs <;> simp

/-- If some positive `I⋆I` mass at `z` sees a strictly smaller `G`
value, then `H(z) ≠ 1`. -/
theorem greenH_ne_one_of_G_lt {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) {z x0 : ZMod (2 * N + v)}
    (hG : (greenG N v Green241.p x0).re < 1)
    (hII : 0 < (conv (greenI N v) (greenI N v) (z - x0)).re) :
    greenH N v Green241.p z ≠ 1 := by
  intro hH
  have hmass : ∑ x : ZMod (2 * N + v),
        conv (greenI N v) (greenI N v) (z - x) =
      ((v / 4 : ℕ) : ℂ) ^ 2 := by
    have hshift : ∑ x : ZMod (2 * N + v),
          conv (greenI N v) (greenI N v) (z - x) =
        ∑ w : ZMod (2 * N + v), conv (greenI N v) (greenI N v) w :=
      Fintype.sum_equiv (Equiv.subLeft z) _ _ fun x => by simp [Equiv.subLeft]
    rw [hshift, sum_conv, sum_greenI hv hv4]
    ring
  have hHdef : greenH N v Green241.p z =
      ((4 / v : ℝ) : ℂ) ^ 2 *
        ∑ x : ZMod (2 * N + v),
          greenG N v Green241.p x *
            conv (greenI N v) (greenI N v) (z - x) :=
    rfl
  have hsumlt :
      (∑ x : ZMod (2 * N + v),
          (greenG N v Green241.p x).re *
            (conv (greenI N v) (greenI N v) (z - x)).re) <
        ∑ x : ZMod (2 * N + v),
          (conv (greenI N v) (greenI N v) (z - x)).re := by
    refine Finset.sum_lt_sum ?_ ?_
    · intro x _
      have hGle := greenG_re_le_one (N := N) hv4 x
      have hIIpos := conv_II_re_nonneg (N := N) (v := v) (z - x)
      nlinarith
    · refine ⟨x0, mem_univ _, ?_⟩
      nlinarith
  have hreH : (greenH N v Green241.p z).re =
      (4 / v : ℝ) ^ 2 *
        ∑ x : ZMod (2 * N + v),
          (greenG N v Green241.p x).re *
            (conv (greenI N v) (greenI N v) (z - x)).re := by
    have hscale_im : (((4 / v : ℝ) : ℂ) ^ 2).im = 0 := by
      simp [pow_two, Complex.mul_im]
    have hsum_im :
        (∑ x : ZMod (2 * N + v),
            greenG N v Green241.p x *
              conv (greenI N v) (greenI N v) (z - x)).im = 0 := by
      simp only [Complex.im_sum, Complex.mul_im, greenG_im, conv_II_im,
        mul_zero, zero_mul, add_zero, sum_const_zero]
    rw [hHdef, Complex.mul_re, hscale_im, hsum_im]
    simp only [mul_zero, sub_zero]
    have hscale_re : (((4 / v : ℝ) : ℂ) ^ 2).re = (4 / v : ℝ) ^ 2 := by
      simp [pow_two, Complex.mul_re]
    rw [hscale_re]
    congr 1
    simp only [Complex.re_sum, Complex.mul_re, greenG_im, conv_II_im, mul_zero,
      sub_zero]
  have hmassre :
      ∑ x : ZMod (2 * N + v),
          (conv (greenI N v) (greenI N v) (z - x)).re =
        ((v / 4 : ℕ) : ℝ) ^ 2 := by
    have hre := congrArg Complex.re hmass
    have hpow : ((((v / 4 : ℕ) : ℂ) ^ 2).re) = ((v / 4 : ℕ) : ℝ) ^ 2 := by
      simp [pow_two, Complex.mul_re]
    simpa [Complex.re_sum, hpow] using hre
  have hv4le : 4 ≤ v := Nat.le_of_dvd hv hv4
  have hscale : (4 / v : ℝ) ^ 2 * ((v / 4 : ℕ) : ℝ) ^ 2 = 1 := by
    have hdiv : ((v / 4 : ℕ) : ℝ) = (v : ℝ) / 4 :=
      Nat.cast_div hv4 (by norm_num)
    rw [hdiv]
    field_simp [show (v : ℝ) ≠ 0 from by exact_mod_cast hv.ne']
  have : (greenH N v Green241.p z).re < 1 := by
    rw [hreH, ← hscale, ← hmassre]
    have hpos : (0 : ℝ) < (4 / v) ^ 2 := by positivity
    exact mul_lt_mul_of_pos_left hsumlt hpos
  have : (greenH N v Green241.p z).re = 1 := by simp [hH]
  linarith

lemma p_thirtyone_fortieths_pos : 0 < Green241.p (31 / 40) := by
  simp [Green241.p]
  norm_num

lemma greenG_71 : greenG 20 40 Green241.p (71 : ZMod 80) =
    (1 - Green241.p (31 / 40) : ℂ) := by
  have hval : (71 : ZMod 80).val = 71 := by decide
  have hL : halfMod 20 40 = 40 := by simp [halfMod]
  have : ¬ (71 : ZMod 80).val < halfMod 20 40 := by
    rw [hval, hL]; decide
  have hG : greenG 20 40 Green241.p (71 : ZMod 80) =
      (1 - Green241.p ((71 : ℝ) / 40 - 1) : ℂ) := by
    simp [greenG, hval, hL]
  rw [hG]
  norm_num

lemma conv_II_20_pos :
    0 < (conv (greenI 20 40) (greenI 20 40) (20 : ZMod 80)).re := by
  -- `I` is supported on `{1,…,10}`, so the pair `(10,10)` contributes.
  have h10 : (10 : ZMod 80).val = 10 := by decide
  have hsub : ((20 : ZMod 80) - 10).val = 10 := by decide
  have hI10 : greenI 20 40 (10 : ZMod 80) = 1 := by
    unfold greenI
    simp [h10]
  have hIsub : greenI 20 40 ((20 : ZMod 80) - 10) = 1 := by
    unfold greenI
    simp [hsub]
  have hterm :
      greenI 20 40 (10 : ZMod 80) *
          greenI 20 40 ((20 : ZMod 80) - 10) = 1 := by
    rw [hI10, hIsub, mul_one]
  have hnonneg : ∀ x : ZMod 80,
      0 ≤ (greenI 20 40 x * greenI 20 40 ((20 : ZMod 80) - x)).re := by
    intro x
    unfold greenI
    split_ifs <;> simp
  have hsum :
      (conv (greenI 20 40) (greenI 20 40) (20 : ZMod 80)).re =
        ∑ x : ZMod 80,
          (greenI 20 40 x * greenI 20 40 ((20 : ZMod 80) - x)).re := by
    simp [conv, Complex.re_sum]
  rw [hsum]
  refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) ?_
  have := Finset.single_le_sum (fun x _ => hnonneg x) (mem_univ (10 : ZMod 80))
  have hre : (greenI 20 40 (10 : ZMod 80) *
      greenI 20 40 ((20 : ZMod 80) - 10)).re = 1 := by
    rw [hterm]
    simp
  rwa [hre] at this

/-- Load-bearing falsifier: the paper's shift `v/4` does **not** put
`x = 1` on the plateau of the landed `greenH` at `N = 20`, `v = 40`. -/
theorem H_shift_quarter_fails_left_edge :
    greenH 20 40 Green241.p (11 : ZMod 80) ≠ 1 := by
  refine greenH_ne_one_of_G_lt (N := 20) (v := 40) (by decide) (by decide)
    (x0 := (71 : ZMod 80)) ?_ ?_
  · have hG := greenG_71
    have hp := p_thirtyone_fortieths_pos
    simp [hG]
    linarith
  · have : (11 : ZMod 80) - 71 = (20 : ZMod 80) := by decide
    rw [this]
    exact conv_II_20_pos

theorem H_shift_quarter_fails_left_edge_nat :
    greenH 20 40 Green241.p ((1 + 40 / 4 : ℕ) : ZMod (2 * 20 + 40)) ≠ 1 := by
  have hz : ((1 + 40 / 4 : ℕ) : ZMod (2 * 20 + 40)) = (11 : ZMod (2 * 20 + 40)) := by
    decide
  rw [hz]
  exact H_shift_quarter_fails_left_edge

/-! ## Shifted smoother and the mass identity -/

/-- Shift of the landed smoother by `v/2`, which is the plateau shift
for standard circular convolution. -/
def greenHShift (N v : ℕ) [NeZero (2 * N + v)] : ZMod (2 * N + v) → ℂ :=
  fun x => greenH N v Green241.p (x + ((v / 2 : ℕ) : ZMod (2 * N + v)))

lemma greenI_im {N v : ℕ} (x : ZMod (2 * N + v)) :
    (greenI N v x).im = 0 := by
  unfold greenI
  split_ifs <;> simp

lemma greenH_im {N v : ℕ} [NeZero (2 * N + v)] (z : ZMod (2 * N + v)) :
    (greenH N v Green241.p z).im = 0 := by
  unfold greenH
  have hscale : ((((4 / v : ℝ) : ℂ) ^ 2).im) = 0 := by
    simp [pow_two, Complex.mul_im]
  have hconv :
      (conv (greenG N v Green241.p)
          (conv (greenI N v) (greenI N v)) z).im = 0 := by
    unfold conv
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero ?_
    intro x _
    have hI : (∑ x_1 : ZMod (2 * N + v),
        greenI N v x_1 * greenI N v (z - x - x_1)).im = 0 :=
      conv_II_im (z - x)
    rw [Complex.mul_im, greenG_im x, hI]
    ring
  rw [Complex.mul_im, hscale, hconv]
  ring

lemma greenHShift_im {N v : ℕ} [NeZero (2 * N + v)]
    (x : ZMod (2 * N + v)) : (greenHShift N v x).im = 0 :=
  greenH_im _

lemma star_of_im_zero {z : ℂ} (hz : z.im = 0) : starRingEnd ℂ z = z := by
  apply Complex.ext <;> simp [hz]

/-- Support and mass hypotheses that rule out the vacuous `f = 0` case. -/
def SupportedMass (N v : ℕ) [NeZero (2 * N + v)]
    (f : ZMod (2 * N + v) → ℂ) : Prop :=
  (∀ x, (f x).im = 0) ∧
    (∀ x, 0 ≤ (f x).re) ∧
    (∀ x, f x ≠ 0 → 1 ≤ x.val ∧ x.val ≤ N) ∧
    ∑ x : ZMod (2 * N + v), f x = (N : ℂ)

theorem H_eq_one_on_support {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) {x : ZMod (2 * N + v)}
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ N) :
    greenHShift N v x = 1 := by
  have hx : x = (x.val : ZMod (2 * N + v)) := (ZMod.natCast_zmod_val x).symm
  have hshift :
      x + ((v / 2 : ℕ) : ZMod (2 * N + v)) =
        ((x.val + v / 2 : ℕ) : ZMod (2 * N + v)) := by
    nth_rw 1 [hx]
    rw [Nat.cast_add]
  simp only [greenHShift, hshift]
  exact H_eq_one_on_Icc hv hv4 hx1 hx2

/-- Window mass: if `f` is supported on `{1,…,N}` and `∑ f = N`, then
`∑ f(x) H(x + v/2) = N`. -/
theorem sum_f_mul_H_eq_N {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) {f : ZMod (2 * N + v) → ℂ}
    (hf : SupportedMass N v f) :
    ∑ x : ZMod (2 * N + v), f x * greenHShift N v x = (N : ℂ) := by
  obtain ⟨_, _, hsupp, hmass⟩ := hf
  have hterm : ∀ x : ZMod (2 * N + v),
      f x * greenHShift N v x = f x := by
    intro x
    by_cases hx : f x = 0
    · simp [hx]
    · have := hsupp x hx
      rw [H_eq_one_on_support hv hv4 this.1 this.2, mul_one]
  simp_rw [hterm]
  exact hmass

/-! ## Polarised Parseval, equation (19) -/

/-- Polarised Parseval matching Green §2 / equation (19). -/
theorem polarised_parseval_fhat {M : ℕ} [NeZero M]
    (f g : ZMod M → ℂ) :
    ∑ r : ZMod M,
        Green241Fourier.fhat f r *
          starRingEnd ℂ (Green241Fourier.fhat g r) =
      (M : ℂ) * ∑ x : ZMod M, f x * starRingEnd ℂ (g x) :=
  parseval_polarised f g

theorem eq19_mass {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) {f : ZMod (2 * N + v) → ℂ}
    (hf : SupportedMass N v f) :
    ∑ r : ZMod (2 * N + v),
        Green241Fourier.fhat f r *
          starRingEnd ℂ (Green241Fourier.fhat (greenHShift N v) r) =
      ((2 * N + v : ℕ) : ℂ) * (N : ℂ) := by
  rw [polarised_parseval_fhat]
  congr 1
  have hstar : ∀ x, starRingEnd ℂ (greenHShift N v x) = greenHShift N v x :=
    fun x => star_of_im_zero (greenHShift_im x)
  simp_rw [hstar]
  exact sum_f_mul_H_eq_N hv hv4 hf

theorem norm_fhat_HShift {N v : ℕ} [NeZero (2 * N + v)]
    (r : ZMod (2 * N + v)) :
    ‖Green241Fourier.fhat (greenHShift N v) r‖ =
      ‖Green241Fourier.fhat (greenH N v Green241.p) r‖ :=
  norm_fhat_shift (greenH N v Green241.p) ((v / 2 : ℕ) : ZMod (2 * N + v)) r

/-- Equation (19): the `L¹` Fourier pairing is at least `M N`. -/
theorem eq19_triangle {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) {f : ZMod (2 * N + v) → ℂ}
    (hf : SupportedMass N v f) :
    ((2 * N + v : ℕ) : ℝ) * N ≤
      ∑ r : ZMod (2 * N + v),
        ‖Green241Fourier.fhat f r‖ *
          ‖Green241Fourier.fhat (greenH N v Green241.p) r‖ := by
  have hmass := eq19_mass hv hv4 hf
  have hnorm :
      ‖∑ r : ZMod (2 * N + v),
          Green241Fourier.fhat f r *
            starRingEnd ℂ (Green241Fourier.fhat (greenHShift N v) r)‖ =
        ((2 * N + v : ℕ) : ℝ) * N := by
    rw [hmass, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hle :
      ‖∑ r : ZMod (2 * N + v),
          Green241Fourier.fhat f r *
            starRingEnd ℂ (Green241Fourier.fhat (greenHShift N v) r)‖ ≤
        ∑ r : ZMod (2 * N + v),
          ‖Green241Fourier.fhat f r‖ *
            ‖Green241Fourier.fhat (greenHShift N v) r‖ := by
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum ?_
    intro r _
    rw [norm_mul, Complex.norm_conj]
  have := hle
  rw [hnorm] at this
  refine this.trans_eq ?_
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [norm_fhat_HShift]

/-! ## Fourier size of `f` -/

lemma fhat_zero {M : ℕ} [NeZero M] (f : ZMod M → ℂ) :
    Green241Fourier.fhat f 0 = ∑ x : ZMod M, f x := by
  rw [fhat_eq_zmod]
  refine Finset.sum_congr rfl ?_
  intro x _
  simp

lemma norm_fhat_le_sum_norm {M : ℕ} [NeZero M] (f : ZMod M → ℂ)
    (r : ZMod M) :
    ‖Green241Fourier.fhat f r‖ ≤ ∑ x : ZMod M, ‖f x‖ := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  rw [fhat_eq_zmod]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum ?_
  intro x _
  rw [norm_mul, norm_pow, norm_omega hM, one_pow, mul_one]

lemma sum_norm_eq_mass {N v : ℕ} [NeZero (2 * N + v)]
    {f : ZMod (2 * N + v) → ℂ} (hf : SupportedMass N v f) :
    ∑ x : ZMod (2 * N + v), ‖f x‖ = N := by
  obtain ⟨him, hre, _, hmass⟩ := hf
  have hnorm : ∀ x, ‖f x‖ = (f x).re := by
    intro x
    have : f x = ((f x).re : ℂ) := by
      apply Complex.ext <;> simp [him x]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hre x)]
    simp
  simp_rw [hnorm]
  have : ∑ x : ZMod (2 * N + v), ((f x).re : ℂ) = (N : ℂ) := by
    convert hmass
    apply Complex.ext <;> simp [him _]
  exact_mod_cast this

lemma norm_fhat_le_N {N v : ℕ} [NeZero (2 * N + v)]
    {f : ZMod (2 * N + v) → ℂ} (hf : SupportedMass N v f)
    (r : ZMod (2 * N + v)) :
    ‖Green241Fourier.fhat f r‖ ≤ N := by
  refine (norm_fhat_le_sum_norm f r).trans ?_
  rw [sum_norm_eq_mass hf]

/-! ## Lemma 9 on `Î` -/

lemma omega_pow_val_eq_one_iff {M : ℕ} [NeZero M] (r : ZMod M) :
    omega M ^ r.val = 1 ↔ r = 0 := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hprim := Complex.isPrimitiveRoot_exp M hM.ne'
  constructor
  · intro h
    have : M ∣ r.val := (hprim.pow_eq_one_iff_dvd r.val).mp h
    have : r.val = 0 := Nat.eq_zero_of_dvd_of_lt this (ZMod.val_lt r)
    exact (ZMod.val_eq_zero r).mp this
  · intro hr
    subst hr
    simp

lemma norm_omega_pow_sub_one {M k : ℕ} (hM : 0 < M) :
    ‖omega M ^ k - 1‖ = ‖(2 : ℂ) * Real.sin (π * k / M)‖ := by
  have hω : omega M ^ k =
      Complex.exp (Complex.I * ((2 * π * k / M : ℝ) : ℂ)) := by
    rw [omega_pow]
    congr 1
    push_cast
    ring
  rw [hω, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hangle : (2 * π * (k : ℝ) / M) / 2 = π * k / M := by
    field_simp [hM0]
  rw [hangle]
  have hL : ‖(2 : ℝ) * Real.sin (π * (k : ℝ) / M)‖ =
      |2 * Real.sin (π * (k : ℝ) / M)| :=
    Real.norm_eq_abs _
  have hR : ‖(2 : ℂ) * Real.sin (π * (k : ℝ) / M)‖ =
      |2 * Real.sin (π * (k : ℝ) / M)| := by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hL, hR]

lemma v_div_four_lt {N v : ℕ} (hv : 0 < v) (hv4 : 4 ∣ v) :
    v / 4 < 2 * N + v := by
  have : 4 ≤ v := Nat.le_of_dvd hv hv4
  omega

lemma fhat_greenI_eq_sum {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) (r : ZMod (2 * N + v)) :
    Green241Fourier.fhat (greenI N v) r =
      ∑ n ∈ Icc 1 (v / 4), omega (2 * N + v) ^ (r.val * n) := by
  have hlt := v_div_four_lt (N := N) hv hv4
  rw [fhat_eq_zmod]
  have hsupp : ∀ x : ZMod (2 * N + v),
      greenI N v x * omega (2 * N + v) ^ (r.val * x.val) =
        if 1 ≤ x.val ∧ x.val ≤ v / 4 then
          omega (2 * N + v) ^ (r.val * x.val) else 0 := by
    intro x
    by_cases hx : 1 ≤ x.val ∧ x.val ≤ v / 4
    · simp [greenI, hx]
    · simp [greenI, hx]
  simp_rw [hsupp]
  rw [Finset.sum_ite]
  simp only [sum_const_zero, add_zero]
  refine Finset.sum_nbij (fun x : ZMod (2 * N + v) => x.val) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    exact mem_Icc.mpr hx
  · intro x _ y _ h
    exact ZMod.val_injective _ h
  · intro n hn
    have hnI := mem_Icc.mp hn
    have hnlt : n < 2 * N + v := lt_of_le_of_lt hnI.2 hlt
    refine ⟨(n : ZMod (2 * N + v)), ?_, ZMod.val_cast_of_lt hnlt⟩
    simp [ZMod.val_cast_of_lt hnlt, hnI]
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rfl

lemma geom_sum_shift {ζ : ℂ} (u : ℕ) :
    ∑ n ∈ Icc 1 u, ζ ^ n = ζ * ∑ k ∈ range u, ζ ^ k := by
  cases u with
  | zero => simp
  | succ u =>
    have hI : Icc 1 (u + 1) = (range (u + 1)).image (fun k => k + 1) := by
      ext n
      simp only [mem_Icc, mem_image, mem_range]
      constructor
      · intro h
        refine ⟨n - 1, ?_, ?_⟩ <;> omega
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [hI, Finset.sum_image]
    · simp_rw [pow_succ, mul_comm (ζ ^ _) ζ]
      rw [Finset.mul_sum]
    · intro a _ b _ h
      exact Nat.succ_injective h

lemma norm_fhat_greenI_eq_geom {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) (r : ZMod (2 * N + v)) :
    ‖Green241Fourier.fhat (greenI N v) r‖ =
      ‖∑ k ∈ range (v / 4), omega (2 * N + v) ^ (r.val * k)‖ := by
  have hM : 0 < 2 * N + v := Nat.pos_of_ne_zero (NeZero.ne _)
  rw [fhat_greenI_eq_sum hv hv4]
  have hpow : ∀ n, omega (2 * N + v) ^ (r.val * n) =
      (omega (2 * N + v) ^ r.val) ^ n := by
    intro n; rw [← pow_mul]
  simp_rw [hpow]
  rw [geom_sum_shift, norm_mul, norm_pow, norm_omega hM, one_pow, one_mul]

lemma absFreq_cast_val {N v : ℕ} [NeZero (2 * N + v)] (hv4 : 4 ∣ v)
    (r : ZMod (2 * N + v)) :
    ((absFreq r : ℕ) : ZMod (2 * N + v)).val = absFreq r := by
  apply ZMod.val_cast_of_lt
  have := absFreq_le_halfMod (N := N) hv4 r
  have hL : halfMod N v < 2 * N + v := by
    have := two_mul_halfMod (N := N) hv4
    have hpos : 0 < halfMod N v := halfMod_pos (N := N) hv4
    omega
  exact lt_of_le_of_lt this hL

lemma omega_pow_absFreq_ne_one {N v : ℕ} [NeZero (2 * N + v)]
    (hv4 : 4 ∣ v) {r : ZMod (2 * N + v)} (hr : r ≠ 0) :
    omega (2 * N + v) ^ absFreq r ≠ 1 := by
  intro h
  have hval := absFreq_cast_val (N := N) hv4 r
  have : omega (2 * N + v) ^ ((absFreq r : ZMod (2 * N + v)).val) = 1 := by
    rwa [hval]
  have hz : (absFreq r : ZMod (2 * N + v)) = 0 :=
    (omega_pow_val_eq_one_iff _).mp this
  have hval0 : (absFreq r : ZMod (2 * N + v)).val = 0 := by simp [hz]
  have hs : 0 < absFreq r := absFreq_pos hr
  exact (Nat.pos_iff_ne_zero.mp hs) (hval ▸ hval0)

lemma norm_fhat_greenI_eq_absFreq {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) (r : ZMod (2 * N + v)) :
    ‖Green241Fourier.fhat (greenI N v) r‖ =
      ‖∑ k ∈ range (v / 4),
          omega (2 * N + v) ^ (absFreq r * k)‖ := by
  have hM : 0 < 2 * N + v := Nat.pos_of_ne_zero (NeZero.ne _)
  rw [norm_fhat_greenI_eq_geom hv hv4]
  by_cases hle : r.val ≤ (2 * N + v) - r.val
  · simp [absFreq, min_eq_left hle]
  · have hge : (2 * N + v) - r.val ≤ r.val := le_of_not_ge hle
    have habs : absFreq r = (2 * N + v) - r.val := min_eq_right hge
    have hsle : absFreq r ≤ 2 * N + v := by rw [habs]; exact Nat.sub_le _ _
    have hcomp : ∀ k, omega (2 * N + v) ^ (r.val * k) =
        starRingEnd ℂ (omega (2 * N + v) ^ (absFreq r * k)) := by
      intro k
      have : r.val = (2 * N + v) - absFreq r := by
        rw [habs, Nat.sub_sub_self (ZMod.val_lt r).le]
      rw [this, omega_pow_complement hM hsle]
    simp_rw [hcomp]
    rw [← map_sum, Complex.norm_conj]

lemma absFreq_real_le_half {N v : ℕ} [NeZero (2 * N + v)] (hv4 : 4 ∣ v)
    (r : ZMod (2 * N + v)) :
    (absFreq r : ℝ) ≤ ((2 * N + v : ℕ) : ℝ) / 2 := by
  have := absFreq_le_halfMod (N := N) hv4 r
  have hhalf : (halfMod N v : ℝ) = ((2 * N + v : ℕ) : ℝ) / 2 := by
    have := two_mul_halfMod (N := N) hv4
    have : (2 * halfMod N v : ℝ) = (2 * N + v : ℕ) := by exact_mod_cast this
    linarith
  exact (Nat.cast_le.mpr this).trans_eq hhalf

lemma norm_omega_absFreq_sub_one {N v : ℕ} [NeZero (2 * N + v)]
    (hv4 : 4 ∣ v) (r : ZMod (2 * N + v)) :
    ‖omega (2 * N + v) ^ absFreq r - 1‖ =
      2 * Real.sin (π * absFreq r / ((2 * N + v : ℕ) : ℝ)) := by
  have hM : 0 < 2 * N + v := Nat.pos_of_ne_zero (NeZero.ne _)
  rw [norm_omega_pow_sub_one hM]
  have hsinpos : 0 ≤ Real.sin (π * absFreq r / ((2 * N + v : ℕ) : ℝ)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · have hle : (absFreq r : ℝ) ≤ ((2 * N + v : ℕ) : ℝ) := by
        have := absFreq_real_le_half (N := N) hv4 r
        have : (0 : ℝ) ≤ ((2 * N + v : ℕ) : ℝ) / 2 := by positivity
        linarith
      have hM0 : (0 : ℝ) < ((2 * N + v : ℕ) : ℝ) := by exact_mod_cast hM
      rw [div_le_iff₀ hM0]
      nlinarith [Real.pi_pos, hle]
  rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hsinpos]
  norm_num

/-- Lemma 9 instantiated on Green's interval `I`. -/
theorem lemma9_greenI {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) {r : ZMod (2 * N + v)} (hr : r ≠ 0) :
    ‖Green241Fourier.fhat (greenI N v) r‖ ≤
      ((2 * N + v : ℕ) : ℝ) / (2 * absFreq r) := by
  have hM : 0 < 2 * N + v := Nat.pos_of_ne_zero (NeZero.ne _)
  have hs : 0 < absFreq r := absFreq_pos hr
  have hsM := absFreq_real_le_half (N := N) hv4 r
  rw [norm_fhat_greenI_eq_absFreq hv hv4]
  have hζ1 : ‖omega (2 * N + v) ^ absFreq r‖ = 1 := by
    rw [norm_pow, norm_omega hM, one_pow]
  have hζ := omega_pow_absFreq_ne_one (N := N) hv4 hr
  have hsin := norm_omega_absFreq_sub_one (N := N) hv4 r
  have hsum :
      ∑ k ∈ range (v / 4), omega (2 * N + v) ^ (absFreq r * k) =
        ∑ k ∈ range (v / 4), (omega (2 * N + v) ^ absFreq r) ^ k := by
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [pow_mul]
  rw [hsum]
  have hMℝ : (0 : ℝ) < ((2 * N + v : ℕ) : ℝ) := by exact_mod_cast hM
  have hsℝ : (0 : ℝ) < (absFreq r : ℝ) := by exact_mod_cast hs
  exact Green241Fourier.lemma9_of_sin hζ1 hζ (v / 4) hMℝ hsℝ hsM hsin

/-! ## Equation (21): the zero-frequency mass of `H` -/

lemma greenG_range {N v n : ℕ} [NeZero (2 * N + v)] (_hv4 : 4 ∣ v)
    (hn : n < 2 * N + v) :
    greenG N v Green241.p (n : ZMod (2 * N + v)) =
      if n < halfMod N v then 1
      else (1 - Green241.p ((n : ℝ) / halfMod N v - 1) : ℂ) := by
  have hval : ((n : ZMod (2 * N + v))).val = n := ZMod.val_cast_of_lt hn
  simp [greenG, hval]

lemma sum_greenG {N v : ℕ} [NeZero (2 * N + v)] (hv4 : 4 ∣ v) :
    ∑ x : ZMod (2 * N + v), greenG N v Green241.p x =
      (2 * halfMod N v : ℂ) -
        ∑ y ∈ range (halfMod N v),
          (Green241.p ((y : ℝ) / halfMod N v) : ℂ) := by
  have hM : 2 * halfMod N v = 2 * N + v := two_mul_halfMod hv4
  have hL : 0 < halfMod N v := halfMod_pos (N := N) hv4
  rw [sum_zmod_eq_range]
  have hsplit :
      ∑ n ∈ range (2 * N + v), greenG N v Green241.p n =
        ∑ n ∈ range (halfMod N v), greenG N v Green241.p n +
          ∑ y ∈ range (halfMod N v),
            greenG N v Green241.p (y + halfMod N v) := by
    have hMrange : range (2 * N + v) =
        range (halfMod N v) ∪
          (range (halfMod N v)).image (fun y => y + halfMod N v) := by
      ext n
      simp only [mem_range, mem_union, mem_image]
      constructor
      · intro hn
        by_cases h : n < halfMod N v
        · exact Or.inl h
        · refine Or.inr ⟨n - halfMod N v, ?_, ?_⟩
          · omega
          · omega
      · rintro (h | ⟨y, hy, rfl⟩)
        · omega
        · omega
    have hdisj : Disjoint (range (halfMod N v))
        ((range (halfMod N v)).image (fun y => y + halfMod N v)) := by
      refine disjoint_left.mpr ?_
      intro n hn hn'
      simp only [mem_range] at hn
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hn'
      omega
    rw [hMrange, sum_union hdisj]
    have hinj : ∀ a ∈ range (halfMod N v), ∀ b ∈ range (halfMod N v),
        a + halfMod N v = b + halfMod N v → a = b := by
      intro a _ b _ h
      exact Nat.add_right_cancel h
    rw [sum_image hinj]
    congr 1
    refine sum_congr rfl ?_
    intro y _
    simp [Nat.cast_add]
  rw [hsplit]
  have hleft :
      ∑ n ∈ range (halfMod N v), greenG N v Green241.p n =
        (halfMod N v : ℂ) := by
    have : ∀ n ∈ range (halfMod N v),
        greenG N v Green241.p n = 1 := by
      intro n hn
      have hnL : n < halfMod N v := mem_range.mp hn
      have hnM : n < 2 * N + v := by omega
      rw [greenG_range hv4 hnM, ite_eq_left hnL]
    rw [sum_congr rfl this, sum_const, card_range, nsmul_one]
  have hright :
      ∑ y ∈ range (halfMod N v),
          greenG N v Green241.p (y + halfMod N v) =
        ∑ y ∈ range (halfMod N v),
          (1 - Green241.p ((y : ℝ) / halfMod N v) : ℂ) := by
    refine sum_congr rfl ?_
    intro y hy
    have hyL : y < halfMod N v := mem_range.mp hy
    have hnM : y + halfMod N v < 2 * N + v := by omega
    have hnot : ¬ y + halfMod N v < halfMod N v := by omega
    have hcast : (↑y + ↑(halfMod N v) : ZMod (2 * N + v)) =
        ↑(y + halfMod N v) := by
      simp [Nat.cast_add]
    rw [hcast, greenG_range hv4 hnM, ite_eq_right hnot]
    have hL0 : (halfMod N v : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    have : ((y + halfMod N v : ℕ) : ℝ) / halfMod N v - 1 =
        (y : ℝ) / halfMod N v := by
      push_cast
      field_simp [hL0]
      ring
    rw [this]
  rw [hleft, hright]
  have hsum1 :
      ∑ y ∈ range (halfMod N v),
          (1 - Green241.p ((y : ℝ) / halfMod N v) : ℂ) =
        (halfMod N v : ℂ) -
          ∑ y ∈ range (halfMod N v),
            (Green241.p ((y : ℝ) / halfMod N v) : ℂ) := by
    simp [sum_sub_distrib, sum_const, card_range]
  rw [hsum1]
  ring

lemma sum_greenH_eq_sum_greenG {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) :
    ∑ x : ZMod (2 * N + v), greenH N v Green241.p x =
      ∑ x : ZMod (2 * N + v), greenG N v Green241.p x := by
  have hfun : greenH N v Green241.p =
      fun x => ((4 / v : ℝ) : ℂ) ^ 2 *
        conv (greenG N v Green241.p)
          (conv (greenI N v) (greenI N v)) x :=
    rfl
  simp_rw [hfun]
  rw [← mul_sum, sum_conv, sum_conv, sum_greenI hv hv4]
  have hv4le : 4 ≤ v := Nat.le_of_dvd hv hv4
  have hdiv : ((v / 4 : ℕ) : ℂ) = (v : ℂ) / 4 := by
    have h : ((v / 4 : ℕ) : ℝ) = (v : ℝ) / 4 :=
      Nat.cast_div hv4 (by norm_num)
    rw [show ((v / 4 : ℕ) : ℂ) = (((v / 4 : ℕ) : ℝ) : ℂ) by simp, h]
    push_cast
    rfl
  rw [hdiv]
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hscale : ((4 / v : ℝ) : ℂ) ^ 2 * ((v : ℂ) / 4) ^ 2 = 1 := by
    have : ((4 / v : ℝ) ^ 2 * ((v : ℝ) / 4) ^ 2 : ℝ) = 1 := by
      field_simp [hvR]
    exact_mod_cast this
  calc ((4 / v : ℝ) : ℂ) ^ 2 *
          ((∑ x, greenG N v Green241.p x) *
            (((v : ℂ) / 4) * ((v : ℂ) / 4)))
      = (((4 / v : ℝ) : ℂ) ^ 2 * ((v : ℂ) / 4) ^ 2) *
          ∑ x, greenG N v Green241.p x := by ring
    _ = ∑ x, greenG N v Green241.p x := by rw [hscale, one_mul]

lemma abs_sum_greenG_le {N v : ℕ} [NeZero (2 * N + v)] (hv4 : 4 ∣ v) :
    ‖∑ x : ZMod (2 * N + v), greenG N v Green241.p x‖ ≤ 20 := by
  have hL : 0 < halfMod N v := halfMod_pos (N := N) hv4
  have hLℝ : (0 : ℝ) < halfMod N v := by exact_mod_cast hL
  have hlip := Green241Fourier.lemma7_lipschitz (r := Green241.p) (K := 20)
    (by norm_num) continuous_p
    (fun x hx y hy => p_lipschitz hx hy) hL
  rw [Green241.integral_p] at hlip
  have hsum := sum_greenG (N := N) hv4
  have hre :
      (∑ x : ZMod (2 * N + v), greenG N v Green241.p x) =
        ((2 * halfMod N v : ℝ) -
          ∑ y ∈ range (halfMod N v),
            Green241.p ((y : ℝ) / halfMod N v) : ℝ) := by
    rw [hsum]
    push_cast
    rfl
  rw [hre, Complex.norm_real, Real.norm_eq_abs]
  have hmul :
      |(2 : ℝ) - (1 / halfMod N v) *
          ∑ y ∈ range (halfMod N v),
            Green241.p ((y : ℝ) / halfMod N v)| ≤ 20 / halfMod N v :=
    hlip
  have habs :
      |(2 * halfMod N v : ℝ) -
          ∑ y ∈ range (halfMod N v),
            Green241.p ((y : ℝ) / halfMod N v)| =
        (halfMod N v : ℝ) *
          |(2 : ℝ) - (1 / halfMod N v) *
            ∑ y ∈ range (halfMod N v),
              Green241.p ((y : ℝ) / halfMod N v)| := by
    have : (2 * halfMod N v : ℝ) -
        ∑ y ∈ range (halfMod N v),
          Green241.p ((y : ℝ) / halfMod N v) =
      (halfMod N v : ℝ) *
        ((2 : ℝ) - (1 / halfMod N v) *
          ∑ y ∈ range (halfMod N v),
            Green241.p ((y : ℝ) / halfMod N v)) := by
      field_simp [hLℝ.ne']
    rw [this, abs_mul, abs_of_pos hLℝ]
  rw [habs]
  have := mul_le_mul_of_nonneg_left hmul hLℝ.le
  have hcancel : (halfMod N v : ℝ) * (20 / halfMod N v) = 20 := by
    field_simp [hLℝ.ne']
  linarith

/-- Green (21): `|Ĥ(0)| ≤ 20` for the landed smoother and Green's `p`. -/
theorem fhat_greenH_zero_le {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) :
    ‖Green241Fourier.fhat (greenH N v Green241.p) 0‖ ≤ 20 := by
  rw [fhat_zero, sum_greenH_eq_sum_greenG hv hv4]
  exact abs_sum_greenG_le hv4

/-! ## Lemma 8 for Green's `p`, and the trivial `|Ĝ|` bound -/

lemma p_lipschitz_Icc :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |Green241.p x - Green241.p y| ≤ 20 * |x - y| :=
  fun _ hx _ hy => p_lipschitz hx hy

lemma p_bound_Icc :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, |Green241.p x| ≤ 5 / 2 :=
  fun _ hx => p_abs_le hx

/-- Lemma 8 instantiated on Green's test function. -/
theorem lemma8_green {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) {r : ZMod (2 * N + v)} (hr : r ≠ 0) :
    ‖Green241Fourier.fhat (greenH N v Green241.p) r‖ ≤
        ‖Green241Fourier.fhat (greenG N v Green241.p) r‖ ∧
      ‖Green241Fourier.fhat (greenG N v Green241.p) r‖ ≤
        (N + v : ℝ) * ‖Green241.ptilde (absFreq r)‖ +
          (40 + 5 * π) * absFreq r := by
  have h := lemma8_discretization (N := N) hv hv4 p_zero continuous_p
    (Kp := 20) (Mp := 5 / 2) (by norm_num) (by norm_num)
    p_lipschitz_Icc p_bound_Icc hr
  have hC : (2 * (20 : ℝ) + 2 * π * (5 / 2)) = 40 + 5 * π := by ring
  constructor
  · exact h.1
  · simpa [ptildeOf_green, hC] using h.2

lemma greenG_norm_le {N v : ℕ} [NeZero (2 * N + v)] (hv4 : 4 ∣ v)
    (x : ZMod (2 * N + v)) :
    ‖greenG N v Green241.p x‖ ≤ 7 / 2 := by
  have hL : 0 < halfMod N v := halfMod_pos (N := N) hv4
  by_cases hx : x.val < halfMod N v
  · simp [greenG, hx]
    norm_num
  · have hxL : halfMod N v ≤ x.val := le_of_not_gt hx
    have hxM : x.val < 2 * N + v := ZMod.val_lt x
    have hML : 2 * halfMod N v = 2 * N + v := two_mul_halfMod hv4
    have hy : (x.val : ℝ) / halfMod N v - 1 ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · have : (halfMod N v : ℝ) ≤ x.val := by exact_mod_cast hxL
        have hL0 : (0 : ℝ) < halfMod N v := by exact_mod_cast hL
        rw [sub_nonneg, le_div_iff₀ hL0]
        linarith
      · have : (x.val : ℝ) < 2 * halfMod N v := by
          exact_mod_cast (by omega : x.val < 2 * halfMod N v)
        have hL0 : (0 : ℝ) < halfMod N v := by exact_mod_cast hL
        rw [sub_le_iff_le_add, div_le_iff₀ hL0]
        linarith
    have hp := p_abs_le hy
    have hG : greenG N v Green241.p x =
        (1 - Green241.p ((x.val : ℝ) / halfMod N v - 1) : ℂ) := by
      simp [greenG, hx]
    rw [hG]
    have : ‖(1 : ℂ) - Green241.p ((x.val : ℝ) / halfMod N v - 1)‖ ≤
        1 + |Green241.p ((x.val : ℝ) / halfMod N v - 1)| := by
      refine (norm_sub_le _ _).trans ?_
      simp [Complex.norm_real, Real.norm_eq_abs]
    linarith

/-- Trivial `|Ĝ(r)| ≤ (7/2) M`, used for Green (22). -/
theorem norm_fhat_greenG_le {N v : ℕ} [NeZero (2 * N + v)]
    (hv4 : 4 ∣ v) (r : ZMod (2 * N + v)) :
    ‖Green241Fourier.fhat (greenG N v Green241.p) r‖ ≤
      (7 / 2) * (2 * N + v : ℕ) := by
  refine (norm_fhat_le_sum_norm _ _).trans ?_
  have hterm : ∀ x : ZMod (2 * N + v),
      ‖greenG N v Green241.p x‖ ≤ 7 / 2 :=
    greenG_norm_le hv4
  have := Finset.sum_le_sum fun x (_ : x ∈ univ) => hterm x
  refine this.trans ?_
  simp [sum_const, card_univ, ZMod.card]
  ring_nf
  exact le_rfl

/-! ## Lemma 10 with an explicit constant -/

lemma norm_fhat_greenH_eq {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (r : ZMod (2 * N + v)) :
    ‖Green241Fourier.fhat (greenH N v Green241.p) r‖ =
      (4 / v) ^ 2 *
        ‖Green241Fourier.fhat (greenG N v Green241.p) r‖ *
        ‖Green241Fourier.fhat (greenI N v) r‖ ^ 2 := by
  rw [fhat_greenH, norm_mul, norm_mul, norm_mul]
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hscale : ‖((4 / v : ℝ) : ℂ) ^ 2‖ = (4 / v) ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    positivity
  rw [hscale]
  ring

/-- Explicit Lemma 10: `|Ĥ(r)| ≤ 14 M³ / (v² |r|²)` for `r ≠ 0`. -/
theorem lemma10_greenH {N v : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) {r : ZMod (2 * N + v)} (hr : r ≠ 0) :
    ‖Green241Fourier.fhat (greenH N v Green241.p) r‖ ≤
      14 * ((2 * N + v : ℕ) : ℝ) ^ 3 /
        ((v : ℝ) ^ 2 * (absFreq r : ℝ) ^ 2) := by
  have hs : 0 < absFreq r := absFreq_pos hr
  have hI := lemma9_greenI hv hv4 hr
  have hG := norm_fhat_greenG_le (N := N) hv4 r
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hsR : (0 : ℝ) < absFreq r := by exact_mod_cast hs
  have hM0 : (0 : ℝ) ≤ ((2 * N + v : ℕ) : ℝ) := by positivity
  rw [norm_fhat_greenH_eq hv]
  have hI2 :
      ‖Green241Fourier.fhat (greenI N v) r‖ ^ 2 ≤
        (((2 * N + v : ℕ) : ℝ) / (2 * absFreq r)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hI 2
  have hG0 : 0 ≤ ‖Green241Fourier.fhat (greenG N v Green241.p) r‖ :=
    norm_nonneg _
  calc (4 / v) ^ 2 *
          ‖Green241Fourier.fhat (greenG N v Green241.p) r‖ *
          ‖Green241Fourier.fhat (greenI N v) r‖ ^ 2
      ≤ (4 / v) ^ 2 * ((7 / 2) * (2 * N + v : ℕ)) *
          (((2 * N + v : ℕ) : ℝ) / (2 * absFreq r)) ^ 2 := by
        gcongr
    _ = 14 * ((2 * N + v : ℕ) : ℝ) ^ 3 /
          ((v : ℝ) ^ 2 * (absFreq r : ℝ) ^ 2) := by
        field_simp [hvR.ne', hsR.ne']
        ring

/-! ## Frequency fibres and the high-frequency tail -/

lemma absFreq_neg {M : ℕ} [NeZero M] (r : ZMod M) :
    absFreq (-r) = absFreq r := by
  unfold absFreq
  by_cases hr : r = 0
  · simp [hr]
  · have hval : (-r).val = M - r.val := by
      rw [ZMod.neg_val, ite_eq_right hr]
    have hlt : r.val < M := ZMod.val_lt r
    rw [hval]
    have : M - (M - r.val) = r.val := Nat.sub_sub_self (Nat.le_of_lt hlt)
    rw [this, min_comm]

lemma fhat_neg_of_real {M : ℕ} [NeZero M] {f : ZMod M → ℂ}
    (hf : ∀ x, (f x).im = 0) (r : ZMod M) :
    Green241Fourier.fhat f (-r) =
      starRingEnd ℂ (Green241Fourier.fhat f r) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  rw [fhat_eq_zmod, fhat_eq_zmod, map_sum]
  refine sum_congr rfl ?_
  intro x _
  have hfx : starRingEnd ℂ (f x) = f x := star_of_im_zero (hf x)
  rw [map_mul, hfx]
  congr 1
  have hω : starRingEnd ℂ (omega M ^ (r.val * x.val)) =
      omega M ^ ((M - r.val) * x.val) := by
    have hs : r.val ≤ M := Nat.le_of_lt (ZMod.val_lt r)
    exact (omega_pow_complement hM hs x.val).symm
  by_cases hr : r = 0
  · subst hr
    simp
  · have hneg : (-r).val = M - r.val := by
      rw [ZMod.neg_val, ite_eq_right hr]
    rw [hneg, hω]

lemma norm_fhat_neg_of_real {M : ℕ} [NeZero M] {f : ZMod M → ℂ}
    (hf : ∀ x, (f x).im = 0) (r : ZMod M) :
    ‖Green241Fourier.fhat f (-r)‖ = ‖Green241Fourier.fhat f r‖ := by
  rw [fhat_neg_of_real hf, Complex.norm_conj]

def freqLE (N v X : ℕ) [NeZero (2 * N + v)] : Finset (ZMod (2 * N + v)) :=
  univ.filter fun r => r ≠ 0 ∧ absFreq r ≤ X

def freqGT (N v X : ℕ) [NeZero (2 * N + v)] : Finset (ZMod (2 * N + v)) :=
  univ.filter fun r => X < absFreq r

lemma freq_partition {N v X : ℕ} [NeZero (2 * N + v)]
    {α : Type*} [AddCommMonoid α] (g : ZMod (2 * N + v) → α) :
    ∑ r : ZMod (2 * N + v), g r =
      g 0 + ∑ r ∈ freqLE N v X, g r + ∑ r ∈ freqGT N v X, g r := by
  have hdisjLE : Disjoint ({0} : Finset (ZMod (2 * N + v))) (freqLE N v X) := by
    refine disjoint_left.mpr ?_
    intro r hr hr'
    simp only [mem_singleton] at hr
    simp [freqLE, hr] at hr'
  have hdisjGT :
      Disjoint (({0} : Finset _) ∪ freqLE N v X) (freqGT N v X) := by
    refine disjoint_left.mpr ?_
    intro r hr hr'
    simp only [freqGT, mem_filter, mem_univ, true_and] at hr'
    simp only [mem_union, mem_singleton, freqLE, mem_filter, mem_univ,
      true_and] at hr
    rcases hr with h0 | ⟨_, hle⟩
    · subst h0
      simp [absFreq] at hr'
    · omega
  have hcover :
      ({0} : Finset (ZMod (2 * N + v))) ∪ freqLE N v X ∪ freqGT N v X =
        univ := by
    ext r
    simp only [mem_union, mem_singleton, freqLE, freqGT, mem_filter, mem_univ,
      true_and]
    by_cases h0 : r = 0
    · simp [h0]
    · by_cases hle : absFreq r ≤ X
      · simp [h0, hle]
      · have : X < absFreq r := Nat.lt_of_not_ge hle
        simp [h0, hle, this]
  have hsum :=
    sum_union (s₁ := ({0} : Finset (ZMod (2 * N + v))) ∪ freqLE N v X)
      (s₂ := freqGT N v X) hdisjGT (f := g)
  rw [← hcover, hsum, sum_union hdisjLE, sum_singleton]

lemma two_mul_X_lt_half {N v X : ℕ} (hv4 : 4 ∣ v) (hX : 2 * X < 2 * N + v) :
    X < halfMod N v := by
  have := two_mul_halfMod (N := N) hv4
  omega

lemma card_freq_abs {N v k : ℕ} [NeZero (2 * N + v)] (hv4 : 4 ∣ v)
    (hk : 1 ≤ k) (hkL : k < halfMod N v) :
    ((univ : Finset (ZMod (2 * N + v))).filter fun r => absFreq r = k).card =
      2 := by
  have hM : 2 * halfMod N v = 2 * N + v := two_mul_halfMod hv4
  have hkM : k < 2 * N + v := by omega
  have hMk : 2 * N + v - k < 2 * N + v := Nat.sub_lt (by omega) (by omega)
  have hne : (k : ZMod (2 * N + v)) ≠ ((2 * N + v - k : ℕ) : ZMod _) := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_cast_of_lt hkM, ZMod.val_cast_of_lt hMk] at this
    omega
  have hset :
      ((univ : Finset (ZMod (2 * N + v))).filter fun r => absFreq r = k) =
        { (k : ZMod (2 * N + v)), ((2 * N + v - k : ℕ) : ZMod _) } := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hr
      unfold absFreq at hr
      by_cases hle : r.val ≤ (2 * N + v) - r.val
      · have : r.val = k := by
          rw [min_eq_left hle] at hr; exact hr
        left
        rw [← this, ZMod.natCast_zmod_val]
      · have hge : (2 * N + v) - r.val ≤ r.val := le_of_not_ge hle
        have : (2 * N + v) - r.val = k := by
          rw [min_eq_right hge] at hr; exact hr
        right
        have : r.val = 2 * N + v - k := by omega
        rw [← this, ZMod.natCast_zmod_val]
    · rintro (rfl | rfl)
      · have hval : ((k : ℕ) : ZMod (2 * N + v)).val = k :=
          ZMod.val_cast_of_lt hkM
        have hle : k ≤ (2 * N + v) - k := by omega
        simp [absFreq, hval, min_eq_left hle]
      · have hval : ((2 * N + v - k : ℕ) : ZMod (2 * N + v)).val =
            2 * N + v - k := ZMod.val_cast_of_lt hMk
        have hsub : (2 * N + v) - (2 * N + v - k) = k :=
          Nat.sub_sub_self (by omega)
        have hle : ¬ (2 * N + v - k) ≤ k := by omega
        simp [absFreq, hval, hsub, min_eq_right (le_of_not_ge hle)]
  rw [hset, card_pair hne]

lemma sum_inv_sq_absFreq_tail {N v X : ℕ} [NeZero (2 * N + v)]
    (hv4 : 4 ∣ v) (hX : 0 < X) (hX2 : 2 * X < 2 * N + v) :
    ∑ r ∈ freqGT N v X, (1 : ℝ) / (absFreq r : ℝ) ^ 2 ≤ 2 / X := by
  have hL : halfMod N v = N + v / 2 := rfl
  have hXL : X < halfMod N v := two_mul_X_lt_half hv4 hX2
  have hmaps : ∀ r ∈ freqGT N v X, absFreq r ∈ Ioc X (halfMod N v) := by
    intro r hr
    simp only [freqGT, mem_filter, mem_univ, true_and] at hr
    exact mem_Ioc.mpr ⟨hr, absFreq_le_halfMod hv4 r⟩
  have hfiber :=
    sum_fiberwise_of_maps_to (s := freqGT N v X) (t := Ioc X (halfMod N v))
      (g := absFreq) hmaps (fun r => (1 : ℝ) / (absFreq r : ℝ) ^ 2)
  rw [← hfiber]
  have hterm : ∀ k ∈ Ioc X (halfMod N v),
      ∑ r ∈ freqGT N v X with absFreq r = k,
          (1 : ℝ) / (absFreq r : ℝ) ^ 2 ≤
        2 / (k : ℝ) ^ 2 := by
    intro k hk
    have hk1 : 1 ≤ k := by
      have := (mem_Ioc.mp hk).1
      omega
    have hconst :
        ∑ r ∈ freqGT N v X with absFreq r = k,
            (1 : ℝ) / (absFreq r : ℝ) ^ 2 =
          ((freqGT N v X).filter fun r => absFreq r = k).card *
            ((1 : ℝ) / (k : ℝ) ^ 2) := by
      have hrew :
          ∑ r ∈ freqGT N v X with absFreq r = k,
              (1 : ℝ) / (absFreq r : ℝ) ^ 2 =
            ∑ r ∈ freqGT N v X with absFreq r = k,
              (1 : ℝ) / (k : ℝ) ^ 2 := by
        refine sum_congr rfl ?_
        intro r hr
        simp only [mem_filter] at hr
        simp [hr.2]
      rw [hrew, sum_const, nsmul_eq_mul]
    rw [hconst]
    have hcard :
        ((freqGT N v X).filter fun r => absFreq r = k).card ≤ 2 := by
      by_cases hkL : k < halfMod N v
      · have hsub :
            (freqGT N v X).filter (fun r => absFreq r = k) ⊆
              univ.filter fun r => absFreq r = k := by
          intro r hr
          simp only [mem_filter, mem_univ, true_and] at hr ⊢
          exact hr.2
        exact (card_le_card hsub).trans_eq (card_freq_abs hv4 hk1 hkL)
      · have hkEq : k = halfMod N v := by
          have := (mem_Ioc.mp hk).2
          omega
        have hsub :
            ((freqGT N v X).filter fun r => absFreq r = k).card ≤ 1 := by
          refine card_le_one.mpr ?_
          intro a ha b hb
          simp only [mem_filter, freqGT, mem_univ, true_and] at ha hb
          have haL : absFreq a = halfMod N v := hkEq ▸ ha.2
          have hbL : absFreq b = halfMod N v := hkEq ▸ hb.2
          have hhalf : ∀ r : ZMod (2 * N + v),
              absFreq r = halfMod N v →
                r.val = halfMod N v := by
            intro r hr
            have hM : 2 * halfMod N v = 2 * N + v := two_mul_halfMod hv4
            unfold absFreq at hr
            have hlt : r.val < 2 * N + v := ZMod.val_lt r
            by_cases hle : r.val ≤ (2 * N + v) - r.val
            · rw [min_eq_left hle] at hr; omega
            · have hge := le_of_not_ge hle
              rw [min_eq_right hge] at hr; omega
          have := hhalf a haL
          have := hhalf b hbL
          exact ZMod.val_injective _ (by omega)
        exact hsub.trans (by decide)
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hcardℝ :
        (((freqGT N v X).filter fun r => absFreq r = k).card : ℝ) ≤ 2 := by
      exact_mod_cast hcard
    have hpos : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right hcardℝ hpos
    convert this using 1
    ring
  refine (sum_le_sum hterm).trans ?_
  have htail := Green241Fourier.tail_inv_sq_le hX (le_of_lt hXL)
  have : ∑ k ∈ Ioc X (halfMod N v), (2 : ℝ) / (k : ℝ) ^ 2 =
      2 * ∑ k ∈ Ioc X (halfMod N v), (1 : ℝ) / (k : ℝ) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro k _
    ring
  rw [this]
  have hXℝ : (0 : ℝ) < X := by exact_mod_cast hX
  have := mul_le_mul_of_nonneg_left htail (by norm_num : (0 : ℝ) ≤ 2)
  have hdiv : (2 : ℝ) * (1 / X) = 2 / X := by ring
  linarith

/-- High-frequency tail: `Σ_{|r|>X} |f̂| |Ĥ| ≤ 28 N M³ /(v² X)`. -/
theorem tail_bound {N v X : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) (hX : 0 < X) (hX2 : 2 * X < 2 * N + v)
    {f : ZMod (2 * N + v) → ℂ} (hf : SupportedMass N v f) :
    ∑ r ∈ freqGT N v X,
        ‖Green241Fourier.fhat f r‖ *
          ‖Green241Fourier.fhat (greenH N v Green241.p) r‖ ≤
      28 * N * ((2 * N + v : ℕ) : ℝ) ^ 3 / ((v : ℝ) ^ 2 * X) := by
  have hterm : ∀ r ∈ freqGT N v X,
      ‖Green241Fourier.fhat f r‖ *
          ‖Green241Fourier.fhat (greenH N v Green241.p) r‖ ≤
        (14 * N * ((2 * N + v : ℕ) : ℝ) ^ 3 / (v : ℝ) ^ 2) *
          ((1 : ℝ) / (absFreq r : ℝ) ^ 2) := by
    intro r hr
    simp only [freqGT, mem_filter, mem_univ, true_and] at hr
    have hr0 : r ≠ 0 := by
      intro h; subst h
      simp [absFreq] at hr
    have hfN := norm_fhat_le_N hf r
    have hH := lemma10_greenH hv hv4 hr0
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have hs : 0 < absFreq r := absFreq_pos hr0
    have hsR : (0 : ℝ) < absFreq r := by exact_mod_cast hs
    have hvR : (0 : ℝ) < v := by exact_mod_cast hv
    calc ‖Green241Fourier.fhat f r‖ *
            ‖Green241Fourier.fhat (greenH N v Green241.p) r‖
        ≤ N * (14 * ((2 * N + v : ℕ) : ℝ) ^ 3 /
            ((v : ℝ) ^ 2 * (absFreq r : ℝ) ^ 2)) :=
          mul_le_mul hfN hH (norm_nonneg _) hN0
      _ = (14 * N * ((2 * N + v : ℕ) : ℝ) ^ 3 / (v : ℝ) ^ 2) *
            ((1 : ℝ) / (absFreq r : ℝ) ^ 2) := by
          field_simp [hvR.ne', hsR.ne']
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  have htail := sum_inv_sq_absFreq_tail (N := N) hv4 hX hX2
  have hK : 0 ≤ 14 * N * ((2 * N + v : ℕ) : ℝ) ^ 3 / (v : ℝ) ^ 2 := by
    positivity
  have hmul := mul_le_mul_of_nonneg_left htail hK
  have hXℝ : (0 : ℝ) < X := by exact_mod_cast hX
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  refine hmul.trans_eq ?_
  field_simp [hvR.ne', hXℝ.ne']
  ring

/-! ## Low-frequency comparison, equations (23)–(24) -/

lemma fhat_zero_eq_mass {N v : ℕ} [NeZero (2 * N + v)]
    {f : ZMod (2 * N + v) → ℂ} (hf : SupportedMass N v f) :
    Green241Fourier.fhat f 0 = (N : ℂ) := by
  rw [fhat_zero]
  exact hf.2.2.2

lemma low_pairing_lower {N v X : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) (hX : 0 < X) (hX2 : 2 * X < 2 * N + v)
    {f : ZMod (2 * N + v) → ℂ} (hf : SupportedMass N v f) :
    ((2 * N + v : ℕ) : ℝ) * N - 20 * N -
        28 * N * ((2 * N + v : ℕ) : ℝ) ^ 3 / ((v : ℝ) ^ 2 * X) ≤
      ∑ r ∈ freqLE N v X,
        ‖Green241Fourier.fhat f r‖ *
          ‖Green241Fourier.fhat (greenH N v Green241.p) r‖ := by
  have h19 := eq19_triangle hv hv4 hf
  have hpart :=
    freq_partition (N := N) (v := v) (X := X)
      (fun r =>
        ‖Green241Fourier.fhat f r‖ *
          ‖Green241Fourier.fhat (greenH N v Green241.p) r‖)
  have h0 :
      ‖Green241Fourier.fhat f 0‖ *
          ‖Green241Fourier.fhat (greenH N v Green241.p) 0‖ ≤
        20 * N := by
    have hf0 : ‖Green241Fourier.fhat f 0‖ = N := by
      rw [fhat_zero_eq_mass hf, Complex.norm_natCast]
    have hH0 := fhat_greenH_zero_le (N := N) hv hv4
    have hN0 : (0 : ℝ) ≤ N := by positivity
    rw [hf0]
    have := mul_le_mul_of_nonneg_left hH0 hN0
    linarith
  have htail := tail_bound hv hv4 hX hX2 hf
  have hsum :
      ∑ r : ZMod (2 * N + v),
          ‖Green241Fourier.fhat f r‖ *
            ‖Green241Fourier.fhat (greenH N v Green241.p) r‖ =
        ‖Green241Fourier.fhat f 0‖ *
            ‖Green241Fourier.fhat (greenH N v Green241.p) 0‖ +
          ∑ r ∈ freqLE N v X,
            ‖Green241Fourier.fhat f r‖ *
              ‖Green241Fourier.fhat (greenH N v Green241.p) r‖ +
          ∑ r ∈ freqGT N v X,
            ‖Green241Fourier.fhat f r‖ *
              ‖Green241Fourier.fhat (greenH N v Green241.p) r‖ :=
    hpart
  linarith [h19, h0, htail, hsum]

lemma two_mul_sum_Icc_id (X : ℕ) : 2 * ∑ k ∈ Icc 1 X, k = X * (X + 1) := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le X)), mul_add, ih]
    ring

lemma sum_two_mul_Icc_id (X : ℕ) :
    ∑ k ∈ Icc 1 X, (2 : ℝ) * (k : ℝ) = (X : ℝ) * (X + 1) := by
  have hcast : (2 : ℝ) * ∑ k ∈ Icc 1 X, (k : ℝ) = (X : ℝ) * (X + 1) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) (two_mul_sum_Icc_id X)
    simpa [Nat.cast_mul, Nat.cast_sum, Nat.cast_add] using this
  rw [← mul_sum, hcast]

lemma sum_absFreq_freqLE_le {N v X : ℕ} [NeZero (2 * N + v)]
    (hv4 : 4 ∣ v) (hX2 : 2 * X < 2 * N + v) :
    ∑ r ∈ freqLE N v X, (absFreq r : ℝ) ≤ X * (X + 1) := by
  have hXL : X < halfMod N v := two_mul_X_lt_half hv4 hX2
  have hmaps : ∀ r ∈ freqLE N v X, absFreq r ∈ Icc 1 X := by
    intro r hr
    simp only [freqLE, mem_filter, mem_univ, true_and] at hr
    exact mem_Icc.mpr ⟨absFreq_pos hr.1, hr.2⟩
  have hfiber :=
    sum_fiberwise_of_maps_to (s := freqLE N v X) (t := Icc 1 X)
      (g := absFreq) hmaps (fun r => (absFreq r : ℝ))
  rw [← hfiber]
  have hterm : ∀ k ∈ Icc 1 X,
      ∑ r ∈ freqLE N v X with absFreq r = k, (absFreq r : ℝ) ≤
        2 * k := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hkX : k ≤ X := (mem_Icc.mp hk).2
    have hkL : k < halfMod N v := lt_of_le_of_lt hkX hXL
    have hrew :
        ∑ r ∈ freqLE N v X with absFreq r = k, (absFreq r : ℝ) =
          ((freqLE N v X).filter fun r => absFreq r = k).card * (k : ℝ) := by
      have :
          ∑ r ∈ freqLE N v X with absFreq r = k, (absFreq r : ℝ) =
            ∑ r ∈ freqLE N v X with absFreq r = k, (k : ℝ) := by
        refine sum_congr rfl ?_
        intro r hr
        simp only [mem_filter] at hr
        simp [hr.2]
      rw [this, sum_const, nsmul_eq_mul]
    rw [hrew]
    have hcard :
        ((freqLE N v X).filter fun r => absFreq r = k).card ≤ 2 := by
      have hsub :
          (freqLE N v X).filter (fun r => absFreq r = k) ⊆
            univ.filter fun r => absFreq r = k := by
        intro r hr
        simp only [mem_filter, mem_univ, true_and] at hr ⊢
        exact hr.2
      exact (card_le_card hsub).trans_eq (card_freq_abs hv4 hk1 hkL)
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hcardℝ :
        (((freqLE N v X).filter fun r => absFreq r = k).card : ℝ) ≤ 2 := by
      exact_mod_cast hcard
    have hmul := mul_le_mul_of_nonneg_right hcardℝ hk0
    have heq : (2 : ℝ) * k = 2 * (k : ℝ) := by ring
    exact hmul.trans_eq heq
  refine (sum_le_sum hterm).trans ?_
  exact (sum_two_mul_Icc_id X).le

lemma natCast_freq_val {N v k : ℕ} [NeZero (2 * N + v)]
    (hk : k < 2 * N + v) :
    ((k : ℕ) : ZMod (2 * N + v)).val = k :=
  ZMod.val_cast_of_lt hk

lemma absFreq_natCast_of_le {N v k X : ℕ} [NeZero (2 * N + v)]
    (hX2 : 2 * X < 2 * N + v) (hk1 : 1 ≤ k) (hkX : k ≤ X) :
    absFreq ((k : ℕ) : ZMod (2 * N + v)) = k := by
  have hkM : k < 2 * N + v := by omega
  have hval := natCast_freq_val (N := N) (v := v) hkM
  have hle : k ≤ (2 * N + v) - k := by omega
  simp [absFreq, hval, min_eq_left hle]

lemma absFreq_neg_natCast_of_le {N v k X : ℕ} [NeZero (2 * N + v)]
    (hX2 : 2 * X < 2 * N + v) (hk1 : 1 ≤ k) (hkX : k ≤ X) :
    absFreq (-((k : ℕ) : ZMod (2 * N + v))) = k := by
  rw [absFreq_neg, absFreq_natCast_of_le hX2 hk1 hkX]

lemma pos_ne_neg_natCast {N v k X : ℕ} [NeZero (2 * N + v)]
    (hX2 : 2 * X < 2 * N + v) (hk1 : 1 ≤ k) (hkX : k ≤ X) :
    ((k : ℕ) : ZMod (2 * N + v)) ≠
      -((k : ℕ) : ZMod (2 * N + v)) := by
  intro h
  have hkM : k < 2 * N + v := by omega
  have hval : ((k : ℕ) : ZMod (2 * N + v)).val = k :=
    natCast_freq_val hkM
  have hneg : (-((k : ℕ) : ZMod (2 * N + v))).val = 2 * N + v - k := by
    have hr : ((k : ℕ) : ZMod (2 * N + v)) ≠ 0 := by
      intro hz
      have := congrArg ZMod.val hz
      simp [hval] at this
      omega
    rw [ZMod.neg_val, ite_eq_right hr, hval]
  have := congrArg ZMod.val h
  rw [hval, hneg] at this
  omega

lemma sum_freqLE_pair {N v X : ℕ} [NeZero (2 * N + v)]
    (hX2 : 2 * X < 2 * N + v) (g : ℕ → ℝ) :
    ∑ r ∈ freqLE N v X, g (absFreq r) =
      2 * ∑ k ∈ Icc 1 X, g k := by
  have hmaps : ∀ r ∈ freqLE N v X, absFreq r ∈ Icc 1 X := by
    intro r hr
    simp only [freqLE, mem_filter, mem_univ, true_and] at hr
    exact mem_Icc.mpr ⟨absFreq_pos hr.1, hr.2⟩
  have hfiber :=
    sum_fiberwise_of_maps_to (s := freqLE N v X) (t := Icc 1 X)
      (g := absFreq) hmaps (fun r => g (absFreq r))
  rw [← hfiber]
  have hterm : ∀ k ∈ Icc 1 X,
      ∑ r ∈ freqLE N v X with absFreq r = k, g (absFreq r) =
        2 * g k := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hkX : k ≤ X := (mem_Icc.mp hk).2
    have hset :
        (freqLE N v X).filter (fun r => absFreq r = k) =
          { ((k : ℕ) : ZMod (2 * N + v)),
            -((k : ℕ) : ZMod (2 * N + v)) } := by
      ext r
      simp only [mem_filter, freqLE, mem_univ, true_and, mem_insert,
        mem_singleton]
      constructor
      · intro hr
        have habs : absFreq r = k := hr.2
        unfold absFreq at habs
        by_cases hle : r.val ≤ (2 * N + v) - r.val
        · have : r.val = k := by rwa [min_eq_left hle] at habs
          left
          rw [← this, ZMod.natCast_zmod_val]
        · have hge := le_of_not_ge hle
          have : (2 * N + v) - r.val = k := by rwa [min_eq_right hge] at habs
          right
          have hrval : r.val = 2 * N + v - k := by omega
          have hkM : k < 2 * N + v := by omega
          have hneg :
              (-((k : ℕ) : ZMod (2 * N + v))).val = 2 * N + v - k := by
            have hr0 : ((k : ℕ) : ZMod (2 * N + v)) ≠ 0 := by
              intro hz
              have := congrArg ZMod.val hz
              simp [natCast_freq_val hkM] at this
              omega
            rw [ZMod.neg_val, ite_eq_right hr0, natCast_freq_val hkM]
          apply ZMod.val_injective
          rw [hrval, hneg]
      · rintro (rfl | rfl)
        · have habs := absFreq_natCast_of_le (N := N) (v := v) hX2 hk1 hkX
          have hr0 : ((k : ℕ) : ZMod (2 * N + v)) ≠ 0 := by
            intro hz
            have := congrArg ZMod.val hz
            simp [natCast_freq_val (by omega : k < 2 * N + v)] at this
            omega
          simp [habs, hr0, hkX]
        · have habs := absFreq_neg_natCast_of_le (N := N) (v := v) hX2 hk1 hkX
          have hr0 : -((k : ℕ) : ZMod (2 * N + v)) ≠ 0 := by
            intro hz
            have : ((k : ℕ) : ZMod (2 * N + v)) = 0 := neg_eq_zero.mp hz
            have := congrArg ZMod.val this
            simp [natCast_freq_val (by omega : k < 2 * N + v)] at this
            omega
          simp [habs, hr0, hkX]
    have hne := pos_ne_neg_natCast (N := N) (v := v) hX2 hk1 hkX
    have hrew :
        ∑ r ∈ freqLE N v X with absFreq r = k, g (absFreq r) =
          ∑ r ∈ freqLE N v X with absFreq r = k, g k := by
      refine sum_congr rfl ?_
      intro r hr
      simp only [mem_filter] at hr
      simp [hr.2]
    rw [hrew, hset, sum_pair hne]
    ring
  rw [sum_congr rfl hterm, ← mul_sum]

lemma sum_freqLE_fhat_ptilde {N v X : ℕ} [NeZero (2 * N + v)]
    (hX2 : 2 * X < 2 * N + v) {f : ZMod (2 * N + v) → ℂ}
    (hf : SupportedMass N v f) :
    ∑ r ∈ freqLE N v X,
        ‖Green241Fourier.fhat f r‖ * ‖Green241.ptilde (absFreq r)‖ =
      2 * ∑ k ∈ Icc 1 X,
        ‖Green241Fourier.fhat f ((k : ℕ) : ZMod (2 * N + v))‖ *
          ‖Green241.ptilde k‖ := by
  have hmaps : ∀ r ∈ freqLE N v X, absFreq r ∈ Icc 1 X := by
    intro r hr
    simp only [freqLE, mem_filter, mem_univ, true_and] at hr
    exact mem_Icc.mpr ⟨absFreq_pos hr.1, hr.2⟩
  have hfiber :=
    sum_fiberwise_of_maps_to (s := freqLE N v X) (t := Icc 1 X)
      (g := absFreq) hmaps
      (fun r =>
        ‖Green241Fourier.fhat f r‖ * ‖Green241.ptilde (absFreq r)‖)
  rw [← hfiber]
  have hterm : ∀ k ∈ Icc 1 X,
      ∑ r ∈ freqLE N v X with absFreq r = k,
          ‖Green241Fourier.fhat f r‖ * ‖Green241.ptilde (absFreq r)‖ =
        2 * (‖Green241Fourier.fhat f ((k : ℕ) : ZMod (2 * N + v))‖ *
          ‖Green241.ptilde k‖) := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hkX : k ≤ X := (mem_Icc.mp hk).2
    have hne := pos_ne_neg_natCast (N := N) (v := v) hX2 hk1 hkX
    have hset :
        (freqLE N v X).filter (fun r => absFreq r = k) =
          { ((k : ℕ) : ZMod (2 * N + v)),
            -((k : ℕ) : ZMod (2 * N + v)) } := by
      ext r
      simp only [mem_filter, freqLE, mem_univ, true_and, mem_insert,
        mem_singleton]
      constructor
      · intro hr
        have habs : absFreq r = k := hr.2
        unfold absFreq at habs
        by_cases hle : r.val ≤ (2 * N + v) - r.val
        · have : r.val = k := by rwa [min_eq_left hle] at habs
          left; rw [← this, ZMod.natCast_zmod_val]
        · have hge := le_of_not_ge hle
          have : (2 * N + v) - r.val = k := by rwa [min_eq_right hge] at habs
          right
          have hrval : r.val = 2 * N + v - k := by omega
          have hkM : k < 2 * N + v := by omega
          have hneg :
              (-((k : ℕ) : ZMod (2 * N + v))).val = 2 * N + v - k := by
            have hr0 : ((k : ℕ) : ZMod (2 * N + v)) ≠ 0 := by
              intro hz
              have := congrArg ZMod.val hz
              simp [natCast_freq_val hkM] at this
              omega
            rw [ZMod.neg_val, ite_eq_right hr0, natCast_freq_val hkM]
          exact ZMod.val_injective _ (hrval.trans hneg.symm)
      · rintro (rfl | rfl)
        · have habs := absFreq_natCast_of_le (N := N) (v := v) hX2 hk1 hkX
          have hr0 : ((k : ℕ) : ZMod (2 * N + v)) ≠ 0 := by
            intro hz
            have := congrArg ZMod.val hz
            simp [natCast_freq_val (by omega : k < 2 * N + v)] at this
            omega
          simp [habs, hr0, hkX]
        · have habs := absFreq_neg_natCast_of_le (N := N) (v := v) hX2 hk1 hkX
          have hr0 : -((k : ℕ) : ZMod (2 * N + v)) ≠ 0 := by
            intro hz
            have : ((k : ℕ) : ZMod (2 * N + v)) = 0 := neg_eq_zero.mp hz
            have := congrArg ZMod.val this
            simp [natCast_freq_val (by omega : k < 2 * N + v)] at this
            omega
          simp [habs, hr0, hkX]
    have hnorm :
        ‖Green241Fourier.fhat f (-((k : ℕ) : ZMod (2 * N + v)))‖ =
          ‖Green241Fourier.fhat f ((k : ℕ) : ZMod (2 * N + v))‖ :=
      norm_fhat_neg_of_real hf.1 _
    have habs1 := absFreq_natCast_of_le (N := N) (v := v) hX2 hk1 hkX
    have habs2 := absFreq_neg_natCast_of_le (N := N) (v := v) hX2 hk1 hkX
    rw [hset, sum_pair hne, habs1, habs2, hnorm]
    ring
  rw [sum_congr rfl hterm, ← mul_sum]

/-! ## Equations (23)–(24) -/

lemma four_le_of_dvd {v : ℕ} (hv : 0 < v) (hv4 : 4 ∣ v) : 4 ≤ v := by
  obtain ⟨k, rfl⟩ := hv4
  have hk : 1 ≤ k := by
    have : k ≠ 0 := by
      intro h; subst h; simp at hv
    exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero this)
  omega

lemma lemma8_error_lt_sixty : (40 + 5 * π : ℝ) < 60 := by
  have : π < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
  linarith

/-- Lemma 8 comparison on the low frequencies. -/
lemma low_pairing_le_ptilde {N v X : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) {f : ZMod (2 * N + v) → ℂ} :
    ∑ r ∈ freqLE N v X,
        ‖Green241Fourier.fhat f r‖ *
          ‖Green241Fourier.fhat (greenH N v Green241.p) r‖ ≤
      (N + v : ℝ) *
          ∑ r ∈ freqLE N v X,
            ‖Green241Fourier.fhat f r‖ * ‖Green241.ptilde (absFreq r)‖ +
        (40 + 5 * π) *
          ∑ r ∈ freqLE N v X,
            ‖Green241Fourier.fhat f r‖ * (absFreq r : ℝ) := by
  have hterm : ∀ r ∈ freqLE N v X,
      ‖Green241Fourier.fhat f r‖ *
          ‖Green241Fourier.fhat (greenH N v Green241.p) r‖ ≤
        (N + v : ℝ) *
            (‖Green241Fourier.fhat f r‖ * ‖Green241.ptilde (absFreq r)‖) +
          (40 + 5 * π) *
            (‖Green241Fourier.fhat f r‖ * (absFreq r : ℝ)) := by
    intro r hr
    simp only [freqLE, mem_filter, mem_univ, true_and] at hr
    have h8 := lemma8_green (N := N) hv hv4 hr.1
    have hH :
        ‖Green241Fourier.fhat (greenH N v Green241.p) r‖ ≤
          (N + v : ℝ) * ‖Green241.ptilde (absFreq r)‖ +
            (40 + 5 * π) * absFreq r :=
      h8.1.trans h8.2
    have hf0 : 0 ≤ ‖Green241Fourier.fhat f r‖ := norm_nonneg _
    have := mul_le_mul_of_nonneg_left hH hf0
    convert this using 1
    ring
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]

lemma sum_fhat_mul_absFreq_le {N v X : ℕ} [NeZero (2 * N + v)]
    (hv4 : 4 ∣ v) (hX2 : 2 * X < 2 * N + v)
    {f : ZMod (2 * N + v) → ℂ} (hf : SupportedMass N v f) :
    ∑ r ∈ freqLE N v X,
        ‖Green241Fourier.fhat f r‖ * (absFreq r : ℝ) ≤
      (N : ℝ) * (X * (X + 1)) := by
  have hterm : ∀ r ∈ freqLE N v X,
      ‖Green241Fourier.fhat f r‖ * (absFreq r : ℝ) ≤
        (N : ℝ) * absFreq r := by
    intro r _
    exact mul_le_mul_of_nonneg_right (norm_fhat_le_N hf r) (by positivity)
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_absFreq_freqLE_le hv4 hX2) (by positivity)

/-- Equation (23): the low pairing is controlled by `Σ |f̂| |p̃|`. -/
theorem eq23_ptilde {N v X : ℕ} [NeZero (2 * N + v)]
    (hv : 0 < v) (hv4 : 4 ∣ v) (hX : 0 < X) (hX2 : 2 * X < 2 * N + v)
    {f : ZMod (2 * N + v) → ℂ} (hf : SupportedMass N v f) :
    ((2 * N + v : ℕ) : ℝ) * N - 20 * N -
        28 * N * ((2 * N + v : ℕ) : ℝ) ^ 3 / ((v : ℝ) ^ 2 * X) -
        (40 + 5 * π) * N * (X * (X + 1)) ≤
      (N + v : ℝ) *
        ∑ r ∈ freqLE N v X,
          ‖Green241Fourier.fhat f r‖ * ‖Green241.ptilde (absFreq r)‖ := by
  have hlow := low_pairing_lower hv hv4 hX hX2 hf
  have hcmp := low_pairing_le_ptilde (N := N) (X := X) hv hv4 (f := f)
  have hfreq := sum_fhat_mul_absFreq_le (N := N) hv4 hX2 hf
  have hC : 0 ≤ (40 + 5 * π : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hfreq hC
  linarith

/-- One-sided form of the `|f̂| |p̃|` pairing. -/
lemma onesided_ptilde_eq {N v X : ℕ} [NeZero (2 * N + v)]
    (hX2 : 2 * X < 2 * N + v) {f : ZMod (2 * N + v) → ℂ}
    (hf : SupportedMass N v f) :
    ∑ r ∈ freqLE N v X,
        ‖Green241Fourier.fhat f r‖ * ‖Green241.ptilde (absFreq r)‖ =
      2 * ∑ k ∈ Icc 1 X,
        ‖Green241Fourier.fhat f ((k : ℕ) : ZMod (2 * N + v))‖ *
          ‖Green241.ptilde k‖ :=
  sum_freqLE_fhat_ptilde hX2 hf

/-- Green's error monomial `v/N + N²/(v² X) + X²/N`. -/
def thm12Error (N v X : ℕ) : ℝ :=
  (v : ℝ) / N + (N : ℝ) ^ 2 / ((v : ℝ) ^ 2 * X) + (X : ℝ) ^ 2 / N

lemma thm12Error_nonneg {N v X : ℕ} (hN : 0 < N) (hv : 0 < v) (hX : 0 < X) :
    0 ≤ thm12Error N v X := by
  unfold thm12Error
  positivity

lemma analytic_delta_le {N v X : ℕ} (hN : 0 < N) (hv : 0 < v) (hv4 : 4 ∣ v)
    (hX : 0 < X) :
    (v : ℝ) / (2 * (N + v)) + 10 / (N + v) +
        14 * ((2 * N + v : ℕ) : ℝ) ^ 3 /
          (((N + v : ℕ) : ℝ) * (v : ℝ) ^ 2 * X) +
        (40 + 5 * π) * (X * (X + 1)) / (2 * (N + v)) ≤
      512 * thm12Error N v X := by
  have hNℝ : (0 : ℝ) < N := by exact_mod_cast hN
  have hvℝ : (0 : ℝ) < v := by exact_mod_cast hv
  have hXℝ : (0 : ℝ) < X := by exact_mod_cast hX
  have hNv : (0 : ℝ) < N + v := by positivity
  have h4v : (4 : ℝ) ≤ v := by exact_mod_cast four_le_of_dvd hv hv4
  have hA : (v : ℝ) / (2 * (N + v)) ≤ (v : ℝ) / N := by
    rw [div_le_div_iff₀ (by positivity) hNℝ]
    nlinarith
  have hB : (10 : ℝ) / (N + v) ≤ (5 / 2) * ((v : ℝ) / N) := by
    have h10 : (10 : ℝ) / (N + v) ≤ 10 / N := by
      rw [div_le_div_iff₀ hNv hNℝ]
      nlinarith
    have hfrac : (10 : ℝ) / N ≤ (5 / 2) * ((v : ℝ) / N) := by
      rw [div_le_iff₀ hNℝ]
      have : (5 / 2 : ℝ) * v ≥ 10 := by nlinarith
      field_simp [hNℝ.ne']
      nlinarith
    exact h10.trans hfrac
  have hC : (40 + 5 * π) * (X * (X + 1)) / (2 * (N + v)) ≤
      60 * ((X : ℝ) ^ 2 / N) := by
    have hπ := lemma8_error_lt_sixty
    have hX1 : (X : ℝ) + 1 ≤ 2 * X := by
      have : (1 : ℝ) ≤ X := by exact_mod_cast hX
      linarith
    have hnum : (40 + 5 * π) * ((X : ℝ) * (X + 1)) ≤ 60 * (2 * (X : ℝ) ^ 2) := by
      have hCL : 0 ≤ (40 + 5 * π : ℝ) := by positivity
      have hX0 : 0 ≤ (X : ℝ) := by positivity
      have hmul1 : (X : ℝ) * (X + 1) ≤ (X : ℝ) * (2 * X) :=
        mul_le_mul_of_nonneg_left hX1 hX0
      have hmul2 : (40 + 5 * π) * ((X : ℝ) * (X + 1)) ≤
          60 * ((X : ℝ) * (X + 1)) :=
        mul_le_mul_of_nonneg_right hπ.le (mul_nonneg hX0 (by positivity))
      have hmul3 : 60 * ((X : ℝ) * (X + 1)) ≤ 60 * ((X : ℝ) * (2 * X)) :=
        mul_le_mul_of_nonneg_left hmul1 (by norm_num)
      have : (X : ℝ) * (2 * X) = 2 * (X : ℝ) ^ 2 := by ring
      linarith
    have hleft :
        (40 + 5 * π) * ((X : ℝ) * ((X : ℝ) + 1)) / (2 * ((N : ℝ) + v)) ≤
          60 * (2 * (X : ℝ) ^ 2) / (2 * (N : ℝ)) := by
      refine div_le_div₀ (by positivity) hnum (by positivity) ?_
      nlinarith
    have hsimp : (60 : ℝ) * (2 * (X : ℝ) ^ 2) / (2 * (N : ℝ)) =
        60 * ((X : ℝ) ^ 2 / N) := by
      field_simp [hNℝ.ne']
    have hcast : (X * (X + 1) : ℝ) = (X : ℝ) * ((X : ℝ) + 1) := by
      ring
    rw [hcast]
    exact hleft.trans_eq hsimp
  have hM : ((2 * N + v : ℕ) : ℝ) ≤ 2 * (N + v) := by
    push_cast
    nlinarith
  have hM3 : ((2 * N + v : ℕ) : ℝ) ^ 3 ≤ 8 * ((N + v : ℕ) : ℝ) ^ 3 := by
    have hNvℝ : ((N + v : ℕ) : ℝ) = (N : ℝ) + v := by push_cast; ring
    have := pow_le_pow_left₀ (by positivity) hM 3
    rw [hNvℝ]
    convert this using 1
    ring
  have hsq : ((N + v : ℕ) : ℝ) ^ 2 ≤ 2 * (N : ℝ) ^ 2 + 2 * (v : ℝ) ^ 2 := by
    push_cast
    nlinarith [sq_nonneg ((N : ℝ) - v)]
  have htail :
      14 * ((2 * N + v : ℕ) : ℝ) ^ 3 /
          (((N + v : ℕ) : ℝ) * (v : ℝ) ^ 2 * X) ≤
        448 * ((N : ℝ) ^ 2 / ((v : ℝ) ^ 2 * X) + (v : ℝ) / N) := by
    have hNvpos : (0 : ℝ) < ((N + v : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_pos_left hN v)
    have hstep :
        14 * ((2 * N + v : ℕ) : ℝ) ^ 3 /
            (((N + v : ℕ) : ℝ) * (v : ℝ) ^ 2 * X) ≤
          112 * ((N + v : ℕ) : ℝ) ^ 2 / ((v : ℝ) ^ 2 * X) := by
      have hdiv :
          ((2 * N + v : ℕ) : ℝ) ^ 3 / ((N + v : ℕ) : ℝ) ≤
            8 * ((N + v : ℕ) : ℝ) ^ 2 := by
        rw [div_le_iff₀ hNvpos]
        have : 8 * ((N + v : ℕ) : ℝ) ^ 2 * ((N + v : ℕ) : ℝ) =
            8 * ((N + v : ℕ) : ℝ) ^ 3 := by ring
        rw [this]
        exact hM3
      have hpos : 0 ≤ (14 : ℝ) / ((v : ℝ) ^ 2 * X) := by positivity
      have := mul_le_mul_of_nonneg_left hdiv hpos
      convert this using 1
      · field_simp [hvℝ.ne', hXℝ.ne', hNvpos.ne']
      · field_simp [hvℝ.ne', hXℝ.ne']
        ring
    have hsq' :
        112 * ((N + v : ℕ) : ℝ) ^ 2 / ((v : ℝ) ^ 2 * X) ≤
          224 * ((N : ℝ) ^ 2 / ((v : ℝ) ^ 2 * X)) + 224 / X := by
      have hmul := mul_le_mul_of_nonneg_left hsq
        (by positivity : (0 : ℝ) ≤ 112 / ((v : ℝ) ^ 2 * X))
      have hrew :
          112 * ((N + v : ℕ) : ℝ) ^ 2 / ((v : ℝ) ^ 2 * X) =
            (112 / ((v : ℝ) ^ 2 * X)) * ((N + v : ℕ) : ℝ) ^ 2 := by
        field_simp [hvℝ.ne', hXℝ.ne']
      rw [hrew]
      refine hmul.trans_eq ?_
      field_simp [hvℝ.ne', hXℝ.ne']
      ring
    have hinv : (224 : ℝ) / X ≤
        224 * ((v : ℝ) / N + (N : ℝ) ^ 2 / ((v : ℝ) ^ 2 * X)) := by
      by_cases hvN : v ≤ N
      · have hvNℝ : (v : ℝ) ≤ N := by exact_mod_cast hvN
        have hratio : (1 : ℝ) ≤ (N : ℝ) ^ 2 / (v : ℝ) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        have : (1 : ℝ) / X ≤ (N : ℝ) ^ 2 / ((v : ℝ) ^ 2 * X) := by
          have := mul_le_mul_of_nonneg_right hratio (by positivity : (0 : ℝ) ≤ 1 / X)
          convert this using 1
          · field_simp [hXℝ.ne']
          · field_simp [hvℝ.ne', hXℝ.ne']
        have h224 := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 224)
        have : (224 : ℝ) / X ≤ 224 * ((N : ℝ) ^ 2 / ((v : ℝ) ^ 2 * X)) := by
          convert h224 using 1
          field_simp [hXℝ.ne']
        have hpos : 0 ≤ (v : ℝ) / N := by positivity
        nlinarith
      · have hNv' : N < v := Nat.lt_of_not_ge hvN
        have : (1 : ℝ) ≤ (v : ℝ) / N := by
          rw [le_div_iff₀ hNℝ]
          have : (N : ℝ) ≤ v := by exact_mod_cast (Nat.le_of_lt hNv')
          simpa using this
        have hX1 : (1 : ℝ) / X ≤ 1 := by
          rw [div_le_one hXℝ]
          exact_mod_cast hX
        have : (1 : ℝ) / X ≤ (v : ℝ) / N := hX1.trans this
        have h224 := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 224)
        have : (224 : ℝ) / X ≤ 224 * ((v : ℝ) / N) := by
          convert h224 using 1
          field_simp [hXℝ.ne']
        have hpos : 0 ≤ (N : ℝ) ^ 2 / ((v : ℝ) ^ 2 * X) := by positivity
        nlinarith
    have hcomb := hstep.trans hsq'
    have hN2 : 0 ≤ (N : ℝ) ^ 2 / ((v : ℝ) ^ 2 * X) := by positivity
    have hvN0 : 0 ≤ (v : ℝ) / N := by positivity
    have htail' :
        224 * ((N : ℝ) ^ 2 / ((v : ℝ) ^ 2 * X)) + 224 / X ≤
          448 * ((N : ℝ) ^ 2 / ((v : ℝ) ^ 2 * X) + (v : ℝ) / N) := by
      nlinarith [hinv, hN2, hvN0]
    exact hcomb.trans htail'
  have hsum :
      (v : ℝ) / (2 * (N + v)) + 10 / (N + v) +
          14 * ((2 * N + v : ℕ) : ℝ) ^ 3 /
            (((N + v : ℕ) : ℝ) * (v : ℝ) ^ 2 * X) +
          (40 + 5 * π) * (X * (X + 1)) / (2 * (N + v)) ≤
        (v : ℝ) / N + (5 / 2) * ((v : ℝ) / N) +
          448 * ((N : ℝ) ^ 2 / ((v : ℝ) ^ 2 * X) + (v : ℝ) / N) +
          60 * ((X : ℝ) ^ 2 / N) := by
    linarith [hA, hB, hC, htail]
  have hbound :
      (v : ℝ) / N + (5 / 2) * ((v : ℝ) / N) +
          448 * ((N : ℝ) ^ 2 / ((v : ℝ) ^ 2 * X) + (v : ℝ) / N) +
          60 * ((X : ℝ) ^ 2 / N) ≤
        512 * thm12Error N v X := by
    unfold thm12Error
    have ha : 0 ≤ (v : ℝ) / N := by positivity
    have hb : 0 ≤ (N : ℝ) ^ 2 / ((v : ℝ) ^ 2 * X) := by positivity
    have hc : 0 ≤ (X : ℝ) ^ 2 / N := by positivity
    nlinarith
  exact hsum.trans hbound

/-- Equation (24): one-sided pairing lower bound with explicit constant `512`. -/
theorem eq24_of_smoothing {N v X : ℕ} [NeZero (2 * N + v)]
    (hN : 0 < N) (hv : 0 < v) (hv4 : 4 ∣ v) (hX : 0 < X)
    (hX2 : 2 * X < 2 * N + v) {f : ZMod (2 * N + v) → ℂ}
    (hf : SupportedMass N v f) :
    (N : ℝ) * (1 - 512 * thm12Error N v X) ≤
      ∑ k ∈ Icc 1 X,
        ‖Green241Fourier.fhat f ((k : ℕ) : ZMod (2 * N + v))‖ *
          ‖Green241.ptilde k‖ := by
  have hNℝ : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum0 :
      0 ≤ ∑ k ∈ Icc 1 X,
        ‖Green241Fourier.fhat f ((k : ℕ) : ZMod (2 * N + v))‖ *
          ‖Green241.ptilde k‖ :=
    sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  by_cases hsmall : 512 * thm12Error N v X ≤ 1
  · have h23 := eq23_ptilde hv hv4 hX hX2 hf
    have hboth := onesided_ptilde_eq (N := N) hX2 hf
    have hNvpos : (0 : ℝ) < N + v := by positivity
    have hden : (0 : ℝ) < 2 * (N + v) := by positivity
    have hP :
        (((2 * N + v : ℕ) : ℝ) * N - 20 * N -
            28 * N * ((2 * N + v : ℕ) : ℝ) ^ 3 / ((v : ℝ) ^ 2 * X) -
            (40 + 5 * π) * N * (X * (X + 1))) /
          (2 * (N + v)) ≤
          ∑ k ∈ Icc 1 X,
            ‖Green241Fourier.fhat f ((k : ℕ) : ZMod (2 * N + v))‖ *
              ‖Green241.ptilde k‖ := by
      have hmul :
          ((2 * N + v : ℕ) : ℝ) * N - 20 * N -
              28 * N * ((2 * N + v : ℕ) : ℝ) ^ 3 / ((v : ℝ) ^ 2 * X) -
              (40 + 5 * π) * N * (X * (X + 1)) ≤
            (N + v : ℝ) *
              (2 * ∑ k ∈ Icc 1 X,
                ‖Green241Fourier.fhat f ((k : ℕ) : ZMod (2 * N + v))‖ *
                  ‖Green241.ptilde k‖) := by
        rwa [hboth] at h23
      have hNvℝ : (N + v : ℝ) = ((N + v : ℕ) : ℝ) := by push_cast; ring
      rw [div_le_iff₀ hden]
      convert hmul using 1
      ring
    have hrew :
        (((2 * N + v : ℕ) : ℝ) * N - 20 * N -
            28 * N * ((2 * N + v : ℕ) : ℝ) ^ 3 / ((v : ℝ) ^ 2 * X) -
            (40 + 5 * π) * N * (X * (X + 1))) /
          (2 * (N + v)) =
          (N : ℝ) *
            (1 - ((v : ℝ) / (2 * (N + v)) + 10 / (N + v) +
              14 * ((2 * N + v : ℕ) : ℝ) ^ 3 /
                (((N + v : ℕ) : ℝ) * (v : ℝ) ^ 2 * X) +
              (40 + 5 * π) * (X * (X + 1)) / (2 * (N + v)))) := by
      have hvℝ : (0 : ℝ) < v := by exact_mod_cast hv
      have hXℝ : (0 : ℝ) < X := by exact_mod_cast hX
      have hNvℝ : ((N + v : ℕ) : ℝ) = (N : ℝ) + v := by push_cast; ring
      have hMℝ : ((2 * N + v : ℕ) : ℝ) = 2 * (N : ℝ) + v := by push_cast; ring
      rw [hNvℝ, hMℝ]
      field_simp [hNvpos.ne', hvℝ.ne', hXℝ.ne']
      ring
    have hδ := analytic_delta_le (N := N) hN hv hv4 hX
    have hle :
        (N : ℝ) * (1 - 512 * thm12Error N v X) ≤
          (N : ℝ) *
            (1 - ((v : ℝ) / (2 * (N + v)) + 10 / (N + v) +
              14 * ((2 * N + v : ℕ) : ℝ) ^ 3 /
                (((N + v : ℕ) : ℝ) * (v : ℝ) ^ 2 * X) +
              (40 + 5 * π) * (X * (X + 1)) / (2 * (N + v)))) := by
      apply mul_le_mul_of_nonneg_left _ hNℝ.le
      linarith
    exact hle.trans (hrew ▸ hP)
  · have : (N : ℝ) * (1 - 512 * thm12Error N v X) ≤ 0 := by
      have : 1 - 512 * thm12Error N v X ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos hNℝ.le this
    exact this.trans hsum0

/-! ## Hölder comparison and Theorem 12 -/

lemma T_eq_ptilde (n : ℕ) :
    Green241.T n = ‖Green241.ptilde (n + 1)‖ ^ ((4 : ℝ) / 3) := by
  simp [Green241.T, Green241.norm_ptilde]

lemma sum_pair_eq_sum_T (n : ℕ) :
    ∑ k ∈ range n, Green241.pair k = ∑ i ∈ range (2 * n), Green241.T i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Green241.pair]
    have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h2, show 2 * n + 2 = (2 * n + 1) + 1 by omega, sum_range_succ,
      sum_range_succ]
    ring

lemma sum_range_T_le (n : ℕ) : ∑ i ∈ range n, Green241.T i ≤ Green241.S := by
  have hpair : ∑ k ∈ range n, Green241.pair k ≤ Green241.S := by
    have := Green241.summable_pair.sum_le_tsum (range n)
      (fun k _ => Green241.pair_nonneg k)
    simpa [Green241.S] using this
  have hle : ∑ i ∈ range n, Green241.T i ≤ ∑ i ∈ range (2 * n), Green241.T i := by
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro i hi
      simp only [mem_range] at hi ⊢
      omega
    · intro i _ _; exact Green241.T_nonneg i
  exact hle.trans ((sum_pair_eq_sum_T n).symm ▸ hpair)

lemma sum_ptilde_rpow_le (X : ℕ) :
    ∑ k ∈ Icc 1 X, ‖Green241.ptilde k‖ ^ ((4 : ℝ) / 3) ≤ Green241.S := by
  have hre : ∑ k ∈ Icc 1 X, ‖Green241.ptilde k‖ ^ ((4 : ℝ) / 3) =
      ∑ n ∈ range X, Green241.T n := by
    induction X with
    | zero => simp
    | succ X ih =>
      rw [sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le X)), sum_range_succ, ih,
        T_eq_ptilde]
  rw [hre]
  exact sum_range_T_le X

lemma int_freq_sum_split (g : ℤ → ℝ) (X : ℕ) :
    ∑ r ∈ (Icc (-(X : ℤ)) (X : ℤ)) \ {0}, g r =
      ∑ k ∈ Icc 1 X, (g (k : ℤ) + g (-(k : ℤ))) := by
  induction X with
  | zero => simp
  | succ X ih =>
    have hset :
        (Icc (-(↑(X + 1) : ℤ)) (↑(X + 1) : ℤ)) \ {0} =
          insert (↑(X + 1) : ℤ)
            (insert (-(↑(X + 1) : ℤ))
              ((Icc (-(X : ℤ)) (X : ℤ)) \ {0})) := by
      ext r
      simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton]
      omega
    have hnot1 : (↑(X + 1) : ℤ) ∉
        insert (-(↑(X + 1) : ℤ)) ((Icc (-(X : ℤ)) (X : ℤ)) \ {0}) := by
      simp only [mem_insert, mem_sdiff, mem_Icc, mem_singleton]
      omega
    have hnot2 : (-(↑(X + 1) : ℤ)) ∉ (Icc (-(X : ℤ)) (X : ℤ)) \ {0} := by
      simp only [mem_sdiff, mem_Icc, mem_singleton]
      omega
    rw [hset, sum_insert hnot1, sum_insert hnot2, ih,
      sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le X))]
    ring

lemma lowEnergy_eq_two_sum {N v X : ℕ} [NeZero (2 * N + v)]
    (_hX2 : 2 * X < 2 * N + v) {f : ZMod (2 * N + v) → ℂ}
    (hf : ∀ x, (f x).im = 0) :
    Green241Fourier.lowEnergy N v X f =
      2 * ∑ k ∈ Icc 1 X,
        ‖Green241Fourier.fhat f ((k : ℕ) : ZMod (2 * N + v))‖ ^ 4 := by
  unfold Green241Fourier.lowEnergy
  rw [int_freq_sum_split
      (fun r : ℤ =>
        ‖Green241Fourier.fhat f ((r : ℤ) : ZMod (2 * N + v))‖ ^ 4) X]
  have hterm : ∀ k ∈ Icc 1 X,
      ‖Green241Fourier.fhat f (((k : ℕ) : ℤ) : ZMod (2 * N + v))‖ ^ 4 +
          ‖Green241Fourier.fhat f (((-(k : ℤ)) : ℤ) : ZMod (2 * N + v))‖ ^ 4 =
        2 * ‖Green241Fourier.fhat f ((k : ℕ) : ZMod (2 * N + v))‖ ^ 4 := by
    intro k _
    have hpos : (((k : ℕ) : ℤ) : ZMod (2 * N + v)) =
        ((k : ℕ) : ZMod (2 * N + v)) := by simp
    have hneg : (((-(k : ℤ)) : ℤ) : ZMod (2 * N + v)) =
        -((k : ℕ) : ZMod (2 * N + v)) := by simp
    rw [hpos, hneg, norm_fhat_neg_of_real hf]
    ring
  rw [sum_congr rfl hterm, ← mul_sum]

lemma one_sub_pow_four_ge {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - 4 * δ ≤ (1 - δ) ^ 4 := by
  nlinarith [sq_nonneg δ, sq_nonneg (δ ^ 2), sq_nonneg (1 - δ),
    mul_nonneg hδ (sq_nonneg δ)]

/-- Theorem 6 from the smoothing assembly: Hölder plus `γ = 2/S³`. -/
theorem thm6_of_smoothing {N v X : ℕ} [NeZero (2 * N + v)]
    (hN : 0 < N) (hv : 0 < v) (hv4 : 4 ∣ v) (hX : 0 < X)
    (hX2 : 2 * X < 2 * N + v) {f : ZMod (2 * N + v) → ℂ}
    (hf : SupportedMass N v f)
    (hδ : 0 ≤ 1 - 512 * thm12Error N v X) :
    Green241.gamma * (N : ℝ) ^ 4 * (1 - 512 * thm12Error N v X) ^ 4 ≤
      Green241Fourier.lowEnergy N v X f := by
  have h24 := eq24_of_smoothing hN hv hv4 hX hX2 hf
  have ha : ∀ k ∈ Icc 1 X,
      0 ≤ ‖Green241Fourier.fhat f ((k : ℕ) : ZMod (2 * N + v))‖ :=
    fun _ _ => norm_nonneg _
  have hb : ∀ k ∈ Icc 1 X, 0 ≤ ‖Green241.ptilde k‖ :=
    fun _ _ => norm_nonneg _
  have hS := sum_ptilde_rpow_le X
  have henergy :=
    Green241Fourier.thm6_energy_step (Icc 1 X) ha hb
      (N := (N : ℝ)) (δ := 512 * thm12Error N v X) (S := Green241.S)
      (by positivity) hδ Green241.S_pos h24 hS
  have hlow := lowEnergy_eq_two_sum (N := N) hX2 hf.1
  rw [Green241.gamma, hlow]
  exact henergy

/-- **Green Theorem 12**, fourth-power form, with explicit support and mass. -/
theorem thm12_fourth {N v X : ℕ} [NeZero (2 * N + v)]
    (hN : 0 < N) (hv : 0 < v) (hv4 : 4 ∣ v) (hX : 0 < X)
    (hX2 : 2 * X < 2 * N + v) {f : ZMod (2 * N + v) → ℂ}
    (hf : SupportedMass N v f)
    (hδ : 0 ≤ 1 - 512 * thm12Error N v X) :
    (1 / 7) * (N : ℝ) ^ 4 * (1 - 512 * thm12Error N v X) ^ 4 ≤
      Green241Fourier.lowEnergy N v X f := by
  have h6 := thm6_of_smoothing hN hv hv4 hX hX2 hf hδ
  have hN4 : 0 ≤ (N : ℝ) ^ 4 := by positivity
  have hpow : 0 ≤ (1 - 512 * thm12Error N v X) ^ 4 := by positivity
  have hγ : (1 / 7 : ℝ) ≤ Green241.gamma := Green241.gamma_gt.le
  have := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hγ hN4) hpow
  exact this.trans h6

/-- **Green Theorem 12**, linear error form matching `Thm12_statement`,
with the load-bearing hypotheses `SupportedMass` and `4 ∣ v`. -/
theorem thm12_unconditional {N v X : ℕ} [NeZero (2 * N + v)]
    (hN : 0 < N) (hv : 0 < v) (hv4 : 4 ∣ v) (hX : 0 < X)
    (hX2 : 2 * X < 2 * N + v) {f : ZMod (2 * N + v) → ℂ}
    (hf : SupportedMass N v f) :
    (1 / 7) * (N : ℝ) ^ 4 * (1 - 2048 * thm12Error N v X) ≤
      Green241Fourier.lowEnergy N v X f := by
  have hE0 : 0 ≤ Green241Fourier.lowEnergy N v X f := by
    unfold Green241Fourier.lowEnergy
    exact sum_nonneg fun _ _ => by positivity
  have herr0 := thm12Error_nonneg hN hv hX
  by_cases hsmall : 512 * thm12Error N v X ≤ 1
  · have hδ : 0 ≤ 1 - 512 * thm12Error N v X := by linarith
    have h4 := thm12_fourth hN hv hv4 hX hX2 hf hδ
    have hbern :=
      one_sub_pow_four_ge (δ := 512 * thm12Error N v X) (by positivity)
    have hlin : 1 - 2048 * thm12Error N v X ≤
        (1 - 512 * thm12Error N v X) ^ 4 := by
      convert hbern using 1
      ring
    have hN4 : 0 ≤ (1 / 7 : ℝ) * (N : ℝ) ^ 4 := by positivity
    have := mul_le_mul_of_nonneg_left hlin hN4
    exact this.trans h4
  · have : 1 - 2048 * thm12Error N v X ≤ 0 := by
      have : (1 : ℝ) < 512 * thm12Error N v X := lt_of_not_ge hsmall
      nlinarith
    have hN4 : 0 ≤ (1 / 7 : ℝ) * (N : ℝ) ^ 4 := by positivity
    have : (1 / 7) * (N : ℝ) ^ 4 * (1 - 2048 * thm12Error N v X) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hN4 this
    exact this.trans hE0

/-- Load-bearing mass control: the zero function does not satisfy
`SupportedMass` once `N > 0`, so the `f = 0` vacuity of `lowEnergy_zero`
is excluded from the assembly. -/
theorem supportedMass_zero_fails {N v : ℕ} [NeZero (2 * N + v)]
    (hN : 0 < N) :
    ¬ SupportedMass N v (0 : ZMod (2 * N + v) → ℂ) := by
  intro hf
  have : ∑ x : ZMod (2 * N + v), (0 : ZMod (2 * N + v) → ℂ) x = (N : ℂ) :=
    hf.2.2.2
  simp at this
  exact (Nat.pos_iff_ne_zero.mp hN) (by exact_mod_cast this.symm)

theorem zero_function_lowEnergy (N v X : ℕ) :
    Green241Fourier.lowEnergy N v X 0 = 0 :=
  Green241Fourier.lowEnergy_zero N v X

/-- Grow trap: without a positive mass hypothesis, a positive Theorem 12
lower bound is false for `f = 0`. -/
theorem thm12_needs_mass {N v X : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : δ < 1) :
    ¬ ((1 / 7) * (N : ℝ) ^ 4 * (1 - δ) ≤
        Green241Fourier.lowEnergy N v X 0) := by
  rw [zero_function_lowEnergy]
  have hNℝ : (0 : ℝ) < N := by exact_mod_cast hN
  have : 0 < (1 / 7) * (N : ℝ) ^ 4 * (1 - δ) := by positivity
  linarith

/-- Exact remaining implication from a completed Theorem 12 ledger to
Green's `(7/2)^{1/3}` bound: the §6 interval assembly that consumes
Lemma 16, an auxiliary interval of length `u`, and the parameter
choice `u,v,X`.  This is a named premise, not a proved theorem. -/
def GreenB3IntervalAssembly : Prop :=
  (∀ (N v X : ℕ) (_ : NeZero (2 * N + v)) (f : ZMod (2 * N + v) → ℂ),
      0 < N → 0 < v → 4 ∣ v → 0 < X → 2 * X < 2 * N + v →
      SupportedMass N v f →
      (1 / 7) * (N : ℝ) ^ 4 * (1 - 2048 * thm12Error N v X) ≤
        Green241Fourier.lowEnergy N v X f) →
    Erdos241Counting.GreenWhiteInput (4 / 7)

theorem thm12_ledger :
    ∀ (N v X : ℕ) (_ : NeZero (2 * N + v)) (f : ZMod (2 * N + v) → ℂ),
      0 < N → 0 < v → 4 ∣ v → 0 < X → 2 * X < 2 * N + v →
      SupportedMass N v f →
      (1 / 7) * (N : ℝ) ^ 4 * (1 - 2048 * thm12Error N v X) ≤
        Green241Fourier.lowEnergy N v X f :=
  fun _N _v _X _ _f hN hv hv4 hX hX2 hf =>
    thm12_unconditional hN hv hv4 hX hX2 hf

/-- Conditional B₃ bound: Theorem 12 is discharged; the remaining
input is the named §6 interval assembly. -/
theorem green_b3_upper_bound_of_assembly
    (hB3 : GreenB3IntervalAssembly) :
    Erdos241Counting.GreenWhiteInput (4 / 7) :=
  hB3 thm12_ledger

end

end Green241Assembly

#print axioms Green241Assembly.H_eq_one_on_Icc
#print axioms Green241Assembly.H_eq_one_on_Icc_shift_quarter
#print axioms Green241Assembly.H_shift_quarter_fails_left_edge
#print axioms Green241Assembly.H_shift_quarter_fails_left_edge_nat
#print axioms Green241Assembly.sum_f_mul_H_eq_N
#print axioms Green241Assembly.polarised_parseval_fhat
#print axioms Green241Assembly.eq19_mass
#print axioms Green241Assembly.norm_fhat_HShift
#print axioms Green241Assembly.eq19_triangle
#print axioms Green241Assembly.lemma9_greenI
#print axioms Green241Assembly.fhat_greenH_zero_le
#print axioms Green241Assembly.lemma8_green
#print axioms Green241Assembly.lemma10_greenH
#print axioms Green241Assembly.tail_bound
#print axioms Green241Assembly.low_pairing_lower
#print axioms Green241Assembly.eq23_ptilde
#print axioms Green241Assembly.eq24_of_smoothing
#print axioms Green241Assembly.thm6_of_smoothing
#print axioms Green241Assembly.thm12_fourth
#print axioms Green241Assembly.thm12_unconditional
#print axioms Green241Assembly.thm12_ledger
#print axioms Green241Assembly.supportedMass_zero_fails
#print axioms Green241Assembly.zero_function_lowEnergy
#print axioms Green241Assembly.thm12_needs_mass
#print axioms Green241Assembly.green_b3_upper_bound_of_assembly

