import Upper

/-!
# Erdős #539 — tightening the upper-bound constant from `9` to `7/5`

`Upper.lean` proves `h(n) ≤ √n · exp(9·√(log n))` for `n ≥ 3`, with
deliberately crude constants: base-strip counts `16W²`/`16W³`, gadget
coefficient `32^t`, depth `t ≈ √(log n)`, scale
`W = ⌈exp(log n / (4t) + 1)⌉` with a factor-`2` ceiling loss.

This file tightens every one of those losses, keeping the same
construction (Schmitt et al., ProofCouncil arXiv:2607.09474,
Appendix A — no novelty or priority claimed):

* base strip: `|posDiff| ≤ 3W² + 2 ≤ 4W²` (`W ≥ 2`) and
  `|diffSet| ≤ (2W² + 1)(2W - 1) ≤ 4W³` (in `Bounds.lean`);
* gadget coefficient `32^t → 8^t`: the induction
  `b ↦ b² + 2c`, `c ↦ 2c²` closes at `b = c = (1/2)·8^t` since
  `(1/4)·64^t + 8^t ≤ (1/2)·64^t` for `t ≥ 1`;
* depth `3t ≤ √(log n) < 6t` (not `t ≈ √(log n)`): with
  `α = t / √(log n) ∈ (1/6, 1/3]` the scalar excess is
  `≈ 2.8α + 1/(8α) ≤ 1.31`, minimized away from `α = 1`;
* exact scale `W = ⌈exp((L + t)/(4t - 1))⌉`, `L = log n`, so the size
  constraint `(1/2)^t · W^(4t-1) ≥ n` is met with equality up to
  `log 2 ≤ 1`, and the ceiling costs only `exp(1/10)` since
  `(L + t)/(4t - 1) ≥ 4`.

Result: eventually `h(n) ≤ √n · exp((7/5)·√(log n))`, hence also with
`3/2`.  With the `c = 1/64` lower bound of PR #432 (sharpening
Nistal), the eventual constant gap is `[1/64, 7/5]`.  The exact order
of `h(n)` and the best exponent constant remain open; this does not
solve Erdős #539.
-/

open Finset

namespace Erdos539Upper

/-- Tightened iterated gadget estimate: coefficient `8^t` in place of
`32^t`, for `W ≥ 2`.  Same induction as `gadget_bounds`, with the
sharper base counts `|posDiff| ≤ 4W²`, `|diffSet| ≤ 4W³`. -/
theorem gadget_bounds_tight (s W : ℕ) (hW : 2 ≤ W) :
    (1 / 2 : ℝ) ^ (2 ^ s) * (W : ℝ) ^ (4 * 2 ^ s - 1) ≤ (gadget s W).card ∧
    ((posDiff (gadget s W)).card : ℝ) ≤
      (1 / 2) * 8 ^ (2 ^ s) * (W : ℝ) ^ (2 * 2 ^ s) ∧
    ((diffSet (gadget s W)).card : ℝ) ≤
      (1 / 2) * 8 ^ (2 ^ s) * (W : ℝ) ^ (4 * 2 ^ s - 1) := by
  have hW1 : 1 ≤ W := by omega
  induction s with
  | zero =>
      rw [gadget_zero]
      have hW' : (2 : ℝ) ≤ W := by exact_mod_cast hW
      refine ⟨?_, ?_, ?_⟩
      · have h := baseSet_card_ge W hW1
        have hcast : (W : ℝ) * ((W : ℝ) ^ 2 + 1 - W) ≤ (baseSet W).card := by
          have hle : W ≤ W ^ 2 + 1 := by nlinarith [hW1]
          have := (Nat.cast_le (α := ℝ)).mpr h
          push_cast [Nat.cast_sub hle] at this
          convert this using 2
        have heq : (1 / 2 : ℝ) ^ (2 ^ 0) * (W : ℝ) ^ (4 * 2 ^ 0 - 1) =
            (1 / 2) * (W : ℝ) ^ 3 := by norm_num
        rw [heq]
        have hpoly : (1 / 2 : ℝ) * (W : ℝ) ^ 3 ≤ W * ((W : ℝ) ^ 2 + 1 - W) := by
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ W / 2 by linarith)
            (sq_nonneg ((W : ℝ) - 1)), hW']
        exact le_trans hpoly hcast
      · have h := baseSet_posDiff_card_le W hW1
        have hcast : ((posDiff (baseSet W)).card : ℝ) ≤ 3 * (W : ℝ) ^ 2 + 2 := by
          exact_mod_cast h
        have heq : (1 / 2 : ℝ) * 8 ^ (2 ^ 0) * (W : ℝ) ^ (2 * 2 ^ 0) =
            4 * (W : ℝ) ^ 2 := by norm_num
        rw [heq]
        have hWsq : (4 : ℝ) ≤ (W : ℝ) ^ 2 := by
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ W - 2 by linarith)
            (show (0 : ℝ) ≤ W + 2 by linarith)]
        exact hcast.trans (by linarith [hWsq])
      · have h := baseSet_diffSet_card_le W hW1
        have heq : (1 / 2 : ℝ) * 8 ^ (2 ^ 0) * (W : ℝ) ^ (4 * 2 ^ 0 - 1) =
            4 * (W : ℝ) ^ 3 := by norm_num
        rw [heq]
        exact h
  | succ s ih =>
      obtain ⟨hm, hq, hr⟩ := ih
      set M := Classical.choose (exists_separation (gadget s W)) with hMdef
      have hM := Classical.choose_spec (exists_separation (gadget s W))
      set t := 2 ^ s with htdef
      have ht : 1 ≤ t := Nat.one_le_two_pow
      have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW1
      have hexp1 : 4 * 2 ^ (s + 1) - 1 = 1 + 2 * (4 * t - 1) := by
        rw [pow_succ]; omega
      have hexp2 : 2 * 2 ^ (s + 1) = 2 * (2 * t) := by rw [pow_succ]; ring
      have hpowW1 : (W : ℝ) ^ (4 * 2 ^ (s + 1) - 1) = W * ((W : ℝ) ^ (4 * t - 1)) ^ 2 := by
        rw [hexp1, pow_add, pow_mul]
        ring
      have hpow8 : (8 : ℝ) ^ (2 ^ (s + 1)) = (8 ^ t) ^ 2 := by
        rw [pow_succ, ← pow_mul]
      have hpowhalf : (1 / 2 : ℝ) ^ (2 ^ (s + 1)) = ((1 / 2) ^ t) ^ 2 := by
        rw [pow_succ, ← pow_mul]
      refine ⟨?_, ?_, ?_⟩
      · -- size
        have hcard_nat : (gadget (s + 1) W).card =
            W * (gadget s W).card * (gadget s W).card := by
          rw [gadget_succ]
          exact suspSet_card W M _
        rw [hcard_nat]
        have hcard : ((W * (gadget s W).card * (gadget s W).card : ℕ) : ℝ) =
            W * ((gadget s W).card : ℝ) ^ 2 := by push_cast; ring
        rw [hcard, hpowW1, hpowhalf]
        have hm' : (1 / 2 : ℝ) ^ t * (W : ℝ) ^ (4 * t - 1) ≤ (gadget s W).card := hm
        have hnn : (0 : ℝ) ≤ (1 / 2) ^ t * (W : ℝ) ^ (4 * t - 1) := by positivity
        calc ((1 / 2) ^ t) ^ 2 * (W * ((W : ℝ) ^ (4 * t - 1)) ^ 2)
            = W * ((1 / 2) ^ t * (W : ℝ) ^ (4 * t - 1)) ^ 2 := by ring
          _ ≤ W * ((gadget s W).card : ℝ) ^ 2 := by
              gcongr
      · -- positive differences
        have hnat : (posDiff (gadget (s + 1) W)).card ≤
            (posDiff (gadget s W)).card * (posDiff (gadget s W)).card +
              2 * (W - 1) * (diffSet (gadget s W)).card := by
          rw [gadget_succ]
          exact suspSet_posDiff_card_le hM
        have hcast : ((posDiff (gadget (s + 1) W)).card : ℝ) ≤
            ((posDiff (gadget s W)).card : ℝ) ^ 2 +
              2 * ((W : ℝ) - 1) * (diffSet (gadget s W)).card := by
          have := (Nat.cast_le (α := ℝ)).mpr hnat
          push_cast at this
          have hWsub : ((W - 1 : ℕ) : ℝ) = (W : ℝ) - 1 := by
            rw [Nat.cast_sub hW1]; simp
          rw [hWsub] at this
          convert this using 1; ring
        refine hcast.trans ?_
        have hWpow2 : (W : ℝ) ^ (2 * 2 ^ (s + 1)) = ((W : ℝ) ^ (2 * t)) ^ 2 := by
          rw [hexp2, show 2 * (2 * t) = (2 * t) * 2 by ring, pow_mul]
        rw [hWpow2, hpow8]
        have hq' : ((posDiff (gadget s W)).card : ℝ) ≤
            (1 / 2) * 8 ^ t * (W : ℝ) ^ (2 * t) := hq
        have hr' : ((diffSet (gadget s W)).card : ℝ) ≤
            (1 / 2) * 8 ^ t * (W : ℝ) ^ (4 * t - 1) := hr
        have h8t : (4 : ℝ) ≤ 8 ^ t := by
          calc (4 : ℝ) ≤ 8 ^ 1 := by norm_num
            _ ≤ 8 ^ t := by
                apply pow_le_pow_right₀ (by norm_num) ht
        have hWpow : (W : ℝ) ^ (4 * t - 1) * (W - 1) ≤ ((W : ℝ) ^ (2 * t)) ^ 2 := by
          have he : ((W : ℝ) ^ (2 * t)) ^ 2 = (W : ℝ) ^ (4 * t - 1) * W := by
            rw [← pow_mul, show 2 * t * 2 = (4 * t - 1) + 1 by omega, pow_succ]
          rw [he]
          have hnn : (0 : ℝ) ≤ (W : ℝ) ^ (4 * t - 1) := by positivity
          nlinarith [hnn, hW']
        have h8nn : (0 : ℝ) ≤ (8 : ℝ) ^ t := by positivity
        have hAle : (8 : ℝ) ^ t ≤ ((8 : ℝ) ^ t) ^ 2 / 4 := by nlinarith [h8t, h8nn]
        have hprod : ((W : ℝ) ^ (4 * t - 1) * (W - 1)) * (8 : ℝ) ^ t ≤
            ((W : ℝ) ^ (2 * t)) ^ 2 * (((8 : ℝ) ^ t) ^ 2 / 4) :=
          mul_le_mul hWpow hAle h8nn (by positivity)
        nlinarith [sq_le_sq' (by linarith [hq'] : -((1 / 2) * 8 ^ t * (W : ℝ) ^ (2 * t)) ≤
            ((posDiff (gadget s W)).card : ℝ)) hq',
          mul_le_mul_of_nonneg_left hr' (by linarith : (0 : ℝ) ≤ 2 * ((W : ℝ) - 1)),
          hprod]
      · -- ordinary differences
        have hnat : (diffSet (gadget (s + 1) W)).card ≤
            (2 * W - 1) * (diffSet (gadget s W)).card * (diffSet (gadget s W)).card := by
          rw [gadget_succ]
          exact suspSet_diffSet_card_le hW1 M _
        have hcast : ((diffSet (gadget (s + 1) W)).card : ℝ) ≤
            (2 * (W : ℝ) - 1) * ((diffSet (gadget s W)).card : ℝ) ^ 2 := by
          have := (Nat.cast_le (α := ℝ)).mpr hnat
          push_cast at this
          have hsub : ((2 * W - 1 : ℕ) : ℝ) = 2 * (W : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * W)]
            push_cast
            ring
          rw [hsub] at this
          convert this using 1; ring
        refine hcast.trans ?_
        rw [hpowW1, hpow8]
        have hr' : ((diffSet (gadget s W)).card : ℝ) ≤
            (1 / 2) * 8 ^ t * (W : ℝ) ^ (4 * t - 1) := hr
        have hrnn : (0 : ℝ) ≤ ((diffSet (gadget s W)).card : ℝ) := by positivity
        have hboundnn : (0 : ℝ) ≤ (1 / 2) * 8 ^ t * (W : ℝ) ^ (4 * t - 1) := by positivity
        have hsq : ((diffSet (gadget s W)).card : ℝ) ^ 2 ≤
            ((1 / 2) * 8 ^ t * (W : ℝ) ^ (4 * t - 1)) ^ 2 :=
          sq_le_sq' (by linarith) hr'
        have hfactor : (0 : ℝ) ≤ 2 * (W : ℝ) - 1 := by linarith
        calc (2 * (W : ℝ) - 1) * ((diffSet (gadget s W)).card : ℝ) ^ 2
            ≤ (2 * (W : ℝ) - 1) * ((1 / 2) * 8 ^ t * (W : ℝ) ^ (4 * t - 1)) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq hfactor
          _ ≤ (1 / 2) * (8 ^ t) ^ 2 * (W * ((W : ℝ) ^ (4 * t - 1)) ^ 2) := by
              have hnn : (0 : ℝ) ≤ (8 ^ t) ^ 2 * ((W : ℝ) ^ (4 * t - 1)) ^ 2 := by positivity
              nlinarith [hnn, hW']

/-- Scalar optimization: at depth `3t ≤ √(log n) < 6t` and exact scale
`exp((L + t)/(4t - 1))`, the gadget excess over `L/2` is at most
`(7/5)·√L`.  The `23/10 = 21/10 + 1/5` is `log 8 ≤ 21/10` plus the
ceiling loss `2t · (1/10)`. -/
theorem scalar_tight {L t u : ℝ} (hu2 : u ^ 2 = L) (h1 : 3 * t ≤ u)
    (h2 : u < 6 * t) (ht : 3 ≤ t) :
    23 / 10 * t + 2 * t * ((L + t) / (4 * t - 1)) ≤ L / 2 + 7 / 5 * u := by
  have hden : (0 : ℝ) < 4 * t - 1 := by linarith
  have key : (23 / 10 * t - (L / 2 + 7 / 5 * u)) * (4 * t - 1)
      + 2 * t * (L + t) ≤ 0 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ u - 3 * t by linarith)
        (show (0 : ℝ) ≤ 6 * t - u by linarith),
      mul_nonneg (show (0 : ℝ) ≤ u - 3 * t by linarith)
        (show (0 : ℝ) ≤ 11 / 10 * t - 7 / 5 by linarith), hu2, ht]
  have heq : 23 / 10 * t + 2 * t * ((L + t) / (4 * t - 1)) - (L / 2 + 7 / 5 * u)
      = ((23 / 10 * t - (L / 2 + 7 / 5 * u)) * (4 * t - 1) + 2 * t * (L + t))
        / (4 * t - 1) := by
    have hdne : (4 * t - 1 : ℝ) ≠ 0 := ne_of_gt hden
    rw [eq_div_iff hdne, sub_mul, add_mul,
      mul_assoc (2 * t) ((L + t) / (4 * t - 1)) (4 * t - 1),
      div_mul_cancel₀ _ hdne]
    ring
  have hnonpos := div_nonpos_of_nonpos_of_nonneg key hden.le
  linarith [heq ▸ hnonpos]

/-- Ceiling loss at scale `exp x`, `x ≥ 4`: only a factor `exp(1/10)`. -/
theorem exp_add_one_le_exp_add_tenth {x : ℝ} (hx : 4 ≤ x) :
    Real.exp x + 1 ≤ Real.exp (x + 1 / 10) := by
  have h1 : (10 : ℝ) ≤ Real.exp x := by
    have h2 : Real.exp 4 ≤ Real.exp x := Real.exp_le_exp.mpr hx
    have h3 : (16 : ℝ) ≤ Real.exp 4 := by
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      rw [h4]
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 :=
            pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
    linarith
  have h5 : (1 : ℝ) / 10 + 1 ≤ Real.exp (1 / 10) := Real.add_one_le_exp _
  rw [Real.exp_add]
  nlinarith [Real.exp_pos x, h1, h5]

/-- `log 8 ≤ 21/10`, from Mathlib's `log 2` bound. -/
theorem log_eight_le : Real.log 8 ≤ 21 / 10 := by
  have h : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  rw [h]
  have h2 := Real.log_two_lt_d9
  linarith

/-- **Tightened upper bound.**  Eventually
`h(n) ≤ √n · exp((7/5)·√(log n))` for the literal zero-inclusive
Formal Conjectures threshold `h`. -/
theorem erdos539_sqrtlog_upper_seven_fifths_eventually :
    ∃ N : ℕ, ∀ n ≥ N,
      (cofactorThreshold n : ℝ) ≤
        Real.sqrt n * Real.exp (7 / 5 * Real.sqrt (Real.log n)) := by
  refine ⟨⌈Real.exp 144⌉₊, fun n hn => ?_⟩
  set L := Real.log (n : ℝ) with hLdef
  have hnR : Real.exp 144 ≤ n := by
    calc Real.exp 144 ≤ (⌈Real.exp 144⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ n := by exact_mod_cast hn
  have hnRpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos 144) hnR
  have hL : 144 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hnRpos]
    exact hnR
  set u := Real.sqrt L with hudef
  have hu2 : u ^ 2 = L := Real.sq_sqrt (by linarith)
  have hunn : (0 : ℝ) ≤ u := Real.sqrt_nonneg L
  have hu12 : (12 : ℝ) ≤ u := by
    by_contra hcon
    have hcon : u < 12 := lt_of_not_ge hcon
    nlinarith [mul_pos (show (0 : ℝ) < 12 - u by linarith)
      (show (0 : ℝ) < 12 + u by linarith), hu2, hL]
  -- depth: `3t ≤ u < 6t` for `t = 2 ^ s`
  obtain ⟨s, ht_le, ht_lt⟩ := exists_depth (show (1 : ℝ) ≤ L / 9 by linarith)
  have hsqrt9 : Real.sqrt (L / 9) = u / 3 := by
    have h : L / 9 = (u / 3) ^ 2 := by
      rw [div_pow, hu2]
      norm_num
    rw [h, Real.sqrt_sq (by positivity)]
  rw [hsqrt9] at ht_le ht_lt
  set t : ℕ := 2 ^ s with htdef
  have htcast : (t : ℝ) = (2 : ℝ) ^ s := by rw [htdef]; push_cast; ring
  have h3t : 3 * (t : ℝ) ≤ u := by rw [htcast]; linarith [ht_le]
  have hu6 : u < 6 * (t : ℝ) := by rw [htcast]; linarith [ht_lt]
  have htR : (3 : ℝ) ≤ t := by
    have h : (2 : ℝ) < t := by linarith [hu12, hu6]
    have h' : 2 < t := by exact_mod_cast h
    exact_mod_cast (by omega : 3 ≤ t)
  have htpos : (0 : ℝ) < t := by linarith
  have ht1 : 1 ≤ t := by
    have h : (1 : ℝ) ≤ t := by linarith [htR]
    exact_mod_cast h
  have hden : (0 : ℝ) < 4 * t - 1 := by linarith
  -- exact scale
  set x : ℝ := (L + t) / (4 * t - 1) with hxdef
  have hx4 : 4 ≤ x := by
    rw [hxdef, le_div_iff₀ hden]
    have hLge : 9 * (t : ℝ) ^ 2 ≤ L := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ u - 3 * t by linarith)
        (show (0 : ℝ) ≤ u + 3 * t by linarith), hu2]
    nlinarith [hLge, htR]
  set W : ℕ := ⌈Real.exp x⌉₊ with hWdef
  have hexp_pos : (0 : ℝ) < Real.exp x := Real.exp_pos _
  have hWge : Real.exp x ≤ W := Nat.le_ceil _
  have hW2 : 2 ≤ W := by
    have h1 : (1 : ℝ) < W :=
      lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by linarith : (0 : ℝ) < x)) hWge
    have h2 : 1 < W := by exact_mod_cast h1
    omega
  have hWle : (W : ℝ) ≤ Real.exp (x + 1 / 10) := by
    have h1 : (W : ℝ) ≤ Real.exp x + 1 :=
      (Nat.ceil_lt_add_one hexp_pos.le).le
    exact le_trans h1 (exp_add_one_le_exp_add_tenth hx4)
  obtain ⟨hm, hq, _hr⟩ := gadget_bounds_tight s W hW2
  -- the gadget has at least `n` points
  have hm_ge : (n : ℝ) ≤ (gadget s W).card := by
    refine le_trans ?_ hm
    have hhalf : Real.exp (-(t : ℝ)) ≤ (1 / 2 : ℝ) ^ (2 ^ s) := by
      rw [← htdef, show (-(t : ℝ)) = t * (-1) by ring, Real.exp_nat_mul]
      apply pow_le_pow_left₀ (Real.exp_nonneg _)
      rw [Real.exp_neg]
      have h := (inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)).mpr
        Real.exp_one_gt_two.le
      norm_num at h ⊢
      exact h
    have hWpow : Real.exp (L + t) ≤ (W : ℝ) ^ (4 * 2 ^ s - 1) := by
      have hcast41 : ((4 * t - 1 : ℕ) : ℝ) = 4 * t - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 4 * t)]
        push_cast
        ring
      have hexp_eq : ((4 * t - 1 : ℕ) : ℝ) * x = L + t := by
        rw [hcast41, hxdef]
        exact mul_div_cancel₀ _ (ne_of_gt hden)
      rw [← hexp_eq, Real.exp_nat_mul, ← htdef]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) hWge _
    calc (n : ℝ) = Real.exp (-(t : ℝ)) * Real.exp (L + t) := by
          rw [← Real.exp_add, show -(t : ℝ) + (L + t) = L by ring,
            hLdef, Real.exp_log hnRpos]
      _ ≤ (1 / 2 : ℝ) ^ (2 ^ s) * (W : ℝ) ^ (4 * 2 ^ s - 1) :=
          mul_le_mul hhalf hWpow (Real.exp_nonneg _) (by positivity)
  -- the gadget has few positive differences
  have hq_le : ((posDiff (gadget s W)).card : ℝ) ≤
      Real.exp (L / 2 + 7 / 5 * u) := by
    refine le_trans hq ?_
    have h8 : (1 / 2 : ℝ) * 8 ^ (2 ^ s) ≤ Real.exp (21 / 10 * t) := by
      have h8le : (8 : ℝ) ≤ Real.exp (21 / 10) := by
        have h := Real.exp_le_exp.mpr log_eight_le
        rwa [Real.exp_log (by norm_num : (0 : ℝ) < 8)] at h
      have hpow : (8 : ℝ) ^ t ≤ Real.exp (21 / 10 * t) := by
        rw [show (21 : ℝ) / 10 * t = t * (21 / 10) by ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) h8le _
      rw [← htdef]
      have hnn : (0 : ℝ) ≤ (8 : ℝ) ^ t := by positivity
      linarith [hpow, hnn]
    have hWpow : (W : ℝ) ^ (2 * 2 ^ s) ≤ Real.exp (2 * t * (x + 1 / 10)) := by
      rw [show (2 : ℝ) * t * (x + 1 / 10) =
          ((2 * t : ℕ) : ℝ) * (x + 1 / 10) by push_cast; ring,
        Real.exp_nat_mul, ← htdef]
      exact pow_le_pow_left₀ (by positivity) hWle _
    calc (1 / 2 : ℝ) * 8 ^ (2 ^ s) * (W : ℝ) ^ (2 * 2 ^ s)
        ≤ Real.exp (21 / 10 * t) * Real.exp (2 * t * (x + 1 / 10)) :=
          mul_le_mul h8 hWpow (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (23 / 10 * t + 2 * t * x) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (L / 2 + 7 / 5 * u) := by
          apply Real.exp_le_exp.mpr
          rw [hxdef]
          exact scalar_tight hu2 h3t hu6 htR
  -- assemble
  obtain ⟨A, hAcard, hAcof, _hApos⟩ := exists_set_of_gadget (gadget s W)
  have hn_le_A : n ≤ A.card := by
    rw [hAcard]
    exact_mod_cast hm_ge
  obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hn_le_A
  have hnat : cofactorThreshold n ≤ (posDiff (gadget s W)).card :=
    (cofactorThreshold_le hA'card).trans
      ((Finset.card_le_card (cofactors_mono hA'sub)).trans hAcof)
  calc (cofactorThreshold n : ℝ) ≤ ((posDiff (gadget s W)).card : ℝ) := by
        exact_mod_cast hnat
    _ ≤ Real.exp (L / 2 + 7 / 5 * u) := hq_le
    _ = Real.sqrt n * Real.exp (7 / 5 * Real.sqrt (Real.log n)) := by
        rw [Real.exp_add, Real.exp_half, hLdef, Real.exp_log hnRpos, hudef]

/-- Corollary with the rounder constant `3/2`. -/
theorem erdos539_sqrtlog_upper_three_halves_eventually :
    ∃ N : ℕ, ∀ n ≥ N,
      (cofactorThreshold n : ℝ) ≤
        Real.sqrt n * Real.exp (3 / 2 * Real.sqrt (Real.log n)) := by
  obtain ⟨N, hN⟩ := erdos539_sqrtlog_upper_seven_fifths_eventually
  refine ⟨N, fun n hn => (hN n hn).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg n)
  apply Real.exp_le_exp.mpr
  nlinarith [Real.sqrt_nonneg (Real.log (n : ℝ))]

#print axioms gadget_bounds_tight
#print axioms erdos539_sqrtlog_upper_seven_fifths_eventually
#print axioms erdos539_sqrtlog_upper_three_halves_eventually

end Erdos539Upper
