import Tighten

/-!
# Erdős #539: sharpened separated-suspension upper constant

The construction of Schmitt et al. / ProofCouncil (arXiv:2607.09474, Appendix A)
is unchanged. We retain the distinct ordinary-difference and positive-difference
budgets and improve the size estimate at large scale. The literal zero-inclusive
endpoint composes the previous cofactor transfer. No historical priority or
exact multiplicative-order claim.
-/
open Finset
namespace Erdos539Upper

theorem gadget_size99 (s W : ℕ) (hW : 100 ≤ W) :
    (99 / 100 : ℝ) ^ (2 ^ s) * (W : ℝ) ^ (4 * 2 ^ s - 1) ≤ (gadget s W).card := by
  have hW1 : 1 ≤ W := by omega
  induction s with
  | zero =>
      rw [gadget_zero]
      have hW' : (100 : ℝ) ≤ W := by exact_mod_cast hW
      have h := baseSet_card_ge W hW1
      have hcast : (W : ℝ) * ((W : ℝ) ^ 2 + 1 - W) ≤ (baseSet W).card := by
        have hle : W ≤ W ^ 2 + 1 := by nlinarith [hW1]
        have := (Nat.cast_le (α := ℝ)).mpr h
        push_cast [Nat.cast_sub hle] at this
        convert this using 2
      norm_num
      refine le_trans ?_ hcast
      nlinarith [mul_nonneg (sq_nonneg (W : ℝ))
        (show (0 : ℝ) ≤ (W : ℝ) / 100 - 1 by linarith)]
  | succ s ih =>
      set M := Classical.choose (exists_separation (gadget s W)) with hMdef
      set t := 2 ^ s with htdef
      have ht : 1 ≤ t := Nat.one_le_two_pow
      have hexp1 : 4 * 2 ^ (s + 1) - 1 = 1 + 2 * (4 * t - 1) := by
        rw [pow_succ]; omega
      have hpowW1 : (W : ℝ) ^ (4 * 2 ^ (s + 1) - 1) = W * ((W : ℝ) ^ (4 * t - 1)) ^ 2 := by
        rw [hexp1, pow_add, pow_mul]
        ring
      have hpow99 : (99 / 100 : ℝ) ^ (2 ^ (s + 1)) = ((99 / 100) ^ t) ^ 2 := by
        rw [pow_succ, ← pow_mul]
      have hcard_nat : (gadget (s + 1) W).card =
          W * (gadget s W).card * (gadget s W).card := by
        rw [gadget_succ]
        exact suspSet_card W M _
      rw [hcard_nat]
      have hcard : ((W * (gadget s W).card * (gadget s W).card : ℕ) : ℝ) =
          W * ((gadget s W).card : ℝ) ^ 2 := by push_cast; ring
      rw [hcard, hpowW1, hpow99]
      have hm' : (99 / 100 : ℝ) ^ t * (W : ℝ) ^ (4 * t - 1) ≤ (gadget s W).card := ih
      calc ((99 / 100) ^ t) ^ 2 * (W * ((W : ℝ) ^ (4 * t - 1)) ^ 2)
          = W * ((99 / 100 : ℝ) ^ t * (W : ℝ) ^ (4 * t - 1)) ^ 2 := by ring
        _ ≤ W * ((gadget s W).card : ℝ) ^ 2 := by gcongr

lemma base_pos_three_thirds (W : ℕ) (hW : 3 ≤ W) :
    ((posDiff (gadget 0 W)).card : ℝ) ≤ 10 / 3 * (W : ℝ) ^ 2 := by
  rw [gadget_zero]
  have h := baseSet_posDiff_card_le W (by omega : 1 ≤ W)
  have hcast : ((posDiff (baseSet W)).card : ℝ) ≤ 3 * (W : ℝ) ^ 2 + 2 := by exact_mod_cast h
  have hW' : (3 : ℝ) ≤ W := by exact_mod_cast hW
  have hmul := mul_nonneg (show (0:ℝ) ≤ W-3 by linarith)
    (show (0:ℝ) ≤ W+3 by linarith)
  have hw2 : 9 ≤ (W : ℝ)^2 := by nlinarith [hmul]
  have htwo : (2:ℝ) ≤ (W:ℝ)^2 / 3 :=
    (le_div_iff₀ (by norm_num : (0:ℝ) < 3)).mpr
      ((by norm_num : (2:ℝ)*3 ≤ 9).trans hw2)
  calc
    _ ≤ 3 * (W:ℝ)^2 + 2 := hcast
    _ ≤ 3 * (W:ℝ)^2 + (W:ℝ)^2 / 3 := add_le_add (le_refl _) htwo
    _ = 10 / 3 * (W:ℝ)^2 := by ring

lemma coefficient_slack {t : ℕ} (ht : 2 ≤ t) :
    (8 : ℝ)^t ≤ (4/25) * ((5:ℝ)^t)^2 := by
  have hp : ((5:ℝ)^t)^2 = (25:ℝ)^t := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [hp, ← Nat.sub_add_cancel ht, pow_add, pow_add]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) (by norm_num : (8:ℝ) ≤ 25) (t-2)
  norm_num at *
  nlinarith [show (0:ℝ) ≤ (25:ℝ)^(t-2) by positivity]

theorem gadget_pos_five (s W : ℕ) (hW : 3 ≤ W) :
    ((posDiff (gadget s W)).card : ℝ) ≤
      (4 / 5) * 5 ^ (2 ^ s) * (W : ℝ) ^ (2 * 2 ^ s) := by
  have hW1 : 1 ≤ W := by omega
  have hW2 : 2 ≤ W := by omega
  induction s with
  | zero =>
      have h := base_pos_three_thirds W hW
      norm_num
      linarith [sq_nonneg (W : ℝ)]
  | succ s ih =>
      set M := Classical.choose (exists_separation (gadget s W)) with hMdef
      have hM := Classical.choose_spec (exists_separation (gadget s W))
      set t := 2 ^ s with htdef
      have ht : 1 ≤ t := Nat.one_le_two_pow
      have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW1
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
      have hWpow2 : (W : ℝ) ^ (2 * 2 ^ (s + 1)) = ((W : ℝ) ^ (2 * t)) ^ 2 := by
        rw [pow_succ, show 2 * (2^s * 2) = (2 * t) * 2 by rw [htdef]; ring, pow_mul]
      have hpow5 : (5 : ℝ) ^ (2 ^ (s + 1)) = (5 ^ t) ^ 2 := by
        rw [pow_succ, ← pow_mul]
      have hr' : ((diffSet (gadget s W)).card : ℝ) ≤
          (1 / 2) * 8 ^ t * (W : ℝ) ^ (4 * t - 1) := (gadget_bounds_tight s W hW2).2.2
      have hWpow : (W : ℝ) ^ (4 * t - 1) * (W - 1) ≤ ((W : ℝ) ^ (2 * t)) ^ 2 := by
        have he : ((W : ℝ) ^ (2 * t)) ^ 2 = (W : ℝ) ^ (4 * t - 1) * W := by
          rw [← pow_mul, show 2 * t * 2 = (4 * t - 1) + 1 by omega, pow_succ]
        rw [he]
        have hnn : (0 : ℝ) ≤ (W : ℝ) ^ (4 * t - 1) := by positivity
        nlinarith [hnn, hW']
      have hcross : 2 * ((W : ℝ) - 1) * (diffSet (gadget s W)).card ≤
          (8 : ℝ)^t * ((W : ℝ)^(2*t))^2 := by
        calc
          _ ≤ 2 * ((W : ℝ) - 1) * ((1 / 2) * 8 ^ t * (W : ℝ) ^ (4 * t - 1)) :=
            mul_le_mul_of_nonneg_left hr' (by linarith)
          _ = (8 : ℝ)^t * ((W : ℝ)^(4*t-1) * (W-1)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hWpow (by positivity)
      refine hcast.trans ?_
      rw [hWpow2, hpow5]
      by_cases hs : s = 0
      · subst s
        have hbase := base_pos_three_thirds W hW
        have hsq : ((posDiff (gadget 0 W)).card : ℝ)^2 ≤
            (10/3 * (W:ℝ)^2)^2 := sq_le_sq' (by linarith [show (0:ℝ) ≤ (10/3:ℝ)*(W:ℝ)^2 by positivity,
          show (0:ℝ) ≤ ((posDiff (gadget 0 W)).card : ℝ) by positivity]) hbase
        norm_num [htdef] at hcross ⊢
        nlinarith only [hsq, hcross, sq_nonneg ((W:ℝ)^2)]
      · have ht2 : 2 ≤ t := by
          rw [htdef]
          cases s with
          | zero => contradiction
          | succ k =>
              rw [pow_succ]
              have hp : 1 ≤ 2^k := Nat.one_le_two_pow
              omega
        have hcoef := coefficient_slack ht2
        have hq' : ((posDiff (gadget s W)).card : ℝ) ≤
            (4/5) * 5^t * (W:ℝ)^(2*t) := ih
        have hsq := sq_le_sq' (by linarith [show (0:ℝ) ≤ (4/5:ℝ)*5^t*(W:ℝ)^(2*t) by positivity,
          show (0:ℝ) ≤ ((posDiff (gadget s W)).card : ℝ) by positivity] :
          -((4/5:ℝ)*5^t*(W:ℝ)^(2*t)) ≤ ((posDiff (gadget s W)).card : ℝ)) hq'
        have hh := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ((W:ℝ)^(2*t)))
        nlinarith only [hsq, hcross, hh]

theorem scalar_sharper {L t u : ℝ} (hu2 : u ^ 2 = L)
    (h1 : 13 / 5 * t ≤ u) (h2 : u < 26 / 5 * t) (ht : 32 ≤ t) :
    413 / 250 * t + 2 * t * ((L + t / 50) / (4 * t - 1))
      ≤ L / 2 + 39 / 40 * u := by
  have hden : (0 : ℝ) < 4 * t - 1 := by linarith
  have key : (413 / 250 * t - (L / 2 + 39 / 40 * u)) * (4 * t - 1)
      + 2 * t * (L + t / 50) ≤ 0 := by
    nlinarith only [mul_nonneg (show (0 : ℝ) ≤ u - 13/5*t by linarith)
        (show (0 : ℝ) ≤ 26/5*t - u by linarith),
      mul_nonneg (show (0:ℝ) ≤ t-32 by linarith) (show (0:ℝ) ≤ t by linarith),
      hu2, h2, ht]
  have heq : 413 / 250 * t + 2 * t * ((L + t / 50) / (4 * t - 1)) - (L / 2 + 39 / 40 * u)
      = ((413 / 250 * t - (L / 2 + 39 / 40 * u)) * (4 * t - 1) + 2 * t * (L + t / 50))
        / (4 * t - 1) := by
    have hdne : (4 * t - 1 : ℝ) ≠ 0 := ne_of_gt hden
    rw [eq_div_iff hdne, sub_mul, add_mul,
      mul_assoc (2 * t) ((L + t / 50) / (4 * t - 1)) (4 * t - 1),
      div_mul_cancel₀ _ hdne]
    ring
  have hnonpos := div_nonpos_of_nonpos_of_nonneg key hden.le
  linarith [heq ▸ hnonpos]

theorem exp_add_one_le_exp_add_milli {x : ℝ} (hx : 12 ≤ x) :
    Real.exp x + 1 ≤ Real.exp (x + 1 / 1000) := by
  have h1 : (1000 : ℝ) ≤ Real.exp x := by
    have h2 : Real.exp 12 ≤ Real.exp x := Real.exp_le_exp.mpr hx
    have h3 : (4096 : ℝ) ≤ Real.exp 12 := by
      have h4 : Real.exp 12 = (Real.exp 1) ^ 12 := by
        rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      rw [h4]
      calc (4096 : ℝ) = 2 ^ 12 := by norm_num
        _ ≤ (Real.exp 1) ^ 12 :=
            pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
    linarith
  have h5 : (1 : ℝ) / 1000 + 1 ≤ Real.exp (1 / 1000) := Real.add_one_le_exp _
  rw [Real.exp_add]
  nlinarith [Real.exp_pos x, h1, h5,
    mul_nonneg (show (0:ℝ) ≤ Real.exp x - 1000 by linarith)
      (show (0:ℝ) ≤ Real.exp (1/1000)-1-1/1000 by linarith)]

lemma log_five_le : Real.log 5 ≤ 33 / 20 := by
  have h : Real.log 5 = 2 * Real.log 2 + Real.log (5/4) := by
    calc
      Real.log 5 = Real.log ((2:ℝ)^2*(5/4)) := by norm_num
      _ = Real.log ((2:ℝ)^2) + Real.log (5/4) :=
        Real.log_mul (by norm_num) (by norm_num)
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)
  rw [h]
  linarith [Real.log_two_lt_d9]

theorem erdos539_sqrtlog_upper_thirty_nine_fortieths_eventually :
    ∃ N : ℕ, ∀ n ≥ N,
      (cofactorThreshold n : ℝ) ≤
        Real.sqrt n * Real.exp (39 / 40 * Real.sqrt (Real.log n)) := by
  refine ⟨⌈Real.exp 40000⌉₊, fun n hn => ?_⟩
  set L := Real.log (n : ℝ) with hLdef
  have hnR : Real.exp 40000 ≤ n := by
    calc Real.exp 40000 ≤ (⌈Real.exp 40000⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ n := by exact_mod_cast hn
  have hnRpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos 40000) hnR
  have hL : 40000 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hnRpos]
    exact hnR
  set u := Real.sqrt L with hudef
  have hu2 : u ^ 2 = L := Real.sq_sqrt (by linarith)
  have hunn : (0 : ℝ) ≤ u := Real.sqrt_nonneg L
  have hu200 : (200 : ℝ) ≤ u := by
    by_contra hcon
    have hcon : u < 200 := lt_of_not_ge hcon
    nlinarith [mul_pos (show (0 : ℝ) < 200 - u by linarith)
      (show (0 : ℝ) < 200 + u by linarith), hu2, hL]
  -- depth: `13t/5 ≤ u < 26t/5` for `t = 2 ^ s`
  obtain ⟨s, ht_le, ht_lt⟩ := exists_depth (show (1 : ℝ) ≤ L / (169/25) by linarith)
  have hsqrt9 : Real.sqrt (L / (169/25)) = u / (13/5) := by
    have h : L / (169/25) = (u / (13/5)) ^ 2 := by
      rw [div_pow, hu2]
      norm_num
    rw [h, Real.sqrt_sq (by positivity)]
  rw [hsqrt9] at ht_le ht_lt
  set t : ℕ := 2 ^ s with htdef
  have htcast : (t : ℝ) = (2 : ℝ) ^ s := by rw [htdef]; push_cast; ring
  have h3t : 13 / 5 * (t : ℝ) ≤ u := by rw [htcast]; linarith [ht_le]
  have hu6 : u < 26 / 5 * (t : ℝ) := by rw [htcast]; linarith [ht_lt]
  have htR : (32 : ℝ) ≤ t := by linarith [hu200, hu6]
  have ht1 : 1 ≤ t := by
    have h : (1 : ℝ) ≤ t := by linarith [htR]
    exact_mod_cast h
  have hden : (0 : ℝ) < 4 * t - 1 := by linarith
  -- exact scale
  set x : ℝ := (L + t / 50) / (4 * t - 1) with hxdef
  have hx4 : 12 ≤ x := by
    rw [hxdef, le_div_iff₀ hden]
    have hLge : 169 / 25 * (t : ℝ) ^ 2 ≤ L := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ u - 13/5 * t by linarith)
        (show (0 : ℝ) ≤ u + 13/5 * t by linarith), hu2]
    nlinarith [hLge, htR]
  set W : ℕ := ⌈Real.exp x⌉₊ with hWdef
  have hexp_pos : (0 : ℝ) < Real.exp x := Real.exp_pos _
  have hWge : Real.exp x ≤ W := Nat.le_ceil _
  have hW100 : 100 ≤ W := by
    have hxexp : Real.exp 12 ≤ Real.exp x := Real.exp_le_exp.mpr hx4
    have heq : Real.exp 12 = (Real.exp 1)^12 := by
      rw [show (12:ℝ) = ((12:ℕ):ℝ)*1 by norm_num, Real.exp_nat_mul]
    have hpow : (2:ℝ)^12 ≤ (Real.exp 1)^12 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
    have hR : (100:ℝ) ≤ W := by rw [heq] at hxexp; norm_num at hpow; linarith
    exact_mod_cast hR
  have hWle : (W : ℝ) ≤ Real.exp (x + 1 / 1000) := by
    have h1 : (W : ℝ) ≤ Real.exp x + 1 :=
      (Nat.ceil_lt_add_one hexp_pos.le).le
    exact le_trans h1 (exp_add_one_le_exp_add_milli hx4)
  have hm := gadget_size99 s W hW100
  have hq := gadget_pos_five s W (by omega : 3 ≤ W)
  -- the gadget has at least `n` points
  have hm_ge : (n : ℝ) ≤ (gadget s W).card := by
    refine le_trans ?_ hm
    have hhalf : Real.exp (-(t : ℝ)/50) ≤ (99 / 100 : ℝ) ^ (2 ^ s) := by
      rw [← htdef, show (-(t : ℝ)/50) = t * (-(1/50)) by ring, Real.exp_nat_mul]
      apply pow_le_pow_left₀ (Real.exp_nonneg _)
      rw [Real.exp_neg]
      have hbase : (100 / 99:ℝ) ≤ Real.exp (1/50) := by
        linarith [Real.add_one_le_exp (1/50 : ℝ)]
      have h := (inv_le_inv₀ (Real.exp_pos (1/50)) (by norm_num : (0 : ℝ) < 100/99)).mpr hbase
      norm_num at h ⊢
      exact h
    have hWpow : Real.exp (L + t / 50) ≤ (W : ℝ) ^ (4 * 2 ^ s - 1) := by
      have hcast41 : ((4 * t - 1 : ℕ) : ℝ) = 4 * t - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 4 * t)]
        push_cast
        ring
      have hexp_eq : ((4 * t - 1 : ℕ) : ℝ) * x = L + t / 50 := by
        rw [hcast41, hxdef]
        exact mul_div_cancel₀ _ (ne_of_gt hden)
      rw [← hexp_eq, Real.exp_nat_mul, ← htdef]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) hWge _
    calc (n : ℝ) = Real.exp (-(t : ℝ)/50) * Real.exp (L + t / 50) := by
          rw [← Real.exp_add, show -(t : ℝ)/50 + (L + t / 50) = L by ring,
            hLdef, Real.exp_log hnRpos]
      _ ≤ (99 / 100 : ℝ) ^ (2 ^ s) * (W : ℝ) ^ (4 * 2 ^ s - 1) :=
          mul_le_mul hhalf hWpow (Real.exp_nonneg _) (by positivity)
  -- the gadget has few positive differences
  have hq_le : ((posDiff (gadget s W)).card : ℝ) ≤
      Real.exp (L / 2 + 39 / 40 * u) := by
    refine le_trans hq ?_
    have h8 : (4 / 5 : ℝ) * 5 ^ (2 ^ s) ≤ Real.exp (33 / 20 * t) := by
      have h8le : (5 : ℝ) ≤ Real.exp (33 / 20) := by
        have h := Real.exp_le_exp.mpr log_five_le
        rwa [Real.exp_log (by norm_num : (0 : ℝ) < 5)] at h
      have hpow : (5 : ℝ) ^ t ≤ Real.exp (33 / 20 * t) := by
        rw [show (33 : ℝ) / 20 * t = t * (33 / 20) by ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) h8le _
      rw [← htdef]
      have hnn : (0 : ℝ) ≤ (5 : ℝ) ^ t := by positivity
      linarith [hpow, hnn]
    have hWpow : (W : ℝ) ^ (2 * 2 ^ s) ≤ Real.exp (2 * t * (x + 1 / 1000)) := by
      rw [show (2 : ℝ) * t * (x + 1 / 1000) =
          ((2 * t : ℕ) : ℝ) * (x + 1 / 1000) by push_cast; ring,
        Real.exp_nat_mul, ← htdef]
      exact pow_le_pow_left₀ (by positivity) hWle _
    calc (4 / 5 : ℝ) * 5 ^ (2 ^ s) * (W : ℝ) ^ (2 * 2 ^ s)
        ≤ Real.exp (33 / 20 * t) * Real.exp (2 * t * (x + 1 / 1000)) :=
          mul_le_mul h8 hWpow (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (413 / 250 * t + 2 * t * x) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (L / 2 + 39 / 40 * u) := by
          apply Real.exp_le_exp.mpr
          rw [hxdef]
          exact scalar_sharper hu2 h3t hu6 htR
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
    _ ≤ Real.exp (L / 2 + 39 / 40 * u) := hq_le
    _ = Real.sqrt n * Real.exp (39 / 40 * Real.sqrt (Real.log n)) := by
        rw [Real.exp_add, Real.exp_half, hLdef, Real.exp_log hnRpos, hudef]


#print axioms gadget_size99
#print axioms gadget_pos_five
#print axioms scalar_sharper
#print axioms erdos539_sqrtlog_upper_thirty_nine_fortieths_eventually

end Erdos539Upper
