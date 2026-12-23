import Gadget

/-!
# Erdős #539 — base strip bounds and the iterated gadget estimate
-/

open Finset

namespace Erdos539Upper

/-- Base strip size: at least `W * (W² - W + 1)` points (inject the
rectangle `t ∈ [0, W)`, `i ∈ [W, W²]` via `(t, i) ↦ (i, W² + t - i)`). -/
theorem baseSet_card_ge (W : ℕ) (hW : 1 ≤ W) :
    W * (W ^ 2 + 1 - W) ≤ (baseSet W).card := by
  have hcard : (Finset.range W ×ˢ Finset.Icc W (W ^ 2)).card = W * (W ^ 2 + 1 - W) := by
    rw [Finset.card_product, Finset.card_range, Nat.card_Icc]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn
    (fun p : ℕ × ℕ => pt2 p.2 ((W : ℤ) ^ 2 + p.1 - p.2)) ?_ ?_
  · rintro ⟨t, i⟩ hp
    obtain ⟨ht, hi⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at ht
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    show pt2 (i : ℤ) ((W : ℤ) ^ 2 + t - i) ∈ baseSet W
    rw [mem_baseSet]
    simp only [pt2_zero, pt2_one]
    have ht' : (t : ℤ) < W := by exact_mod_cast ht
    have hi1' : (W : ℤ) ≤ i := by exact_mod_cast hi1
    have hi2' : (i : ℤ) ≤ (W : ℤ) ^ 2 := by
      have : i ≤ W ^ 2 := hi2
      exact_mod_cast this
    have hW' : (1 : ℤ) ≤ W := by exact_mod_cast hW
    refine ⟨by positivity, hi2', by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨t, i⟩ _hp ⟨t', i'⟩ _hp' h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [pt2_zero, pt2_one] at h0 h1
    have hi : i = i' := by exact_mod_cast h0
    have ht : t = t' := by
      have : (t : ℤ) = t' := by linarith [h0, h1]
      exact_mod_cast this
    simp [ht, hi]

/-- Base strip positive differences: on an axis, or both coordinates
positive with sum at most `W - 1`.  The counting bound is
`(W² + 1) + (W² + 1) + W² = 3W² + 2` (sharpened from the crude
`16W²` used for the first `C = 9` bound; see `Tighten.lean`). -/
theorem baseSet_posDiff_card_le (W : ℕ) (hW : 1 ≤ W) :
    (posDiff (baseSet W)).card ≤ 3 * W ^ 2 + 2 := by
  set A₁ := (Finset.Icc 0 ((W : ℤ) ^ 2)).image (fun a => pt2 a 0) with hA₁
  set A₂ := (Finset.Icc 0 ((W : ℤ) ^ 2)).image (fun a => pt2 0 a) with hA₂
  set A₃ := (Finset.range W ×ˢ Finset.range W).image
    (fun p : ℕ × ℕ => pt2 p.1 p.2) with hA₃
  have hsub : posDiff (baseSet W) ⊆ A₁ ∪ A₂ ∪ A₃ := by
    intro u hu
    rw [mem_posDiff] at hu
    obtain ⟨x, hx, y, hy, rfl⟩ := hu
    rw [mem_baseSet] at hx hy
    obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ := hx
    obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ := hy
    set a := max (x 0 - y 0) 0 with ha
    set b := max (x 1 - y 1) 0 with hb
    have hpoint : (fun i => max (x i - y i) 0) = pt2 a b := eq_pt2 _
    rw [hpoint]
    by_cases ha0 : a = 0
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      rw [ha0, hA₂]
      refine Finset.mem_image.mpr ⟨b, Finset.mem_Icc.mpr ⟨le_max_right _ _, ?_⟩, rfl⟩
      exact max_le (by linarith) (by positivity)
    · by_cases hb0 : b = 0
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        rw [hb0, hA₁]
        refine Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ⟨le_max_right _ _, ?_⟩, rfl⟩
        exact max_le (by linarith) (by positivity)
      · apply Finset.mem_union_right
        have ha_pos : 0 < a := lt_of_le_of_ne (le_max_right _ _) (Ne.symm ha0)
        have hb_pos : 0 < b := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hb0)
        have ha_eq : a = x 0 - y 0 := max_eq_left (by
          by_contra hcon
          have hle : x 0 - y 0 ≤ 0 := (lt_of_not_ge hcon).le
          rw [ha, max_eq_right hle] at ha_pos
          exact lt_irrefl 0 ha_pos)
        have hb_eq : b = x 1 - y 1 := max_eq_left (by
          by_contra hcon
          have hle : x 1 - y 1 ≤ 0 := (lt_of_not_ge hcon).le
          rw [hb, max_eq_right hle] at hb_pos
          exact lt_irrefl 0 hb_pos)
        have hsum : a + b ≤ (W : ℤ) - 1 := by rw [ha_eq, hb_eq]; linarith
        have haW : a < W := by linarith
        have hbW : b < W := by linarith
        rw [hA₃]
        refine Finset.mem_image.mpr ⟨⟨a.toNat, b.toNat⟩, ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_range]
          constructor <;> omega
        · have ha' : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg (le_max_right _ _)
          have hb' : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg (le_max_right _ _)
          simp [ha', hb']
  calc (posDiff (baseSet W)).card ≤ (A₁ ∪ A₂ ∪ A₃).card := Finset.card_le_card hsub
    _ ≤ A₁.card + A₂.card + A₃.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ (W ^ 2 + 1) + (W ^ 2 + 1) + W * W := by
        gcongr
        · refine Finset.card_image_le.trans_eq ?_
          rw [Int.card_Icc]
          have : ((W : ℤ) ^ 2 + 1 - 0).toNat = W ^ 2 + 1 := by
            rw [show (W : ℤ) ^ 2 + 1 - 0 = ((W ^ 2 + 1 : ℕ) : ℤ) by push_cast; ring]
            exact Int.toNat_natCast _
          exact this
        · refine Finset.card_image_le.trans_eq ?_
          rw [Int.card_Icc]
          have : ((W : ℤ) ^ 2 + 1 - 0).toNat = W ^ 2 + 1 := by
            rw [show (W : ℤ) ^ 2 + 1 - 0 = ((W ^ 2 + 1 : ℕ) : ℤ) by push_cast; ring]
            exact Int.toNat_natCast _
          exact this
        · exact Finset.card_image_le.trans_eq (by simp [Finset.card_product])
    _ = 3 * W ^ 2 + 2 := by ring

/-- Base strip ordinary differences, parametrized by first coordinate
and coordinate sum.  The coordinate-sum difference ranges over
`[-(W-1), W-1]`, so the count is at most `(2W² + 1)(2W - 1) ≤ 4W³`
(sharpened from the crude `16W³`; see `Tighten.lean`). -/
theorem baseSet_diffSet_card_le (W : ℕ) (hW : 1 ≤ W) :
    ((diffSet (baseSet W)).card : ℝ) ≤ 4 * (W : ℝ) ^ 3 := by
  set T := (Finset.Icc (-((W : ℤ) ^ 2)) ((W : ℤ) ^ 2) ×ˢ
      Finset.Icc (-((W : ℤ) - 1)) ((W : ℤ) - 1)).image
        (fun p => pt2 p.1 (p.2 - p.1)) with hT
  have hsub : diffSet (baseSet W) ⊆ T := by
    intro u hu
    rw [mem_diffSet] at hu
    obtain ⟨x, hx, y, hy, rfl⟩ := hu
    rw [mem_baseSet] at hx hy
    obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ := hx
    obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ := hy
    have hpoint : x - y = pt2 (x 0 - y 0) ((x 0 + x 1 - (y 0 + y 1)) - (x 0 - y 0)) := by
      rw [eq_pt2 (x - y)]
      simp only [Pi.sub_apply]
      congr 1
      ring
    rw [hpoint, hT]
    refine Finset.mem_image.mpr ⟨⟨x 0 - y 0, x 0 + x 1 - (y 0 + y 1)⟩, ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    have hW' : (1 : ℤ) ≤ W := by exact_mod_cast hW
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hnat : (diffSet (baseSet W)).card ≤ (2 * W ^ 2 + 1) * (2 * W - 1) := by
    calc (diffSet (baseSet W)).card ≤ T.card := Finset.card_le_card hsub
      _ ≤ (2 * W ^ 2 + 1) * (2 * W - 1) := by
          refine Finset.card_image_le.trans ?_
          rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
          have h1 : ((W : ℤ) ^ 2 + 1 - -((W : ℤ) ^ 2)).toNat = 2 * W ^ 2 + 1 := by
            rw [show (W : ℤ) ^ 2 + 1 - -((W : ℤ) ^ 2) = ((2 * W ^ 2 + 1 : ℕ) : ℤ) by
              push_cast; ring]
            exact Int.toNat_natCast _
          have h2 : (((W : ℤ) - 1) + 1 - -((W : ℤ) - 1)).toNat = 2 * W - 1 := by
            rw [show ((W : ℤ) - 1) + 1 - -((W : ℤ) - 1) = ((2 * W - 1 : ℕ) : ℤ) by
              rw [Nat.cast_sub (by omega : 1 ≤ 2 * W)]
              push_cast
              ring]
            exact Int.toNat_natCast _
          rw [h1, h2]
  calc ((diffSet (baseSet W)).card : ℝ)
      ≤ (((2 * W ^ 2 + 1) * (2 * W - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ ≤ 4 * (W : ℝ) ^ 3 := by
        have hsub' : ((2 * W - 1 : ℕ) : ℝ) = 2 * (W : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * W)]
          push_cast
          ring
        push_cast [hsub']
        nlinarith [sq_nonneg ((W : ℝ) - 1), sq_nonneg (W : ℝ)]

/-- The iterated gadget estimate, with `t = 2 ^ s`. -/
theorem gadget_bounds (s W : ℕ) (hW : 1 ≤ W) :
    (1 / 2 : ℝ) ^ (2 ^ s) * (W : ℝ) ^ (4 * 2 ^ s - 1) ≤ (gadget s W).card ∧
    ((posDiff (gadget s W)).card : ℝ) ≤
      (1 / 2) * 32 ^ (2 ^ s) * (W : ℝ) ^ (2 * 2 ^ s) ∧
    ((diffSet (gadget s W)).card : ℝ) ≤
      (1 / 2) * 32 ^ (2 ^ s) * (W : ℝ) ^ (4 * 2 ^ s - 1) := by
  induction s with
  | zero =>
      rw [gadget_zero]
      have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
      refine ⟨?_, ?_, ?_⟩
      · have h := baseSet_card_ge W hW
        have hcast : (W : ℝ) * ((W : ℝ) ^ 2 + 1 - W) ≤ (baseSet W).card := by
          have hle : W ≤ W ^ 2 + 1 := by nlinarith [hW]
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
      · have h := baseSet_posDiff_card_le W hW
        have hcast : ((posDiff (baseSet W)).card : ℝ) ≤ 16 * (W : ℝ) ^ 2 := by
          have h2 : ((posDiff (baseSet W)).card : ℝ) ≤ 3 * (W : ℝ) ^ 2 + 2 := by
            exact_mod_cast h
          nlinarith [hW']
        have heq : (1 / 2 : ℝ) * 32 ^ (2 ^ 0) * (W : ℝ) ^ (2 * 2 ^ 0) =
            16 * (W : ℝ) ^ 2 := by norm_num
        rw [heq]
        exact hcast
      · have h := baseSet_diffSet_card_le W hW
        have hcast : ((diffSet (baseSet W)).card : ℝ) ≤ 16 * (W : ℝ) ^ 3 := by
          have hnn : (0 : ℝ) ≤ (W : ℝ) ^ 3 := by positivity
          linarith
        have heq : (1 / 2 : ℝ) * 32 ^ (2 ^ 0) * (W : ℝ) ^ (4 * 2 ^ 0 - 1) =
            16 * (W : ℝ) ^ 3 := by norm_num
        rw [heq]
        exact hcast
  | succ s ih =>
      obtain ⟨hm, hq, hr⟩ := ih
      set M := Classical.choose (exists_separation (gadget s W)) with hMdef
      have hM := Classical.choose_spec (exists_separation (gadget s W))
      set t := 2 ^ s with htdef
      have ht : 1 ≤ t := Nat.one_le_two_pow
      have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
      have hWpos : (0 : ℝ) < W := by linarith
      -- exponent bookkeeping
      have hexp1 : 4 * 2 ^ (s + 1) - 1 = 1 + 2 * (4 * t - 1) := by
        rw [pow_succ]; omega
      have hexp2 : 2 * 2 ^ (s + 1) = 2 * (2 * t) := by rw [pow_succ]; ring
      have hpowW1 : (W : ℝ) ^ (4 * 2 ^ (s + 1) - 1) = W * ((W : ℝ) ^ (4 * t - 1)) ^ 2 := by
        rw [hexp1, pow_add, pow_mul]
        ring
      have hpow32 : (32 : ℝ) ^ (2 ^ (s + 1)) = (32 ^ t) ^ 2 := by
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
          have h1 : (2 * (W - 1) : ℕ) = 2 * W - 2 := by omega
          have := (Nat.cast_le (α := ℝ)).mpr hnat
          push_cast at this
          have hWsub : ((W - 1 : ℕ) : ℝ) = (W : ℝ) - 1 := by
            rw [Nat.cast_sub hW]; simp
          rw [hWsub] at this
          convert this using 1; ring
        refine hcast.trans ?_
        have hWpow2 : (W : ℝ) ^ (2 * 2 ^ (s + 1)) = ((W : ℝ) ^ (2 * t)) ^ 2 := by
          rw [hexp2, show 2 * (2 * t) = (2 * t) * 2 by ring, pow_mul]
        rw [hWpow2, hpow32]
        have hq' : ((posDiff (gadget s W)).card : ℝ) ≤
            (1 / 2) * 32 ^ t * (W : ℝ) ^ (2 * t) := hq
        have hr' : ((diffSet (gadget s W)).card : ℝ) ≤
            (1 / 2) * 32 ^ t * (W : ℝ) ^ (4 * t - 1) := hr
        have h32t : (4 : ℝ) ≤ 32 ^ t := by
          calc (4 : ℝ) ≤ 32 ^ 1 := by norm_num
            _ ≤ 32 ^ t := by
                apply pow_le_pow_right₀ (by norm_num) ht
        have hWpow : (W : ℝ) ^ (4 * t - 1) * (W - 1) ≤ ((W : ℝ) ^ (2 * t)) ^ 2 := by
          have he : ((W : ℝ) ^ (2 * t)) ^ 2 = (W : ℝ) ^ (4 * t - 1) * W := by
            rw [← pow_mul, show 2 * t * 2 = (4 * t - 1) + 1 by omega, pow_succ]
          rw [he]
          have hnn : (0 : ℝ) ≤ (W : ℝ) ^ (4 * t - 1) := by positivity
          nlinarith [hnn, hW']
        have hqnn : (0 : ℝ) ≤ ((posDiff (gadget s W)).card : ℝ) := by positivity
        have hrnn : (0 : ℝ) ≤ ((diffSet (gadget s W)).card : ℝ) := by positivity
        have h32nn : (0 : ℝ) ≤ (32 : ℝ) ^ t := by positivity
        have hAle : (32 : ℝ) ^ t ≤ ((32 : ℝ) ^ t) ^ 2 / 4 := by nlinarith [h32t, h32nn]
        have hprod : ((W : ℝ) ^ (4 * t - 1) * (W - 1)) * (32 : ℝ) ^ t ≤
            ((W : ℝ) ^ (2 * t)) ^ 2 * (((32 : ℝ) ^ t) ^ 2 / 4) :=
          mul_le_mul hWpow hAle h32nn (by positivity)
        nlinarith [sq_le_sq' (by linarith [hq'] : -((1 / 2) * 32 ^ t * (W : ℝ) ^ (2 * t)) ≤
            ((posDiff (gadget s W)).card : ℝ)) hq',
          mul_le_mul_of_nonneg_left hr' (by linarith : (0 : ℝ) ≤ 2 * ((W : ℝ) - 1)),
          hprod]
      · -- ordinary differences
        have hnat : (diffSet (gadget (s + 1) W)).card ≤
            (2 * W - 1) * (diffSet (gadget s W)).card * (diffSet (gadget s W)).card := by
          rw [gadget_succ]
          exact suspSet_diffSet_card_le hW M _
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
        rw [hpowW1, hpow32]
        have hr' : ((diffSet (gadget s W)).card : ℝ) ≤
            (1 / 2) * 32 ^ t * (W : ℝ) ^ (4 * t - 1) := hr
        have hrnn : (0 : ℝ) ≤ ((diffSet (gadget s W)).card : ℝ) := by positivity
        have hboundnn : (0 : ℝ) ≤ (1 / 2) * 32 ^ t * (W : ℝ) ^ (4 * t - 1) := by positivity
        have hsq : ((diffSet (gadget s W)).card : ℝ) ^ 2 ≤
            ((1 / 2) * 32 ^ t * (W : ℝ) ^ (4 * t - 1)) ^ 2 :=
          sq_le_sq' (by linarith) hr'
        have hfactor : (0 : ℝ) ≤ 2 * (W : ℝ) - 1 := by linarith
        calc (2 * (W : ℝ) - 1) * ((diffSet (gadget s W)).card : ℝ) ^ 2
            ≤ (2 * (W : ℝ) - 1) * ((1 / 2) * 32 ^ t * (W : ℝ) ^ (4 * t - 1)) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq hfactor
          _ ≤ (1 / 2) * (32 ^ t) ^ 2 * (W * ((W : ℝ) ^ (4 * t - 1)) ^ 2) := by
              have hnn : (0 : ℝ) ≤ (32 ^ t) ^ 2 * ((W : ℝ) ^ (4 * t - 1)) ^ 2 := by positivity
              nlinarith [hnn, hW']
          _ = (1 / 2) * (32 ^ t) ^ 2 * (W * ((W : ℝ) ^ (4 * t - 1)) ^ 2) := rfl

end Erdos539Upper
