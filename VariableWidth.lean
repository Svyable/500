/-
Copyright 2026 Sven Hardy Benson; AI-assisted.
SPDX-License-Identifier: Apache-2.0
Extracted from Svyable/500@09680b6cebe115952fc173a1ac83c20d59269446.
-/
module
public import VariableCore

@[expose] public section

/-! A depth-varying separated-suspension width, balancing the two
positive-difference payments instead of treating the base aspect and
suspension widths as fixed. Same positive-projection and number bridge;
ProofCouncil arXiv:2607.09474v1 Lemmas A.5--A.6. -/
open Finset
namespace Erdos539Upper

noncomputable def wideBase (W : ℕ) : Finset (Fin 2 → ℤ) :=
  ((Finset.Icc 0 ((W : ℤ) ^ 2) ×ˢ Finset.Icc 0 ((W : ℤ) ^ 2)).filter
    (fun p => (W : ℤ) ^ 2 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ (W : ℤ) ^ 2 + 2 * W - 1)).image
    (fun p => pt2 p.1 p.2)

theorem mem_wideBase {W : ℕ} {u : Fin 2 → ℤ} :
    u ∈ wideBase W ↔ 0 ≤ u 0 ∧ u 0 ≤ (W : ℤ) ^ 2 ∧ 0 ≤ u 1 ∧ u 1 ≤ (W : ℤ) ^ 2 ∧
      (W : ℤ) ^ 2 ≤ u 0 + u 1 ∧ u 0 + u 1 ≤ (W : ℤ) ^ 2 + 2 * W - 1 := by
  constructor
  · intro h
    simp only [wideBase, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at h
    obtain ⟨⟨a, b⟩, ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hsum1, hsum2⟩, rfl⟩ := h
    simp only [pt2_zero, pt2_one]
    exact ⟨ha1, ha2, hb1, hb2, hsum1, hsum2⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [eq_pt2 u]
    simp only [wideBase, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc]
    exact ⟨⟨u 0, u 1⟩, ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5, h6⟩, rfl⟩


theorem wideBase_card_ge (W : ℕ) (hW : 2 ≤ W) :
    (2*W) * (W ^ 2 + 1 - 2*W) ≤ (wideBase W).card := by
  have hcard : (Finset.range (2*W) ×ˢ Finset.Icc (2*W) (W ^ 2)).card = (2*W) * (W ^ 2 + 1 - 2*W) := by
    rw [Finset.card_product, Finset.card_range, Nat.card_Icc]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn
    (fun p : ℕ × ℕ => pt2 p.2 ((W : ℤ) ^ 2 + p.1 - p.2)) ?_ ?_
  · rintro ⟨t, i⟩ hp
    obtain ⟨ht, hi⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at ht
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    show pt2 (i : ℤ) ((W : ℤ) ^ 2 + t - i) ∈ wideBase W
    rw [mem_wideBase]
    simp only [pt2_zero, pt2_one]
    have ht' : (t : ℤ) < 2*W := by exact_mod_cast ht
    have hi1' : 2*(W : ℤ) ≤ i := by exact_mod_cast hi1
    have hi2' : (i : ℤ) ≤ (W : ℤ) ^ 2 := by
      have : i ≤ W ^ 2 := hi2
      exact_mod_cast this
    have hW' : (2 : ℤ) ≤ W := by exact_mod_cast hW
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


theorem wideBase_pos_card_le (W : ℕ) (hW : 2 ≤ W) :
    ((posDiff (wideBase W)).card : ℝ) ≤ 4*(W:ℝ)^2 := by
  let A₁ := (Finset.Icc 0 ((W : ℤ) ^ 2)).image (fun a => pt2 a 0)
  let A₂ := (Finset.Icc 1 ((W : ℤ) ^ 2)).image (fun b => pt2 0 b)
  let A₃ := (stripTri (2*W)).image (fun p => pt2 ((p.1:ℤ)+1) ((p.2:ℤ)-p.1))
  have hW' : (2:ℤ) ≤ W := by exact_mod_cast hW
  have hsub : posDiff (wideBase W) ⊆ A₁ ∪ A₂ ∪ A₃ := by
    intro u hu
    rw [mem_posDiff] at hu
    obtain ⟨x, hx, y, hy, rfl⟩ := hu
    rw [mem_wideBase] at hx hy
    obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ := hx
    obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ := hy
    set a := max (x 0 - y 0) 0 with ha
    set b := max (x 1 - y 1) 0 with hb
    have hpoint : (fun i => max (x i - y i) 0) = pt2 a b := eq_pt2 _
    rw [hpoint]
    by_cases hb0 : b = 0
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      rw [hb0]
      refine Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ⟨le_max_right _ _, ?_⟩, rfl⟩
      exact max_le (by linarith) (by positivity)
    · by_cases ha0 : a = 0
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        rw [ha0]
        have hbpos : 0 < b := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hb0)
        refine Finset.mem_image.mpr ⟨b, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, rfl⟩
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
        have hsum : a + b ≤ 2*(W : ℤ) - 1 := by rw [ha_eq, hb_eq]; linarith
        let j := (a-1).toNat
        let k := (a+b-1).toNat
        have hj : (j:ℤ)=a-1 := Int.toNat_of_nonneg (by omega)
        have hk : (k:ℤ)=a+b-1 := Int.toNat_of_nonneg (by omega)
        refine Finset.mem_image.mpr ⟨⟨j,k⟩, ?_, ?_⟩
        · rw [mem_stripTri]
          omega
        · change pt2 ((j:ℤ)+1) ((k:ℤ)-j) = pt2 a b
          rw [hj,hk]
          congr 1 <;> ring

  have hc1 : A₁.card = W^2+1 := by
    dsimp [A₁]
    rw [Finset.card_image_of_injective]
    · rw [Int.card_Icc]
      have h : ((W:ℤ)^2+1-0) = ((W^2+1:ℕ):ℤ) := by push_cast; ring
      rw [h, Int.toNat_natCast]
    · intro a b h
      simpa using congrFun h 0
  have hc2 : A₂.card = W^2 := by
    dsimp [A₂]
    rw [Finset.card_image_of_injective]
    · rw [Int.card_Icc]
      have h : ((W:ℤ)^2+1-1) = ((W^2:ℕ):ℤ) := by push_cast; ring
      rw [h, Int.toNat_natCast]
    · intro a b h
      simpa using congrFun h 1
  have hc3 : A₃.card = (stripTri (2*W)).card := by
    dsimp [A₃]
    rw [Finset.card_image_of_injective]
    intro p q h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [pt2_zero,pt2_one] at h0 h1
    apply Prod.ext <;> omega

  have hnat : (posDiff (wideBase W)).card ≤ 2*W^2+1+(stripTri (2*W)).card := by
    calc
      _ ≤ (A₁ ∪ A₂ ∪ A₃).card := Finset.card_le_card hsub
      _ ≤ A₁.card + A₂.card + A₃.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ = _ := by rw [hc1,hc2,hc3]; ring
  have htri := stripTri_double_card (2*W) (by omega : 2 ≤ 2*W)
  have hnat2 : 2*(posDiff (wideBase W)).card ≤
      2*(2*W^2+1)+(2*W-1)*(2*W-2) := by omega
  have hR := (Nat.cast_le (α := ℝ)).mpr hnat2
  push_cast [Nat.cast_sub (by omega : 1≤2*W), Nat.cast_sub (by omega : 2≤2*W)] at hR
  have hwR : (2:ℝ) ≤ W := by exact_mod_cast hW
  have hpoly : 2*(2*(W:ℝ)^2+1)+(2*W-1)*(2*W-2) ≤ 8*(W:ℝ)^2 := by nlinarith
  have hq : 2*((posDiff (wideBase W)).card:ℝ) ≤ 8*(W:ℝ)^2 := hR.trans hpoly
  calc
    _ = (2*((posDiff (wideBase W)).card:ℝ))/2 :=
      (mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)).symm
    _ ≤ (8*(W:ℝ)^2)/2 := div_le_div_of_nonneg_right hq (by norm_num)
    _ = _ := by ring

theorem wideBase_diffSet_card_le (W : ℕ) (hW : 2 ≤ W) :
    ((diffSet (wideBase W)).card : ℝ) ≤ 8 * (W : ℝ) ^ 3 := by
  set T := (Finset.Icc (-((W : ℤ) ^ 2)) ((W : ℤ) ^ 2) ×ˢ
      Finset.Icc (-(2*(W : ℤ) - 1)) (2*(W : ℤ) - 1)).image
        (fun p => pt2 p.1 (p.2 - p.1)) with hT
  have hsub : diffSet (wideBase W) ⊆ T := by
    intro u hu
    rw [mem_diffSet] at hu
    obtain ⟨x, hx, y, hy, rfl⟩ := hu
    rw [mem_wideBase] at hx hy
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
    have hW' : (2 : ℤ) ≤ W := by exact_mod_cast hW
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hnat : (diffSet (wideBase W)).card ≤ (2 * W ^ 2 + 1) * (4 * W - 1) := by
    calc (diffSet (wideBase W)).card ≤ T.card := Finset.card_le_card hsub
      _ ≤ (2 * W ^ 2 + 1) * (4 * W - 1) := by
          refine Finset.card_image_le.trans ?_
          rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
          have h1 : ((W : ℤ) ^ 2 + 1 - -((W : ℤ) ^ 2)).toNat = 2 * W ^ 2 + 1 := by
            rw [show (W : ℤ) ^ 2 + 1 - -((W : ℤ) ^ 2) = ((2 * W ^ 2 + 1 : ℕ) : ℤ) by
              push_cast; ring]
            exact Int.toNat_natCast _
          have h2 : ((2*(W : ℤ) - 1) + 1 - -(2*(W : ℤ) - 1)).toNat = 4 * W - 1 := by
            rw [show (2*(W : ℤ) - 1) + 1 - -(2*(W : ℤ) - 1) = ((4 * W - 1 : ℕ) : ℤ) by
              rw [Nat.cast_sub (by omega : 1 ≤ 4 * W)]
              push_cast
              ring]
            exact Int.toNat_natCast _
          rw [h1, h2]
  calc ((diffSet (wideBase W)).card : ℝ)
      ≤ (((2 * W ^ 2 + 1) * (4 * W - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ ≤ 8 * (W : ℝ) ^ 3 := by
        have hsub' : ((4 * W - 1 : ℕ) : ℝ) = 4 * (W : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 4 * W)]
          push_cast
          ring
        push_cast [hsub']
        have hwR : (2:ℝ) ≤ W := by exact_mod_cast hW
        nlinarith [mul_nonneg (show (0:ℝ) ≤ W-2 by linarith) (show (0:ℝ) ≤ W by positivity)]



noncomputable def variableGadget : (s W : ℕ) → Finset (Idx s → ℤ)
  | 0, W => wideBase W
  | s+1, W =>
      suspSet ((2^s)^2 * W) (Classical.choose (exists_separation (variableGadget s W)))
        (variableGadget s W)

theorem variableGadget_zero (W : ℕ) : variableGadget 0 W = wideBase W := rfl

theorem variableGadget_succ (s W : ℕ) :
    variableGadget (s+1) W =
      suspSet ((2^s)^2 * W) (Classical.choose (exists_separation (variableGadget s W)))
        (variableGadget s W) := rfl

/-- The width at depth s is t²W for t=2^s. This balances the two
positive-difference payments exactly, keeping the ordinary budget separate. -/
theorem variable_bounds (s W : ℕ) (hW : 200000 ≤ W) :
    (((99999/100000:ℝ)^(2^s)*8^(2^s))/(4*((2^s:ℕ):ℝ)^2)) *
      (W:ℝ)^(4*2^s-1) ≤ (variableGadget s W).card ∧
    ((posDiff (variableGadget s W)).card : ℝ) ≤
      (1/2)*8^(2^s)*(W:ℝ)^(2*2^s) ∧
    ((diffSet (variableGadget s W)).card : ℝ) ≤
      (64^(2^s)/(8*((2^s:ℕ):ℝ)^2))*(W:ℝ)^(4*2^s-1) := by
  have hW1 : 1 ≤ W := by omega
  have hW2 : 2 ≤ W := by omega
  have hWR : (200000:ℝ) ≤ W := by exact_mod_cast hW
  induction s with
  | zero =>
      rw [variableGadget_zero]
      norm_num
      refine ⟨?_,wideBase_pos_card_le W hW2,wideBase_diffSet_card_le W hW2⟩
      have hnat := wideBase_card_ge W hW2
      have hle : 2*W ≤ W^2+1 := by nlinarith [hW2]
      have hcast := (Nat.cast_le (α := ℝ)).mpr hnat
      push_cast [Nat.cast_sub hle] at hcast
      refine le_trans ?_ hcast
      nlinarith [mul_nonneg (sq_nonneg (W:ℝ))
        (show (0:ℝ) ≤ (W:ℝ)/100000-2 by linarith),
        show (0:ℝ) ≤ W by positivity]
  | succ s ih =>
      obtain ⟨hm,hq,hd⟩ := ih
      set t := 2^s with htdef
      set K := t^2*W with hKdef
      have ht : 1 ≤ t := Nat.one_le_two_pow
      have htr : (0:ℝ) < t := by exact_mod_cast (show 0<t by omega)
      have hKr : (K:ℝ) = (t:ℝ)^2*(W:ℝ) := by rw [hKdef]; push_cast; ring
      have hK : 1 ≤ K := by
        rw [hKdef]
        exact Nat.succ_le_of_lt (Nat.mul_pos (pow_pos (show 0<t by omega) _) (by omega))
      have hW' : (1:ℝ) ≤ W := by exact_mod_cast hW1
      set M := Classical.choose (exists_separation (variableGadget s W)) with hMdef
      have hM := Classical.choose_spec (exists_separation (variableGadget s W))
      have hE1 : (W:ℝ)^(4*2^(s+1)-1) = (W:ℝ)*((W:ℝ)^(4*t-1))^2 := by
        rw [show 4*2^(s+1)-1 = 1+2*(4*t-1) by rw [pow_succ]; omega, pow_add,pow_mul]
        ring
      have hE2 : (W:ℝ)^(2*2^(s+1)) = ((W:ℝ)^(2*t))^2 := by
        rw [pow_succ, show 2*(2^s*2)=(2*t)*2 by rw [htdef]; ring,pow_mul]
      have hPW : (W:ℝ)*((W:ℝ)^(4*t-1)) = ((W:ℝ)^(2*t))^2 := by
        rw [← pow_mul, show 2*t*2=(4*t-1)+1 by omega, pow_succ]
        ring
      have h8 : (8:ℝ)^(2^(s+1))=((8:ℝ)^t)^2 := by rw [pow_succ,← pow_mul]
      have h64 : (64:ℝ)^(2^(s+1))=((64:ℝ)^t)^2 := by rw [pow_succ,← pow_mul]
      have hr : (99999/100000:ℝ)^(2^(s+1))=((99999/100000:ℝ)^t)^2 := by
        rw [pow_succ,← pow_mul]
      have hT : ((2^(s+1):ℕ):ℝ)=2*(t:ℝ) := by rw [pow_succ,Nat.cast_mul,htdef]; push_cast; ring
      have h64eq : (64:ℝ)^t=((8:ℝ)^t)^2 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        norm_num
      have hm' : (((99999/100000:ℝ)^t*8^t)/(4*(t:ℝ)^2))*(W:ℝ)^(4*t-1) ≤
          (variableGadget s W).card := hm
      have hq' : ((posDiff (variableGadget s W)).card:ℝ) ≤
          (1/2)*8^t*(W:ℝ)^(2*t) := hq
      have hd' : ((diffSet (variableGadget s W)).card:ℝ) ≤
          (64^t/(8*(t:ℝ)^2))*(W:ℝ)^(4*t-1) := hd
      refine ⟨?_,?_,?_⟩
      · have hcardnat : (variableGadget (s+1) W).card =
            K*(variableGadget s W).card*(variableGadget s W).card := by
          rw [variableGadget_succ]
          exact suspSet_card K M _
        have hcard : ((variableGadget (s+1) W).card:ℝ) =
            (K:ℝ)*((variableGadget s W).card:ℝ)^2 := by
          rw [hcardnat]; push_cast; ring
        rw [hcard,hE1,h8,hr,hT]
        calc
          _ = (K:ℝ)*((((99999/100000:ℝ)^t*8^t)/(4*(t:ℝ)^2))*
              (W:ℝ)^(4*t-1))^2 := by rw [hKr]; field_simp [htr.ne']; ring
          _ ≤ _ := by gcongr
      · have hnat : (posDiff (variableGadget (s+1) W)).card ≤
            (posDiff (variableGadget s W)).card*(posDiff (variableGadget s W)).card +
              2*(K-1)*(diffSet (variableGadget s W)).card := by
          rw [variableGadget_succ]
          exact suspSet_posDiff_card_le hM
        have hcast : ((posDiff (variableGadget (s+1) W)).card:ℝ) ≤
            ((posDiff (variableGadget s W)).card:ℝ)^2 +
              2*((K:ℝ)-1)*(diffSet (variableGadget s W)).card := by
          have := (Nat.cast_le (α:=ℝ)).mpr hnat
          push_cast at this
          have hKsub : ((K-1:ℕ):ℝ)=(K:ℝ)-1 := by rw [Nat.cast_sub hK]; simp
          rw [hKsub] at this
          convert this using 1; ring
        have hKr1 : (1:ℝ) ≤ K := by exact_mod_cast hK
        have hDnonneg : 0 ≤ ((diffSet (variableGadget s W)).card:ℝ) := by positivity
        have hD : 2*((K:ℝ)-1)*(diffSet (variableGadget s W)).card ≤
            2*(K:ℝ)*(64^t/(8*(t:ℝ)^2)*(W:ℝ)^(4*t-1)) := by
          exact mul_le_mul (by linarith) hd' hDnonneg (by positivity)
        have hQnonneg : 0 ≤ ((posDiff (variableGadget s W)).card:ℝ) := by positivity
        have hQb : 0 ≤ (1/2:ℝ)*8^t*(W:ℝ)^(2*t) := by positivity
        have hsq := sq_le_sq' ((neg_nonpos.mpr hQb).trans hQnonneg) hq'
        rw [hE2,h8]
        calc
          _ ≤ ((posDiff (variableGadget s W)).card:ℝ)^2 +
              2*((K:ℝ)-1)*(diffSet (variableGadget s W)).card := hcast
          _ ≤ ((1/2:ℝ)*8^t*(W:ℝ)^(2*t))^2 +
              2*(K:ℝ)*(64^t/(8*(t:ℝ)^2)*(W:ℝ)^(4*t-1)) :=
            add_le_add hsq hD
          _ = ((1/2:ℝ)*8^t*(W:ℝ)^(2*t))^2 +
              (1/4:ℝ)*(64^t)*((W:ℝ)*((W:ℝ)^(4*t-1))) := by
            rw [hKr]; field_simp [htr.ne']; ring
          _ = _ := by rw [h64eq,hPW]; ring
      · have hnat : (diffSet (variableGadget (s+1) W)).card ≤
            (2*K-1)*(diffSet (variableGadget s W)).card*(diffSet (variableGadget s W)).card := by
          rw [variableGadget_succ]
          exact suspSet_diffSet_card_le hK M _
        have hcast : ((diffSet (variableGadget (s+1) W)).card:ℝ) ≤
            (2*(K:ℝ)-1)*((diffSet (variableGadget s W)).card:ℝ)^2 := by
          have := (Nat.cast_le (α:=ℝ)).mpr hnat
          push_cast at this
          have hKsub : ((2*K-1:ℕ):ℝ)=2*(K:ℝ)-1 := by
            rw [Nat.cast_sub (by omega : 1≤2*K)]; push_cast; ring
          rw [hKsub] at this
          convert this using 1; ring
        have hDnonneg : 0 ≤ ((diffSet (variableGadget s W)).card:ℝ) := by positivity
        have hDb : 0 ≤ (64^t/(8*(t:ℝ)^2))*(W:ℝ)^(4*t-1) := by positivity
        have hsq := sq_le_sq' ((neg_nonpos.mpr hDb).trans hDnonneg) hd'
        rw [hE1,h64,hT]
        calc
          _ ≤ (2*(K:ℝ)-1)*((diffSet (variableGadget s W)).card:ℝ)^2 := hcast
          _ ≤ 2*(K:ℝ)*((64^t/(8*(t:ℝ)^2))*(W:ℝ)^(4*t-1))^2 :=
            mul_le_mul (by linarith) hsq (by positivity) (by positivity)
          _ = _ := by rw [hKr]; field_simp [htr.ne']; ring

theorem scalar_76478 {L t u : ℝ} (hu2 : u ^ 2 = L)
    (h1 : 20394 / 10000 * t ≤ u) (h2 : u < 40788 / 10000 * t) (ht : 1000000 ≤ t) :
    207947 / 100000 * t + 2 * t * ((L - 207939 / 100000 * t) / (4 * t - 1))
      ≤ L / 2 + 76478 / 100000 * u := by
  have hden : (0 : ℝ) < 4 * t - 1 := by linarith
  have key : (207947 / 100000 * t - (L / 2 + 76478 / 100000 * u)) * (4 * t - 1)
      + 2 * t * (L - 207939 / 100000 * t) ≤ 0 := by
    nlinarith only [mul_nonneg (show (0 : ℝ) ≤ u - 20394 / 10000*t by linarith)
        (show (0 : ℝ) ≤ 40788 / 10000*t - u by linarith),
      mul_nonneg (show (0:ℝ) ≤ t-1000000 by linarith) (show (0:ℝ) ≤ t by linarith),
      hu2, h2, ht]
  have heq : 207947 / 100000 * t + 2 * t * ((L - 207939 / 100000 * t) / (4 * t - 1)) - (L / 2 + 76478 / 100000 * u)
      = ((207947 / 100000 * t - (L / 2 + 76478 / 100000 * u)) * (4 * t - 1) + 2 * t * (L - 207939 / 100000 * t))
        / (4 * t - 1) := by
    have hdne : (4 * t - 1 : ℝ) ≠ 0 := ne_of_gt hden
    rw [eq_div_iff hdne, sub_mul, add_mul,
      mul_assoc (2 * t) ((L - 207939 / 100000 * t) / (4 * t - 1)) (4 * t - 1),
      div_mul_cancel₀ _ hdne]
    ring
  have hnonpos := div_nonpos_of_nonpos_of_nonneg key hden.le
  linarith [heq ▸ hnonpos]

theorem scalar_band {L t u : ℝ} (hu2 : u ^ 2 = L)
    (h1 : 208 / 100 * t ≤ u) (h2 : u < 4 * t) (ht : 1000000 ≤ t) :
    207947 / 100000 * t + 2 * t * ((L - 207939 / 100000 * t) / (4 * t - 1))
      ≤ L / 2 + 75999 / 100000 * u := by
  have hden : (0 : ℝ) < 4 * t - 1 := by linarith
  have key : (207947 / 100000 * t - (L / 2 + 75999 / 100000 * u)) * (4 * t - 1)
      + 2 * t * (L - 207939 / 100000 * t) ≤ 0 := by
    nlinarith only [mul_nonneg (show (0 : ℝ) ≤ u - 208 / 100*t by linarith)
        (show (0 : ℝ) ≤ 4*t - u by linarith),
      mul_nonneg (show (0:ℝ) ≤ t-1000000 by linarith) (show (0:ℝ) ≤ t by linarith),
      hu2, h2, ht]
  have heq : 207947 / 100000 * t + 2 * t * ((L - 207939 / 100000 * t) / (4 * t - 1)) - (L / 2 + 75999 / 100000 * u)
      = ((207947 / 100000 * t - (L / 2 + 75999 / 100000 * u)) * (4 * t - 1) + 2 * t * (L - 207939 / 100000 * t))
        / (4 * t - 1) := by
    have hdne : (4 * t - 1 : ℝ) ≠ 0 := ne_of_gt hden
    rw [eq_div_iff hdne, sub_mul, add_mul,
      mul_assoc (2 * t) ((L - 207939 / 100000 * t) / (4 * t - 1)) (4 * t - 1),
      div_mul_cancel₀ _ hdne]
    ring
  have hnonpos := div_nonpos_of_nonpos_of_nonneg key hden.le
  linarith [heq ▸ hnonpos]

theorem scalar_center {L t u : ℝ} (hu2 : u ^ 2 = L)
    (h1 : 278 / 100 * t ≤ u) (h2 : u < 3 * t) (ht : 1000000 ≤ t) :
    207947 / 100000 * t + 2 * t * ((L - 207939 / 100000 * t) / (4 * t - 1))
      ≤ L / 2 + 722 / 1000 * u := by
  have hden : (0 : ℝ) < 4 * t - 1 := by linarith
  have key : (207947 / 100000 * t - (L / 2 + 722 / 1000 * u)) * (4 * t - 1)
      + 2 * t * (L - 207939 / 100000 * t) ≤ 0 := by
    nlinarith only [mul_nonneg (show (0 : ℝ) ≤ u - 278 / 100*t by linarith)
        (show (0 : ℝ) ≤ 3*t - u by linarith),
      mul_nonneg (show (0:ℝ) ≤ t-1000000 by linarith) (show (0:ℝ) ≤ t by linarith),
      hu2, h2, ht]
  have heq : 207947 / 100000 * t + 2 * t * ((L - 207939 / 100000 * t) / (4 * t - 1)) - (L / 2 + 722 / 1000 * u)
      = ((207947 / 100000 * t - (L / 2 + 722 / 1000 * u)) * (4 * t - 1) + 2 * t * (L - 207939 / 100000 * t))
        / (4 * t - 1) := by
    have hdne : (4 * t - 1 : ℝ) ≠ 0 := ne_of_gt hden
    rw [eq_div_iff hdne, sub_mul, add_mul,
      mul_assoc (2 * t) ((L - 207939 / 100000 * t) / (4 * t - 1)) (4 * t - 1),
      div_mul_cancel₀ _ hdne]
    ring
  have hnonpos := div_nonpos_of_nonpos_of_nonneg key hden.le
  linarith [heq ▸ hnonpos]

lemma log8_tight_bounds : (207944 / 100000:ℝ) ≤ Real.log 8 ∧ Real.log 8 ≤ 207945 / 100000 := by
  have h : Real.log 8 = 3*Real.log 2 := by
    rw [show (8:ℝ)=2^3 by norm_num, Real.log_pow]
    norm_num
  rw [h]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

lemma variable_size_factor (t : ℕ) (ht : 1000000 ≤ t) :
    Real.exp (207939 / 100000*(t:ℝ)) ≤
      ((99999/100000:ℝ)^t*8^t)/(4*(t:ℝ)^2) := by
  have htr : (1000000:ℝ) ≤ t := by exact_mod_cast ht
  have htpos : (0:ℝ) < t := by linarith
  have hlogt : Real.log (t:ℝ) ≤ (t:ℝ)/1048576 + 13 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < t / 2^20 by positivity)
    rw [Real.log_div htpos.ne' (by norm_num), Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_lt_d9]
  have hlog4 : Real.log 4 ≤ 7/5 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hden : Real.log (4*(t:ℝ)^2) ≤ (t:ℝ)/33000 := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num
    linarith
  have hlogr : -(11/1000000:ℝ) ≤ Real.log (99999/100000) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<99999/100000)
    norm_num at h
    linarith
  have hlog8 := log8_tight_bounds.1
  have hmul1 := mul_le_mul_of_nonneg_left hlogr htpos.le
  have hmul2 := mul_le_mul_of_nonneg_left hlog8 htpos.le
  have hlog : (207939 / 100000:ℝ)*t ≤ Real.log (((99999/100000:ℝ)^t*8^t)/(4*(t:ℝ)^2)) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow]
    linarith
  have h := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log (by positivity)] at h

theorem upper_at_depth (n : ℕ)
    (hn : ⌈Real.exp 25000000000000⌉₊ ≤ n)
    (s : ℕ) (c : ℝ)
    (hl : 20394 / 10000 * (2:ℝ)^s ≤ Real.sqrt (Real.log n))
    (hh : Real.sqrt (Real.log n) < 40788 / 10000 * (2:ℝ)^s)
    (hscalar : ∀ L t u : ℝ, u ^ 2 = L → t = 2^s → u = Real.sqrt (Real.log n) →
      1000000 ≤ t →
      207947 / 100000 * t + 2 * t * ((L - 207939 / 100000 * t) / (4 * t - 1))
        ≤ L / 2 + c * u) :
    (cofactorThreshold n : ℝ) ≤
      Real.sqrt n * Real.exp (c * Real.sqrt (Real.log n)) := by
  set L := Real.log (n : ℝ) with hLdef
  have hnR : Real.exp 25000000000000 ≤ n := by
    calc Real.exp 25000000000000 ≤ (⌈Real.exp 25000000000000⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ n := by exact_mod_cast hn
  have hnRpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos 25000000000000) hnR
  have hL : 25000000000000 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hnRpos]
    exact hnR
  set u := Real.sqrt L with hudef
  have hu2 : u ^ 2 = L := Real.sq_sqrt (by linarith)
  have hunn : (0 : ℝ) ≤ u := Real.sqrt_nonneg L
  have hu5000000 : (5000000 : ℝ) ≤ u := by
    by_contra hcon
    have hcon : u < 5000000 := lt_of_not_ge hcon
    nlinarith [mul_pos (show (0 : ℝ) < 5000000 - u by linarith)
      (show (0 : ℝ) < 5000000 + u by linarith), hu2, hL]
  set t : ℕ := 2 ^ s with htdef
  have htcast : (t : ℝ) = (2 : ℝ) ^ s := by rw [htdef]; push_cast; ring
  have h3t : 20394 / 10000 * (t : ℝ) ≤ u := by rw [htcast]; exact hl
  have hu6 : u < 40788 / 10000 * (t : ℝ) := by rw [htcast]; exact hh
  have htR : (1000000 : ℝ) ≤ t := by linarith [hu5000000, hu6]
  have ht1 : 1 ≤ t := by
    have h : (1 : ℝ) ≤ t := by linarith [htR]
    exact_mod_cast h
  have hden : (0 : ℝ) < 4 * t - 1 := by linarith
  -- exact scale
  set x : ℝ := (L - 207939 / 100000*t) / (4 * t - 1) with hxdef
  have hx4 : 20 ≤ x := by
    rw [hxdef, le_div_iff₀ hden]
    have hLge : 415915236 / 100000000 * (t : ℝ) ^ 2 ≤ L := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ u - 20394 / 10000 * t by linarith)
        (show (0 : ℝ) ≤ u + 20394 / 10000 * t by linarith), hu2]
    nlinarith [hLge, htR]
  set W : ℕ := ⌈Real.exp x⌉₊ with hWdef
  have hexp_pos : (0 : ℝ) < Real.exp x := Real.exp_pos _
  have hWge : Real.exp x ≤ W := Nat.le_ceil _
  have hW200000 : 200000 ≤ W := by
    have hxexp : Real.exp 20 ≤ Real.exp x := Real.exp_le_exp.mpr hx4
    have heq : Real.exp 20 = (Real.exp 1)^20 := by
      rw [show (20:ℝ) = ((20:ℕ):ℝ)*1 by norm_num, Real.exp_nat_mul]
    have hpow : (2:ℝ)^20 ≤ (Real.exp 1)^20 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
    have hR : (200000:ℝ) ≤ W := by rw [heq] at hxexp; norm_num at hpow; linarith
    exact_mod_cast hR
  have hWle : (W : ℝ) ≤ Real.exp (x + 1 / 100000) := by
    have h1 : (W : ℝ) ≤ Real.exp x + 1 :=
      (Nat.ceil_lt_add_one hexp_pos.le).le
    exact le_trans h1 (exp_add_one_le_exp_add_hundred_thousandth hx4)
  obtain ⟨hm,hq,_hd⟩ := variable_bounds s W hW200000
  -- the gadget has at least `n` points
  have hm_ge : (n : ℝ) ≤ (variableGadget s W).card := by
    refine le_trans ?_ hm
    have htN : 1000000 ≤ t := by exact_mod_cast htR
    have hhalf : Real.exp (207939 / 100000*(t:ℝ)) ≤
         ((99999/100000:ℝ)^(2^s)*8^(2^s))/(4*((2^s:ℕ):ℝ)^2) := by
      simpa only [← htdef] using variable_size_factor t htN
    have hWpow : Real.exp (L - 207939 / 100000*t) ≤ (W : ℝ) ^ (4 * 2 ^ s - 1) := by
      have hcast41 : ((4 * t - 1 : ℕ) : ℝ) = 4 * t - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 4 * t)]
        push_cast
        ring
      have hexp_eq : ((4 * t - 1 : ℕ) : ℝ) * x = L - 207939 / 100000*t := by
        rw [hcast41, hxdef]
        exact mul_div_cancel₀ _ (ne_of_gt hden)
      rw [← hexp_eq, Real.exp_nat_mul, ← htdef]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) hWge _
    calc (n : ℝ) = Real.exp (207939 / 100000*(t:ℝ)) * Real.exp (L-207939 / 100000*t) := by
          rw [← Real.exp_add, show (207939 / 100000*(t:ℝ)) + (L-207939 / 100000*t) = L by ring,
            hLdef, Real.exp_log hnRpos]
      _ ≤ (((99999/100000:ℝ)^(2^s)*8^(2^s))/(4*((2^s:ℕ):ℝ)^2)) *
          (W:ℝ)^(4*2^s-1) :=
          mul_le_mul hhalf hWpow (Real.exp_nonneg _) (by positivity)
  -- the gadget has few positive differences
  have hq_le : ((posDiff (variableGadget s W)).card : ℝ) ≤
      Real.exp (L / 2 + c * u) := by
    refine le_trans hq ?_
    have h8 : (1 / 2 : ℝ) * 8 ^ (2 ^ s) ≤ Real.exp (207945 / 100000 * t) := by
      have h8le : (8 : ℝ) ≤ Real.exp (207945 / 100000) := by
        have h := Real.exp_le_exp.mpr log8_tight_bounds.2
        rwa [Real.exp_log (by norm_num : (0 : ℝ) < 8)] at h
      have hpow : (8 : ℝ) ^ t ≤ Real.exp (207945 / 100000 * t) := by
        rw [show (207945 : ℝ) / 100000 * t = t * (207945 / 100000) by ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) h8le _
      rw [← htdef]
      have hnn : (0 : ℝ) ≤ (8 : ℝ) ^ t := by positivity
      linarith [hpow, hnn]
    have hWpow : (W : ℝ) ^ (2 * 2 ^ s) ≤ Real.exp (2 * t * (x + 1 / 100000)) := by
      rw [show (2 : ℝ) * t * (x + 1 / 100000) =
          ((2 * t : ℕ) : ℝ) * (x + 1 / 100000) by push_cast; ring,
        Real.exp_nat_mul, ← htdef]
      exact pow_le_pow_left₀ (by positivity) hWle _
    calc (1 / 2 : ℝ) * 8 ^ (2 ^ s) * (W : ℝ) ^ (2 * 2 ^ s)
        ≤ Real.exp (207945 / 100000 * t) * Real.exp (2 * t * (x + 1 / 100000)) :=
          mul_le_mul h8 hWpow (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (207947 / 100000 * t + 2 * t * x) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (L / 2 + c * u) := by
          apply Real.exp_le_exp.mpr
          rw [hxdef]
          exact hscalar L t u hu2 htcast rfl htR
  -- assemble
  obtain ⟨A, hAcard, hAcof, _hApos⟩ := exists_set_of_gadget (variableGadget s W)
  have hn_le_A : n ≤ A.card := by
    rw [hAcard]
    exact_mod_cast hm_ge
  obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hn_le_A
  have hnat : cofactorThreshold n ≤ (posDiff (variableGadget s W)).card :=
    (cofactorThreshold_le hA'card).trans
      ((Finset.card_le_card (cofactors_mono hA'sub)).trans hAcof)
  calc (cofactorThreshold n : ℝ) ≤ ((posDiff (variableGadget s W)).card : ℝ) := by
        exact_mod_cast hnat
    _ ≤ Real.exp (L / 2 + c * u) := hq_le
    _ = Real.sqrt n * Real.exp (c * Real.sqrt (Real.log n)) := by
        rw [Real.exp_add, Real.exp_half, hLdef, Real.exp_log hnRpos, hudef]




theorem erdos539_sqrtlog_upper_76478_cutoff (n : ℕ)
    (hn : ⌈Real.exp 25000000000000⌉₊ ≤ n) :
    (cofactorThreshold n : ℝ) ≤
      Real.sqrt n * Real.exp (76478 / 100000 * Real.sqrt (Real.log n)) := by
  set L := Real.log (n : ℝ) with hLdef
  have hnR : Real.exp 25000000000000 ≤ n := by
    calc Real.exp 25000000000000 ≤ (⌈Real.exp 25000000000000⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ n := by exact_mod_cast hn
  have hnRpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos 25000000000000) hnR
  have hL : 25000000000000 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hnRpos]
    exact hnR
  set u := Real.sqrt L
  have hu2 : u ^ 2 = L := Real.sq_sqrt (by linarith)
  -- depth: `20394t/10000 ≤ u < 40788t/10000` for `t = 2 ^ s`
  obtain ⟨s, ht_le, ht_lt⟩ := exists_depth (show (1 : ℝ) ≤ L / (415915236 / 100000000) by linarith)
  have hsqrt9 : Real.sqrt (L / (415915236 / 100000000)) = u / (20394 / 10000) := by
    have h : L / (415915236 / 100000000) = (u / (20394 / 10000)) ^ 2 := by
      rw [div_pow, hu2]
      norm_num
    rw [h, Real.sqrt_sq (by positivity)]
  rw [hsqrt9] at ht_le ht_lt
  have hl : 20394 / 10000 * (2:ℝ)^s ≤ u := by linarith
  have hh : u < 40788 / 10000 * (2:ℝ)^s := by linarith
  apply upper_at_depth n hn s _ hl hh
  intro L' t v hv ht he htR
  exact scalar_76478 hv (by rw [ht, he]; exact hl) (by rw [ht, he]; exact hh) htR

#print axioms wideBase_card_ge
#print axioms wideBase_pos_card_le
#print axioms wideBase_diffSet_card_le
#print axioms variable_bounds
#print axioms variable_size_factor
#print axioms scalar_76478
#print axioms erdos539_sqrtlog_upper_76478_cutoff
/-- A lower bound on the scalar cost at the dyadic transition.
This concerns the estimate, not the extremal function. -/
theorem transition (s k : ℕ) (u : ℝ) (hu : u = 204/100 * (2:ℝ)^s) :
    76/100*u*(2:ℝ)^k < 10397/10000*((2:ℝ)^k)^2 + u^2/8 := by
  have hp : 0 < (2:ℝ)^k := by positivity
  have hu' : 0 < u := by rw [hu]; positivity
  rcases le_or_gt s k with h|h
  · have hle : u ≤ 204/100 * (2:ℝ)^k := by
      rw [hu]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by norm_num)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hle) hp.le, sq_nonneg (u-204/100*(2:ℝ)^k),
      sq_pos_of_pos hp]
  · have hle : 408/100 * (2:ℝ)^k ≤ u := by
      have h' := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show k+1 ≤ s by omega)
      rw [pow_succ] at h'
      linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr hle) hp.le, sq_nonneg (u-408/100*(2:ℝ)^k),
      sq_pos_of_pos hp]
#print axioms transition
end Erdos539Upper
