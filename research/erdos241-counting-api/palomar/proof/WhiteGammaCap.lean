/-
Erdős #241 — Green γ(p) bracket: improved ledger + proved cap below White.

Label: THEOREM (classical Green 2001 test function, unconditional) +
EXACT WALL (White certificate still assumed, not proved; now proved
that Green's `p` cannot supply it).  No White constant is claimed.

White's constant (White 2024, Canad. Math. Bull. 67) comes via lower
bounds on `inf ‖f*f‖₂²` on `[0,1]`, a different mechanism from Green's
smoothing ledger in this error shape; its certificate was not
recoverable as a `GammaLedger γ`, `γ ≥ 0.149272132`, in-session.
Instead, both sides of Green's constant are tightened exactly
(checker `check_white_cap.py`, exact rationals, positive/falsifier/
boundary controls):

* Upper `S`: landed finite bound (`r ≤ 60`) + exact term bounds
  `r = 61..100` + tail pairs `k ≥ 50` gives
  `S ≤ 2407577/10^6 + 11761/10^7 + (105/100)(3/5)/656`, hence
  `γ(p) ≥ 14293/100000 = 0.14293`, strictly improving #424's
  `1429/10000`; `14294/100000` is NOT certified by this bound
  (falsifier).  Through #422/#424 this yields unconditionally
  `GammaLedger (14293/100000)` and `GreenWhiteInput (114293/200000)`,
  cube constant `400000/114293`.
* Lower `S`: exact term bounds `r ≤ 60` (rational `Alower` from
  `3.141592 < π < 3.141593`) sum to `24074458/10^7 ≤ S`, hence the
  proved cap `γ(p) ≤ 1434/10000 = 0.1434 < 0.149272132`, exact gap
  `0.005872132`; in particular `γ = 0.15` is falsified for Green's
  `p`, and no `γ ≤ γ(p)` reaches the White threshold, so the
  `gammaLedger_of_le_gamma` route provably cannot supply
  `WhiteCertificate`.  (This does not prove `GammaLedger γ` false
  for `γ > γ(p)`; the smallest missing certificate remains a
  smoothing ledger at `γ ≥ 0.149272132` from a different test
  function, or White's `inf ‖f*f‖₂²` mechanism formalized.)
-/
import WhiteGammaLedger

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open Finset Real

namespace White241Cap

open Green241 White241Gamma White241Ledger

noncomputable section

/-- Tail pairs `k ≥ 50`: same integral comparison as `Green241.tail_le`
shifted, with `656^3 ≤ 49^5`, i.e. `656 ≤ 49^(5/3)`. -/
theorem tail50_le : ∑' k, pair (k + 50) ≤ (105 / 100) * (3 / 5) / 656 := by
  have h1 : ∑' k, pair (k + 50)
      ≤ ∑' k, (105 / 100) * ((k + 50 : ℕ) : ℝ) ^ (-(8 / 3) : ℝ) := by
    apply Summable.tsum_le_tsum
    · intro k
      have := pair_le (k := k + 50) (by omega)
      convert this using 2
    · exact summable_pair.comp_injective (add_left_injective 50)
    · exact ((summable_nat_rpow.mpr (by norm_num : (-(8/3) : ℝ) < -1)).mul_left _).comp_injective
        (add_left_injective 50)
  have h2 : ∑' k, ((k + 50 : ℕ) : ℝ) ^ (-(8 / 3) : ℝ) ≤ (3 / 5) / 656 := by
    have hanti : AntitoneOn (fun x : ℝ => x ^ (-(8 / 3) : ℝ)) (Set.Ici (49 : ℝ)) := by
      intro x hx y hy hxy
      simp only [Set.mem_Ici] at hx hy
      exact Real.rpow_le_rpow_of_nonpos (by linarith) hxy (by norm_num)
    have hint := hanti.tsum_comp_add_le_integral 49
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num : (0:ℝ) < 49))
      (fun t ht => Real.rpow_nonneg (by simp only [Set.mem_Ioi] at ht; linarith) _)
    have hinteq : ∫ x in Set.Ioi (49 : ℝ), x ^ (-(8 / 3) : ℝ)
        = (3 / 5) * (49 : ℝ) ^ (-(5 / 3) : ℝ) := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num : (0:ℝ) < 49)]
      norm_num
      ring
    have h49 : (49 : ℝ) ^ (-(5 / 3) : ℝ) ≤ 1 / 656 := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 49)]
      have h656 : (656 : ℝ) ≤ (49 : ℝ) ^ (5 / 3 : ℝ) := by
        apply le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0)
          (Real.rpow_nonneg (by norm_num) _)
        have hc : ((49 : ℝ) ^ (5 / 3 : ℝ)) ^ 3 = 282475249 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 49)]
          norm_num [Real.rpow_natCast]
        rw [hc]; norm_num
      have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 656) h656
      simpa [one_div] using h
    calc ∑' k, ((k + 50 : ℕ) : ℝ) ^ (-(8 / 3) : ℝ)
        = ∑' k, (fun x : ℝ => x ^ (-(8 / 3) : ℝ)) ((k + 49 + 1 : ℕ) : ℝ) := by
          congr 1
      _ ≤ ∫ x in Set.Ioi (49 : ℝ), x ^ (-(8 / 3) : ℝ) := hint
      _ = (3 / 5) * (49 : ℝ) ^ (-(5 / 3) : ℝ) := hinteq
      _ ≤ (3 / 5) / 656 := by
          have := mul_le_mul_of_nonneg_left h49 (by norm_num : (0:ℝ) ≤ 3 / 5)
          linarith [this]
  calc ∑' k, pair (k + 50)
      ≤ ∑' k, (105 / 100) * ((k + 50 : ℕ) : ℝ) ^ (-(8 / 3) : ℝ) := h1
    _ = (105 / 100) * ∑' k, ((k + 50 : ℕ) : ℝ) ^ (-(8 / 3) : ℝ) := tsum_mul_left
    _ ≤ (105 / 100) * (3 / 5) / 656 := by
        have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 105 / 100)
        linarith [this]

/-- Exact term bounds `r = 61..100` (pairs `k = 30..49`). -/
theorem finite_mid_le : ∑ k ∈ Finset.Ico 30 50, pair k ≤ 11761 / 10000000 := by
  have hu61 : T 60 ≤ 12/10000000 := term_bound 61 (12/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu62 : T 61 ≤ 1073/10000000 := term_bound 62 (1073/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu63 : T 62 ≤ 10/10000000 := term_bound 63 (10/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu64 : T 63 ≤ 986/10000000 := term_bound 64 (986/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu65 : T 64 ≤ 9/10000000 := term_bound 65 (9/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu66 : T 65 ≤ 908/10000000 := term_bound 66 (908/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu67 : T 66 ≤ 8/10000000 := term_bound 67 (8/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu68 : T 67 ≤ 839/10000000 := term_bound 68 (839/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu69 : T 68 ≤ 7/10000000 := term_bound 69 (7/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu70 : T 69 ≤ 776/10000000 := term_bound 70 (776/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu71 : T 70 ≤ 7/10000000 := term_bound 71 (7/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu72 : T 71 ≤ 720/10000000 := term_bound 72 (720/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu73 : T 72 ≤ 6/10000000 := term_bound 73 (6/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu74 : T 73 ≤ 670/10000000 := term_bound 74 (670/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu75 : T 74 ≤ 5/10000000 := term_bound 75 (5/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu76 : T 75 ≤ 624/10000000 := term_bound 76 (624/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu77 : T 76 ≤ 5/10000000 := term_bound 77 (5/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu78 : T 77 ≤ 582/10000000 := term_bound 78 (582/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu79 : T 78 ≤ 4/10000000 := term_bound 79 (4/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu80 : T 79 ≤ 544/10000000 := term_bound 80 (544/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu81 : T 80 ≤ 4/10000000 := term_bound 81 (4/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu82 : T 81 ≤ 509/10000000 := term_bound 82 (509/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu83 : T 82 ≤ 4/10000000 := term_bound 83 (4/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu84 : T 83 ≤ 478/10000000 := term_bound 84 (478/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu85 : T 84 ≤ 3/10000000 := term_bound 85 (3/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu86 : T 85 ≤ 449/10000000 := term_bound 86 (449/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu87 : T 86 ≤ 3/10000000 := term_bound 87 (3/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu88 : T 87 ≤ 422/10000000 := term_bound 88 (422/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu89 : T 88 ≤ 3/10000000 := term_bound 89 (3/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu90 : T 89 ≤ 398/10000000 := term_bound 90 (398/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu91 : T 90 ≤ 3/10000000 := term_bound 91 (3/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu92 : T 91 ≤ 375/10000000 := term_bound 92 (375/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu93 : T 92 ≤ 3/10000000 := term_bound 93 (3/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu94 : T 93 ≤ 354/10000000 := term_bound 94 (354/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu95 : T 94 ≤ 2/10000000 := term_bound 95 (2/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu96 : T 95 ≤ 335/10000000 := term_bound 96 (335/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu97 : T 96 ≤ 2/10000000 := term_bound 97 (2/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu98 : T 97 ≤ 317/10000000 := term_bound 98 (317/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu99 : T 98 ≤ 2/10000000 := term_bound 99 (2/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  have hu100 : T 99 ≤ 300/10000000 := term_bound 100 (300/10000000) (by norm_num) (by norm_num) (by norm_num [Aupper])
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, pair]
  linarith [hu61, hu62, hu63, hu64, hu65, hu66, hu67, hu68, hu69, hu70, hu71, hu72, hu73, hu74, hu75, hu76, hu77, hu78, hu79, hu80, hu81, hu82, hu83, hu84, hu85, hu86, hu87, hu88, hu89, hu90, hu91, hu92, hu93, hu94, hu95, hu96, hu97, hu98, hu99, hu100]

/-- Tightened upper bound for Green's series. -/
theorem S_le' :
    S ≤ 2407577 / 1000000 + 11761 / 10000000 + (105 / 100) * (3 / 5) / 656 := by
  have h := summable_pair.sum_add_tsum_nat_add 50
  have hsplit : ∑ k ∈ Finset.range 50, pair k
      = ∑ k ∈ Finset.range 30, pair k + ∑ k ∈ Finset.Ico 30 50, pair k := by
    rw [← Finset.sum_range_add_sum_Ico _ (by norm_num : 30 ≤ 50)]
  rw [S, ← h, hsplit]
  have := add_le_add (add_le_add finite_sum_le finite_mid_le) tail50_le
  linarith [this]

/-- **Improved explicit lower bound** `γ(p) ≥ 14293/100000 > 1429/10000`. -/
theorem gamma_ge_14293 : (14293 / 100000 : ℝ) ≤ gamma := by
  have hB3 :
      (2407577 / 1000000 + 11761 / 10000000
        + (105 / 100) * (3 / 5) / 656 : ℝ) ^ 3 ≤ 2 / (14293 / 100000) := by
    norm_num
  have hS3 : S ^ 3 ≤ 2 / (14293 / 100000) :=
    (pow_le_pow_left₀ S_nonneg S_le' 3).trans hB3
  have hmul := mul_le_mul_of_nonneg_left hS3
    (show (0 : ℝ) ≤ 14293 / 100000 by norm_num)
  have h2 : (14293 / 100000 : ℝ) * (2 / (14293 / 100000)) = 2 := by norm_num
  rw [h2] at hmul
  rw [gamma, le_div_iff₀ (pow_pos S_pos 3)]
  exact hmul

theorem gammaLedger_14293 : GammaLedger (14293 / 100000) :=
  gammaLedger_of_le_gamma (by norm_num) gamma_ge_14293

theorem greenWhiteInput_114293 :
    Erdos241Counting.GreenWhiteInput (114293 / 200000) := by
  have h := gammaAssembly (γ := 14293 / 100000) (by norm_num)
    gammaLedger_14293
  norm_num at h ⊢
  exact h

/-! ## Lower bound for `S`: the proved cap -/

theorem coeff_even1_ge : (405284 / 100000 : ℝ) ≤ 40 / π ^ 2 := by
  have h : π < (3.141593 : ℝ) := Real.pi_lt_d6
  rw [le_div_iff₀ (by positivity)]
  nlinarith [pow_lt_pow_left₀ h Real.pi_pos.le (by norm_num : 2 ≠ 0), Real.pi_pos]

theorem coeff_even2_le : 960 / π ^ 4 ≤ 985536 / 100000 := by
  have h : (3.141592 : ℝ) < π := Real.pi_gt_d6
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 3.141592) (by norm_num : 4 ≠ 0)]

theorem coeff_odd1_ge : (774036 / 100000 : ℝ) ≤ 240 / π ^ 3 := by
  have h : π < (3.141593 : ℝ) := Real.pi_lt_d6
  rw [le_div_iff₀ (by positivity)]
  nlinarith [pow_lt_pow_left₀ h Real.pi_pos.le (by norm_num : 3 ≠ 0), Real.pi_pos]

theorem coeff_odd2_le : 1920 / π ^ 5 ≤ 627412 / 100000 := by
  have h : (3.141592 : ℝ) < π := Real.pi_gt_d6
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 3.141592) (by norm_num : 5 ≠ 0)]

/-- Rational lower bound for `|amp r|`, `r ≥ 1` (mirror of `Aupper`). -/
def Alower (r : ℕ) : ℝ :=
  if r % 2 = 0 then 405284 / (100000 * r ^ 2) - 985536 / (100000 * r ^ 4)
  else 774036 / (100000 * r ^ 3) - 627412 / (100000 * r ^ 5)

theorem Alower_le_abs_amp {r : ℕ} (hr : 1 ≤ r) : Alower r ≤ |amp r| := by
  rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [show m + m = 2 * m from by ring, abs_amp_even hm]
    have hev : (2 * m) % 2 = 0 := by omega
    rw [Alower]
    split_ifs
    have h1 : 405284 / (100000 * (2 * m : ℕ) ^ 2)
        ≤ 40 / (π ^ 2 * (2 * m : ℕ) ^ 2) := by
      have e1 : (40:ℝ) / (π ^ 2 * (2 * m : ℕ) ^ 2) = (40 / π ^ 2) / (2 * m : ℕ) ^ 2 := by ring
      have e2 : (405284:ℝ) / (100000 * (2 * m : ℕ) ^ 2)
          = (405284 / 100000) / (2 * m : ℕ) ^ 2 := by ring
      rw [e1, e2, div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < ((2 * m : ℕ) : ℝ) ^ 2)]
      exact coeff_even1_ge
    have h2 : 960 / (π ^ 4 * (2 * m : ℕ) ^ 4)
        ≤ 985536 / (100000 * (2 * m : ℕ) ^ 4) := by
      have e1 : (960:ℝ) / (π ^ 4 * (2 * m : ℕ) ^ 4) = (960 / π ^ 4) / (2 * m : ℕ) ^ 4 := by ring
      have e2 : (985536:ℝ) / (100000 * (2 * m : ℕ) ^ 4)
          = (985536 / 100000) / (2 * m : ℕ) ^ 4 := by ring
      rw [e1, e2, div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < ((2 * m : ℕ) : ℝ) ^ 4)]
      exact coeff_even2_le
    push_cast at h1 h2 ⊢
    linarith
  · rw [abs_amp_odd m]
    have hodd : ¬ (2 * m + 1) % 2 = 0 := by omega
    rw [Alower]
    split_ifs with hcon
    · exact absurd hcon hodd
    have h1 : 774036 / (100000 * (2 * m + 1 : ℕ) ^ 3)
        ≤ 240 / (π ^ 3 * (2 * m + 1 : ℕ) ^ 3) := by
      have e1 : (240:ℝ) / (π ^ 3 * (2 * m + 1 : ℕ) ^ 3)
          = (240 / π ^ 3) / (2 * m + 1 : ℕ) ^ 3 := by ring
      have e2 : (774036:ℝ) / (100000 * (2 * m + 1 : ℕ) ^ 3)
          = (774036 / 100000) / (2 * m + 1 : ℕ) ^ 3 := by ring
      rw [e1, e2, div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 3)]
      exact coeff_odd1_ge
    have h2 : 1920 / (π ^ 5 * (2 * m + 1 : ℕ) ^ 5)
        ≤ 627412 / (100000 * (2 * m + 1 : ℕ) ^ 5) := by
      have e1 : (1920:ℝ) / (π ^ 5 * (2 * m + 1 : ℕ) ^ 5)
          = (1920 / π ^ 5) / (2 * m + 1 : ℕ) ^ 5 := by ring
      have e2 : (627412:ℝ) / (100000 * (2 * m + 1 : ℕ) ^ 5)
          = (627412 / 100000) / (2 * m + 1 : ℕ) ^ 5 := by ring
      rw [e1, e2, div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 5)]
      exact coeff_odd2_le
    push_cast at h1 h2 ⊢
    linarith

/-- `q ≤ a^(4/3)` from `q^3 ≤ A^4 ≤ a^4`, all nonnegative. -/
theorem rpow43_ge {a A q : ℝ} (hA : 0 ≤ A) (hAa : A ≤ a) (_hq : 0 ≤ q)
    (h : q ^ 3 ≤ A ^ 4) : q ≤ a ^ (4 / 3 : ℝ) := by
  have h3 : q ^ 3 ≤ (a ^ (4 / 3 : ℝ)) ^ 3 := by
    have he : (a ^ (4 / 3 : ℝ)) ^ 3 = a ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hA.trans hAa)]
      norm_num
    rw [he]
    exact h.trans (pow_le_pow_left₀ hA hAa 4)
  exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg (hA.trans hAa) _) h3

theorem term_ge (r : ℕ) (q : ℝ) (hr : 1 ≤ r) (hq : 0 ≤ q)
    (hA0 : 0 ≤ Alower r) (h : q ^ 3 ≤ Alower r ^ 4) :
    q ≤ |amp r| ^ (4 / 3 : ℝ) :=
  rpow43_ge hA0 (Alower_le_abs_amp hr) hq h


/-- Exact term bounds `r ≤ 60` from below (pairs `k < 30`). -/
theorem finite_sum_ge : (24074458 / 10000000 : ℝ) ≤ ∑ k ∈ Finset.range 30, pair k := by
  have hl1 : (16657382/10000000 : ℝ) ≤ T 0 := term_ge 1 (16657382/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl2 : (2920239/10000000 : ℝ) ≤ T 1 := term_ge 2 (2920239/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl3 : (1666778/10000000 : ℝ) ≤ T 2 := term_ge 3 (1666778/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl4 : (1286448/10000000 : ℝ) ≤ T 3 := term_ge 4 (1286448/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl5 : (234449/10000000 : ℝ) ≤ T 4 := term_ge 5 (234449/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl6 : (495197/10000000 : ℝ) ≤ T 5 := term_ge 6 (495197/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl7 : (62368/10000000 : ℝ) ≤ T 6 := term_ge 7 (62368/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl8 : (239704/10000000 : ℝ) ≤ T 7 := term_ge 8 (239704/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl9 : (23026/10000000 : ℝ) ≤ T 8 := term_ge 9 (23026/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl10 : (134717/10000000 : ℝ) ≤ T 9 := term_ge 10 (134717/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl11 : (10364/10000000 : ℝ) ≤ T 10 := term_ge 11 (10364/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl12 : (83688/10000000 : ℝ) ≤ T 11 := term_ge 12 (83688/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl13 : (5326/10000000 : ℝ) ≤ T 12 := term_ge 13 (5326/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl14 : (55818/10000000 : ℝ) ≤ T 13 := term_ge 14 (55818/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl15 : (3009/10000000 : ℝ) ≤ T 14 := term_ge 15 (3009/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl16 : (39249/10000000 : ℝ) ≤ T 15 := term_ge 16 (39249/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl17 : (1826/10000000 : ℝ) ≤ T 16 := term_ge 17 (1826/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl18 : (28746/10000000 : ℝ) ≤ T 17 := term_ge 18 (28746/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl19 : (1171/10000000 : ℝ) ≤ T 18 := term_ge 19 (1171/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl20 : (21747/10000000 : ℝ) ≤ T 19 := term_ge 20 (21747/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl21 : (785/10000000 : ℝ) ≤ T 20 := term_ge 21 (785/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl22 : (16890/10000000 : ℝ) ≤ T 21 := term_ge 22 (16890/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl23 : (546/10000000 : ℝ) ≤ T 22 := term_ge 23 (546/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl24 : (13407/10000000 : ℝ) ≤ T 23 := term_ge 24 (13407/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl25 : (391/10000000 : ℝ) ≤ T 24 := term_ge 25 (391/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl26 : (10839/10000000 : ℝ) ≤ T 25 := term_ge 26 (10839/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl27 : (287/10000000 : ℝ) ≤ T 26 := term_ge 27 (287/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl28 : (8901/10000000 : ℝ) ≤ T 27 := term_ge 28 (8901/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl29 : (216/10000000 : ℝ) ≤ T 28 := term_ge 29 (216/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl30 : (7409/10000000 : ℝ) ≤ T 29 := term_ge 30 (7409/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl31 : (165/10000000 : ℝ) ≤ T 30 := term_ge 31 (165/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl32 : (6240/10000000 : ℝ) ≤ T 31 := term_ge 32 (6240/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl33 : (128/10000000 : ℝ) ≤ T 32 := term_ge 33 (128/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl34 : (5311/10000000 : ℝ) ≤ T 33 := term_ge 34 (5311/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl35 : (101/10000000 : ℝ) ≤ T 34 := term_ge 35 (101/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl36 : (4561/10000000 : ℝ) ≤ T 35 := term_ge 36 (4561/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl37 : (81/10000000 : ℝ) ≤ T 36 := term_ge 37 (81/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl38 : (3950/10000000 : ℝ) ≤ T 37 := term_ge 38 (3950/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl39 : (66/10000000 : ℝ) ≤ T 38 := term_ge 39 (66/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl40 : (3445/10000000 : ℝ) ≤ T 39 := term_ge 40 (3445/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl41 : (54/10000000 : ℝ) ≤ T 40 := term_ge 41 (54/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl42 : (3026/10000000 : ℝ) ≤ T 41 := term_ge 42 (3026/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl43 : (44/10000000 : ℝ) ≤ T 42 := term_ge 43 (44/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl44 : (2673/10000000 : ℝ) ≤ T 43 := term_ge 44 (2673/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl45 : (37/10000000 : ℝ) ≤ T 44 := term_ge 45 (37/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl46 : (2374/10000000 : ℝ) ≤ T 45 := term_ge 46 (2374/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl47 : (31/10000000 : ℝ) ≤ T 46 := term_ge 47 (31/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl48 : (2120/10000000 : ℝ) ≤ T 47 := term_ge 48 (2120/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl49 : (26/10000000 : ℝ) ≤ T 48 := term_ge 49 (26/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl50 : (1901/10000000 : ℝ) ≤ T 49 := term_ge 50 (1901/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl51 : (22/10000000 : ℝ) ≤ T 50 := term_ge 51 (22/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl52 : (1713/10000000 : ℝ) ≤ T 51 := term_ge 52 (1713/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl53 : (19/10000000 : ℝ) ≤ T 52 := term_ge 53 (19/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl54 : (1549/10000000 : ℝ) ≤ T 53 := term_ge 54 (1549/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl55 : (16/10000000 : ℝ) ≤ T 54 := term_ge 55 (16/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl56 : (1406/10000000 : ℝ) ≤ T 55 := term_ge 56 (1406/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl57 : (14/10000000 : ℝ) ≤ T 56 := term_ge 57 (14/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl58 : (1280/10000000 : ℝ) ≤ T 57 := term_ge 58 (1280/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl59 : (12/10000000 : ℝ) ≤ T 58 := term_ge 59 (12/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  have hl60 : (1170/10000000 : ℝ) ≤ T 59 := term_ge 60 (1170/10000000) (by norm_num) (by norm_num) (by norm_num [Alower]) (by norm_num [Alower])
  norm_num [Finset.sum_range_succ, pair]
  linarith [hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21, hl22, hl23, hl24, hl25, hl26, hl27, hl28, hl29, hl30, hl31, hl32, hl33, hl34, hl35, hl36, hl37, hl38, hl39, hl40, hl41, hl42, hl43, hl44, hl45, hl46, hl47, hl48, hl49, hl50, hl51, hl52, hl53, hl54, hl55, hl56, hl57, hl58, hl59, hl60]

theorem S_ge : (24074458 / 10000000 : ℝ) ≤ S := by
  have h := summable_pair.sum_add_tsum_nat_add 30
  rw [S, ← h]
  have htail : 0 ≤ ∑' k, pair (k + 30) := tsum_nonneg (fun k => pair_nonneg _)
  linarith [finite_sum_ge, htail]

/-- **Proved cap**: `γ(p) ≤ 1434/10000 = 0.1434`, below White's
`0.149272132` by exactly `0.005872132`; `γ = 0.15` falsified for
Green's `p`. -/
theorem gamma_le_1434 : gamma ≤ 1434 / 10000 := by
  have hB : (2 : ℝ) ≤ (1434 / 10000) * (24074458 / 10000000) ^ 3 := by norm_num
  have hS3 : (24074458 / 10000000 : ℝ) ^ 3 ≤ S ^ 3 :=
    pow_le_pow_left₀ (by norm_num) S_ge 3
  have hmul := mul_le_mul_of_nonneg_left hS3
    (show (0 : ℝ) ≤ 1434 / 10000 by norm_num)
  rw [gamma, div_le_iff₀ (pow_pos S_pos 3)]
  linarith [hB, hmul]

/-- EXACT WALL, proved for the Green route: no `γ ≤ γ(p)` reaches the
White threshold, so `gammaLedger_of_le_gamma` cannot supply
`WhiteCertificate`; a different test function is required. -/
theorem green_route_below_white :
    gamma ≤ 1434 / 10000 ∧ (1434 / 10000 : ℝ) < 0.149272132 ∧
    (0.149272132 : ℝ) - 1434 / 10000 = 0.005872132 ∧
    ¬ (0.15 : ℝ) ≤ gamma ∧
    ∀ γ : ℝ, γ ≤ gamma → γ < 0.149272132 := by
  refine ⟨gamma_le_1434, by norm_num, by norm_num, ?_, ?_⟩
  · intro h
    have := gamma_le_1434
    norm_num at h this
    linarith
  · intro γ hγ
    have := gamma_le_1434
    norm_num at this ⊢
    linarith

/-- Full bracket with falsifier/boundary controls. -/
theorem gamma_bracket :
    (1429 / 10000 : ℝ) < 14293 / 100000 ∧
    (14293 / 100000 : ℝ) ≤ gamma ∧ gamma ≤ 1434 / 10000 ∧
    (1434 / 10000 : ℝ) < 0.149272132 ∧
    (11429 / 20000 : ℝ) < 114293 / 200000 ∧
    (114293 / 200000 : ℝ) < 0.574636066 ∧
    (400000 / 114293 : ℝ) < 40000 / 11429 := by
  refine ⟨by norm_num, gamma_ge_14293, gamma_le_1434, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

end

end White241Cap

#print axioms White241Cap.tail50_le
#print axioms White241Cap.finite_mid_le
#print axioms White241Cap.S_le'
#print axioms White241Cap.gamma_ge_14293
#print axioms White241Cap.gammaLedger_14293
#print axioms White241Cap.greenWhiteInput_114293
#print axioms White241Cap.Alower_le_abs_amp
#print axioms White241Cap.finite_sum_ge
#print axioms White241Cap.S_ge
#print axioms White241Cap.gamma_le_1434
#print axioms White241Cap.green_route_below_white
#print axioms White241Cap.gamma_bracket
