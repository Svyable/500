/-
Erdős #241 — attacking the White γ-ledger certificate (`GammaLedger`,
`WhiteGammaAssembly.lean`, #422).

Label: THEOREM (classical Green 2001, unconditional improvement of the
`1/7` weakening) + EXACT WALL (White certificate still assumed, not
proved).  No White constant is claimed.

Finding: the landed Theorem-12 route never needed the weakening
`γ(p) > 1/7`.  `Green241Assembly.thm6_of_smoothing` proves the ledger
at Green's actual smoothing constant `Green241.gamma = 2/S^3` in
fourth-power error form, and the landed exact bound
`Green241.S_le : S ≤ 2407577/10^6 + (105/100)·(3/5)/273` certifies
`γ(p) ≥ 1429/10000 = 0.1429 > 1/7` (checker `check_white_ledger.py`,
exact rationals; `143/1000` and even `14291/100000` are NOT certified
by `S_le`, falsifier controls).  Linearizing the error exactly as
`thm12_unconditional` does — including the case split, since naive
ledger monotonicity in `γ` fails when `1 - 2048·thm12Error < 0` —
gives `GammaLedger γ` for every `0 ≤ γ ≤ γ(p)`, in particular the
explicit rational `γ = 1429/10000`.  Through
`White241Gamma.gammaAssembly` this yields unconditionally
`GreenWhiteInput (11429/20000)`, `11429/20000 > 4/7`, cube constant
`40000/11429 < 7/2`: a strict, if small, improvement of Green's
`(7/2)^(1/3)` from Green's own test function (Green 2001 credit;
ours is the formalization and the un-weakening).

EXACT WALL, unchanged in shape, now with exact gap: White's constant
needs `GammaLedger γ` for some `γ ≥ 0.149272132`
(`WhiteCertificate` below), i.e. `0.006372132` above the explicit
`1429/10000` certified here.  Numerically `γ(p) ≈ 0.1429633`
(checker, computational only), so Green's `p` cannot supply it; the
smallest remaining obligation is a smoothing certificate for a
different test function (White 2024, published, not ours) proving
`∀ N v X (_ : NeZero (2*N+v)) f, 0 < N → 0 < v → 4 ∣ v → 0 < X →
2*X < 2*N+v → SupportedMass N v f →
γ * N^4 * (1 - 2048 * thm12Error N v X) ≤ lowEnergy N v X f`
at some `γ ≥ 0.149272132`, in this error shape or with the assembly
error term re-derived for that test function.
-/
import WhiteGammaAssembly

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open Finset Real

namespace White241Ledger

open Green241Assembly Green241Fourier White241Gamma

noncomputable section

/-- Explicit rational below Green's `γ(p)`, strictly above `1/7`,
certified by the landed exact bound `Green241.S_le`. -/
theorem gamma_ge_1429 : (1429 / 10000 : ℝ) ≤ Green241.gamma := by
  have hB3 :
      (2407577 / 1000000 + (105 / 100) * (3 / 5) / 273 : ℝ) ^ 3 ≤
        2 / (1429 / 10000) := by norm_num
  have hS3 : Green241.S ^ 3 ≤ 2 / (1429 / 10000) :=
    (pow_le_pow_left₀ Green241.S_nonneg Green241.S_le 3).trans hB3
  have hmul := mul_le_mul_of_nonneg_left hS3
    (show (0 : ℝ) ≤ 1429 / 10000 by norm_num)
  have h2 : (1429 / 10000 : ℝ) * (2 / (1429 / 10000)) = 2 := by norm_num
  rw [h2] at hmul
  rw [Green241.gamma, le_div_iff₀ (pow_pos Green241.S_pos 3)]
  exact hmul

/-- The γ-ledger at every `0 ≤ γ ≤ γ(p)`: Theorem 6 smoothing
(`thm6_of_smoothing`, at `γ(p)` itself) plus the same linearization
case split as `thm12_unconditional`.  The split is load-bearing:
for `1 - 2048·thm12Error < 0` the ledger is not monotone in `γ`,
but then the left side is `≤ 0 ≤ lowEnergy`. -/
theorem gammaLedger_of_le_gamma {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ Green241.gamma) : GammaLedger γ := by
  intro N v X hne f hN hv hv4 hX hX2 hf
  have := hne
  by_cases hsmall : 512 * thm12Error N v X ≤ 1
  · have hδ : 0 ≤ 1 - 512 * thm12Error N v X := by linarith
    have h6 := thm6_of_smoothing hN hv hv4 hX hX2 hf hδ
    have herr0 := thm12Error_nonneg hN hv hX
    have hbern := one_sub_pow_four_ge
      (δ := 512 * thm12Error N v X) (by positivity)
    have hlin : 1 - 2048 * thm12Error N v X ≤
        (1 - 512 * thm12Error N v X) ^ 4 := by
      convert hbern using 1
      ring
    have step1 : γ * (N : ℝ) ^ 4 * (1 - 2048 * thm12Error N v X) ≤
        γ * (N : ℝ) ^ 4 * (1 - 512 * thm12Error N v X) ^ 4 :=
      mul_le_mul_of_nonneg_left hlin
        (mul_nonneg hγ0 (by positivity))
    have step2 : γ * (N : ℝ) ^ 4 * (1 - 512 * thm12Error N v X) ^ 4 ≤
        Green241.gamma * (N : ℝ) ^ 4 *
          (1 - 512 * thm12Error N v X) ^ 4 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hγ (by positivity)) (by positivity)
    exact (step1.trans step2).trans h6
  · have hE0 : 0 ≤ lowEnergy N v X f := by
      unfold Green241Fourier.lowEnergy
      exact sum_nonneg fun _ _ => by positivity
    have hneg : 1 - 2048 * thm12Error N v X ≤ 0 := by
      have h1 : (1 : ℝ) < 512 * thm12Error N v X := lt_of_not_ge hsmall
      linarith
    have hle0 : γ * (N : ℝ) ^ 4 * (1 - 2048 * thm12Error N v X) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hγ0 (by positivity)) hneg
    exact hle0.trans hE0

/-- Positive control: the ledger at Green's `γ(p)` itself. -/
theorem gammaLedger_green : GammaLedger Green241.gamma :=
  gammaLedger_of_le_gamma
    (by linarith [Green241.gamma_gt]) le_rfl

/-- **Explicit improvement**: `GammaLedger (1429/10000)`,
`1429/10000 > 1/7`, unconditional. -/
theorem gammaLedger_1429 : GammaLedger (1429 / 10000) :=
  gammaLedger_of_le_gamma (by norm_num) gamma_ge_1429

/-- Unconditional assembly at the improved constant:
`GreenWhiteInput (11429/20000)`, strictly beyond Green's `4/7`. -/
theorem greenWhiteInput_11429 :
    Erdos241Counting.GreenWhiteInput (11429 / 20000) := by
  have h := gammaAssembly (γ := 1429 / 10000) (by norm_num)
    gammaLedger_1429
  norm_num at h ⊢
  exact h

/-- Falsifier/boundary controls: the improvement is strict but does
not reach White — exact gap `0.149272132 - 1429/10000 = 0.006372132`,
cube constant `40000/11429 < 7/2`. -/
theorem improved_below_white :
    (1 / 7 : ℝ) < 1429 / 10000 ∧
    (1429 / 10000 : ℝ) < 0.149272132 ∧
    (0.149272132 : ℝ) - 1429 / 10000 = 0.006372132 ∧
    (4 / 7 : ℝ) < 11429 / 20000 ∧
    (11429 / 20000 : ℝ) < 0.574636066 ∧
    (40000 / 11429 : ℝ) < 7 / 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- The exact remaining obligation for White's constant, as a named
certificate: a γ-ledger at or above the White threshold.  Assumed,
not proved; Green's `p` numerically caps at `γ(p) ≈ 0.1429633`. -/
def WhiteCertificate : Prop :=
  ∃ γ : ℝ, 0.149272132 ≤ γ ∧ GammaLedger γ

theorem white_of_certificate (h : WhiteCertificate) :
    Erdos241Counting.GreenWhiteInput 0.574636066 := by
  obtain ⟨γ, hγ, hledger⟩ := h
  exact white_of_gammaLedger hγ hledger

end

end White241Ledger

#print axioms White241Ledger.gamma_ge_1429
#print axioms White241Ledger.gammaLedger_of_le_gamma
#print axioms White241Ledger.gammaLedger_green
#print axioms White241Ledger.gammaLedger_1429
#print axioms White241Ledger.greenWhiteInput_11429
#print axioms White241Ledger.improved_below_white
#print axioms White241Ledger.white_of_certificate
