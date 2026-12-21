import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CriticalShell

/-- Normalized beta coefficients B(n+1/2,1/2)/π. -/
noncomputable def betaCoeff : ℕ → ℝ
  | 0 => 1
  | n+1 => betaCoeff n * (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)

theorem betaCoeff_nonneg (n : ℕ) : 0 ≤ betaCoeff n := by
  induction n with
  | zero => norm_num [betaCoeff]
  | succ n ih =>
    rw [betaCoeff]
    exact div_nonneg (mul_nonneg ih (by positivity)) (by positivity)

theorem betaCoeff_sq_bound (n : ℕ) :
    betaCoeff n ^ 2 * ((n : ℝ) + 1) ≤ 1 := by
  induction n with
  | zero => norm_num [betaCoeff]
  | succ n ih =>
    rw [betaCoeff, Nat.cast_succ]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hd : 0 < 2 * (n : ℝ) + 2 := by linarith
    have hratio :
        (2 * (n : ℝ) + 1)^2 * ((n : ℝ) + 1 + 1) ≤
          (2 * (n : ℝ) + 2)^2 * ((n : ℝ) + 1) := by
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left hratio (sq_nonneg (betaCoeff n))
    have h2 := mul_le_mul_of_nonneg_right ih (sq_nonneg (2 * (n : ℝ) + 2))
    rw [div_pow, mul_pow, div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos hd)).2
    calc
      betaCoeff n ^ 2 * (2 * (n : ℝ) + 1)^2 * ((n : ℝ) + 1 + 1)
          = betaCoeff n ^ 2 * ((2 * (n : ℝ) + 1)^2 * ((n : ℝ) + 1 + 1)) := by ring
      _ ≤ betaCoeff n ^ 2 * ((2 * (n : ℝ) + 2)^2 * ((n : ℝ) + 1)) := h1
      _ = betaCoeff n ^ 2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 2)^2 := by ring
      _ ≤ 1 * (2 * (n : ℝ) + 2)^2 := h2

theorem exists_beta_small (K : ℝ) (_hK : 0 ≤ K) :
    ∃ n : ℕ, K * betaCoeff n < 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (K^2)
  refine ⟨n, ?_⟩
  have hb := betaCoeff_nonneg n
  have hsq := betaCoeff_sq_bound n
  by_contra! h
  have hp : 0 < betaCoeff n := by
    by_contra! hh
    have hz : betaCoeff n = 0 := le_antisymm hh hb
    norm_num [hz] at h
  have hlt := mul_lt_mul_of_pos_right (show K^2 < (n : ℝ) + 1 by linarith) (sq_pos_of_pos hp)
  have hge := mul_self_le_mul_self (show (0 : ℝ) ≤ 1 by norm_num) h
  nlinarith

/-- Any finite bound on a nonnegative normalized profile collapses if
    every such bound can be contracted by a common factor below one. -/
theorem envelope_zero {ι : Type*} [Nonempty ι] (f : ι → ℝ) (c : ℝ)
    (hf : ∀ i, 0 ≤ f i) (hc : c < 1)
    (hb : ∃ M : ℝ, ∀ i, f i ≤ M)
    (hcontract : ∀ M : ℝ, (∀ i, f i ≤ M) → ∀ i, f i ≤ c * M) :
    ∀ i, f i = 0 := by
  let s := Set.range f
  let m := sSup s
  have hs : s.Nonempty := Set.range_nonempty f
  have hb' : BddAbove s := by
    obtain ⟨M, hM⟩ := hb
    exact ⟨M, by rintro y ⟨i, rfl⟩; exact hM i⟩
  have hm : ∀ i, f i ≤ m := fun i => le_csSup hb' ⟨i, rfl⟩
  have hcm : m ≤ c * m := csSup_le hs (by
    rintro y ⟨i, rfl⟩
    exact hcontract m hm i)
  have hm0 : 0 ≤ m := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (hf i).trans (hm i)
  have hmzero : m = 0 := by
    by_contra hn
    have hp : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hn)
    nlinarith [mul_lt_mul_of_pos_right hc hp]
  intro i
  exact le_antisymm (hmzero ▸ hm i) (hf i)

/-- Abstract critical-shell conclusion. The integral-to-envelope estimate
    is an explicit hypothesis, not a scattering or integration theorem. -/
theorem critical_shell_zero {ι : Type*} [Nonempty ι]
    (F w : ι → ℝ) (K : ℝ) (hF : ∀ i, 0 ≤ F i)
    (hw : ∀ i, 0 < w i) (hK : 0 ≤ K)
    (hflat : ∀ n : ℕ, ∃ M : ℝ, ∀ i, F i ≤ M * (w i)^n)
    (htransfer : ∀ (n : ℕ) (M : ℝ),
      (∀ i, F i ≤ M * (w i)^n) →
      ∀ i, F i ≤ (K * betaCoeff n * M) * (w i)^n) :
    ∀ i, F i = 0 := by
  obtain ⟨n, hn⟩ := exists_beta_small K hK
  let f : ι → ℝ := fun i => F i / (w i)^n
  have hwp (i : ι) : 0 < (w i)^n := pow_pos (hw i) n
  have hf (i : ι) : 0 ≤ f i := div_nonneg (hF i) (hwp i).le
  have hbounded : ∃ M : ℝ, ∀ i, f i ≤ M := by
    obtain ⟨M, hM⟩ := hflat n
    exact ⟨M, fun i => (div_le_iff₀ (hwp i)).2 (hM i)⟩
  have hc : ∀ M : ℝ, (∀ i, f i ≤ M) → ∀ i, f i ≤ K * betaCoeff n * M := by
    intro M hM i
    exact (div_le_iff₀ (hwp i)).2
      (htransfer n M (fun j => (div_le_iff₀ (hwp j)).1 (hM j)) i)
  have hzero := envelope_zero f (K * betaCoeff n) hf hn hbounded hc
  intro i
  have hi : F i / (w i)^n = 0 := hzero i
  exact (div_eq_zero_iff.mp hi).resolve_right (ne_of_gt (hwp i))

/-- The regular Volterra coefficient and the critical Abel coefficient can be
    made simultaneously contractive. -/
theorem exists_regular_add_critical_small (A K : ℝ)
    (_hA : 0 ≤ A) (hK : 0 ≤ K) :
    ∃ n : ℕ, A / ((n : ℝ) + 1) + K * betaCoeff n < 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 * A) (4 * K ^ 2))
  refine ⟨n, ?_⟩
  have hnA : 2 * A < (n : ℝ) + 1 := by
    have hx := (le_max_left (2 * A) (4 * K ^ 2)).trans_lt hn
    linarith
  have hnK : 4 * K ^ 2 < (n : ℝ) + 1 := by
    have hx := (le_max_right (2 * A) (4 * K ^ 2)).trans_lt hn
    linarith
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hregular : A / ((n : ℝ) + 1) < 1 / 2 := by
    rw [div_lt_iff₀ hden]
    linarith
  have hb := betaCoeff_sq_bound n
  have hbn := betaCoeff_nonneg n
  have hcritical : K * betaCoeff n < 1 / 2 := by
    by_contra! hhalf
    have hprod_nonneg : 0 ≤ K * betaCoeff n := mul_nonneg hK hbn
    have hprod_sq : (1 / 2 : ℝ) ^ 2 ≤ (K * betaCoeff n) ^ 2 :=
      by
        simpa [pow_two] using
          (mul_self_le_mul_self (show (0 : ℝ) ≤ 1 / 2 by norm_num) hhalf)
    have hscaled := mul_lt_mul_of_pos_right hnK
      (show 0 < betaCoeff n ^ 2 by
        by_contra hzero
        have hz : betaCoeff n = 0 := sq_eq_zero_iff.mp
          (le_antisymm (le_of_not_gt hzero) (sq_nonneg _))
        rw [hz] at hhalf
        norm_num at hhalf)
    nlinarith
  linarith

/-- Scalar closure for the two terms produced by the audited backscattering
    estimate: a regular Volterra term and a boundary-critical Abel term. -/
theorem critical_shell_zero_two_term {ι : Type*} [Nonempty ι]
    (F w : ι → ℝ) (A K : ℝ) (hF : ∀ i, 0 ≤ F i)
    (hw : ∀ i, 0 < w i) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hflat : ∀ n : ℕ, ∃ M : ℝ, ∀ i, F i ≤ M * (w i) ^ n)
    (htransfer : ∀ (n : ℕ) (M : ℝ),
      (∀ i, F i ≤ M * (w i) ^ n) →
      ∀ i, F i ≤
        ((A / ((n : ℝ) + 1) + K * betaCoeff n) * M) * (w i) ^ n) :
    ∀ i, F i = 0 := by
  obtain ⟨n, hn⟩ := exists_regular_add_critical_small A K hA hK
  let f : ι → ℝ := fun i => F i / (w i) ^ n
  have hwp (i : ι) : 0 < (w i) ^ n := pow_pos (hw i) n
  have hf (i : ι) : 0 ≤ f i := div_nonneg (hF i) (hwp i).le
  have hbounded : ∃ M : ℝ, ∀ i, f i ≤ M := by
    obtain ⟨M, hM⟩ := hflat n
    exact ⟨M, fun i => (div_le_iff₀ (hwp i)).2 (hM i)⟩
  have hc : ∀ M : ℝ, (∀ i, f i ≤ M) →
      ∀ i, f i ≤ (A / ((n : ℝ) + 1) + K * betaCoeff n) * M := by
    intro M hM i
    exact (div_le_iff₀ (hwp i)).2
      (htransfer n M (fun j => (div_le_iff₀ (hwp j)).1 (hM j)) i)
  have hzero := envelope_zero f
    (A / ((n : ℝ) + 1) + K * betaCoeff n) hf hn hbounded hc
  intro i
  have hi : F i / (w i) ^ n = 0 := hzero i
  exact (div_eq_zero_iff.mp hi).resolve_right (ne_of_gt (hwp i))

#print axioms betaCoeff_sq_bound
#print axioms exists_beta_small
#print axioms envelope_zero
#print axioms critical_shell_zero
#print axioms exists_regular_add_critical_small
#print axioms critical_shell_zero_two_term

end CriticalShell

