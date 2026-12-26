/-
Copyright (c) 2026 Sven Hardy Benson. Apache-2.0.
A new Mathlib radical implementation of the signed payment argument
credited to Adam Henriksson (Palomar 2026-12-25-000225).
-/
module

public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace ShiftLedger
open UniqueFactorizationMonoid

/-- Natural logarithm on naturals, including Mathlib's zero convention. -/
def ℓ (n : ℕ) : ℝ := Real.log (n : ℝ)

/-- Factorial logarithm. -/
def L (n : ℕ) : ℝ := ℓ n.factorial

/-- Logarithm of Mathlib's squarefree radical. -/
def R (n : ℕ) : ℝ := ℓ (radical n)

theorem ℓ_nonneg (n : ℕ) : 0 ≤ ℓ n := by
  by_cases hn : n = 0
  · simp [ℓ, hn]
  · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)

theorem ℓ_mono {a b : ℕ} (h : a ≤ b) : ℓ a ≤ ℓ b := by
  by_cases ha : a = 0
  · simpa [ℓ, ha] using ℓ_nonneg b
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha) (by exact_mod_cast h)

theorem ℓ_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ℓ (a*b) = ℓ a + ℓ b := by
  unfold ℓ
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

theorem ℓ_pow (a b : ℕ) : ℓ (a^b) = b * ℓ a := by
  simp [ℓ, Nat.cast_pow, Real.log_pow]

theorem rad_pos (n : ℕ) : 0 < radical n := Nat.pos_of_ne_zero (radical_ne_zero (a := n))

theorem R_le {a : ℕ} (ha : 0 < a) : R a ≤ ℓ a :=
  ℓ_mono (Nat.le_of_dvd ha radical_dvd_self)

theorem R_dvd {a b : ℕ} (hab : a ∣ b) (hb : 0 < b) : R a ≤ R b :=
  ℓ_mono (Nat.le_of_dvd (rad_pos b) (radical_dvd_radical hab hb.ne'))

theorem R_mul (a b : ℕ) : R (a*b) ≤ R a + R b := by
  calc
    R (a*b) ≤ ℓ (radical a * radical b) :=
      ℓ_mono (Nat.le_of_dvd (Nat.mul_pos (rad_pos a) (rad_pos b)) radical_mul_dvd)
    _ = R a + R b := ℓ_mul (rad_pos a) (rad_pos b)

theorem rad_primorial {n k : ℕ} (h : ∀ p ∈ n.primeFactors, p ≤ k) :
    radical n ∣ primorial k := by
  rw [Nat.radical_eq_prod_primeFactors]
  apply (Nat.prod_primeFactors_dvd_iff (primorial_pos k).ne').mpr
  intro p hp
  exact (Nat.prime_of_mem_primeFactors hp).mem_primeFactors
    ((Nat.prime_of_mem_primeFactors hp).dvd_primorial_iff.mpr (h p hp))
    (primorial_pos k).ne'

/-- Elementary logarithmic lower bound for n!, proved by the one-step log
increment estimate (no Stirling theorem is assumed). -/
theorem factorial_log_lower (n : ℕ) (hn : 0 < n) : n * ℓ n - n ≤ L n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [ℓ, L]
  | succ n hn ih =>
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hstep : (n : ℝ) * (ℓ (n+1) - ℓ n) ≤ 1 := by
      unfold ℓ
      push_cast
      rw [← Real.log_div (by positivity) (by positivity)]
      have h := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) / n by positivity)
      have he : (n : ℝ) * (((n : ℝ) + 1) / n - 1) = 1 := by field_simp; ring
      linarith [mul_le_mul_of_nonneg_left h hn'.le]
    have hfac : L (n+1) = ℓ (n+1) + L n := by
      unfold L
      rw [Nat.factorial_succ, ℓ_mul (Nat.succ_pos n) (Nat.factorial_pos n)]
    push_cast
    linarith [hstep, hfac]

/-- The standard integer abc statement, expressed in the native Mathlib radical. -/
def Conjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a+b=c → a.Coprime b →
      (c:ℝ) ≤ K * ((radical (a*b*c) : ℕ) : ℝ)^(1+ε)

/-- All gcd charges are paid once by the logarithm of the difference. -/
def DifferenceBound (ε C : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a+b=c →
    ℓ c ≤ C + (1+ε)*(R a + R c + ℓ b)

/-- A Mathlib radical proof of the positive difference payment. -/
theorem difference_bound (abc : Conjecture) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ DifferenceBound ε C := by
  obtain ⟨K,hK,habc⟩ := abc ε hε
  let C := max 0 (Real.log K)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro a b c ha hb hc hsum
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have ga : g ∣ a := Nat.gcd_dvd_left _ _
  have gb : g ∣ b := Nat.gcd_dvd_right _ _
  have gc : g ∣ c := hsum ▸ dvd_add ga gb
  have ha' : 0 < a/g := Nat.div_pos (Nat.le_of_dvd ha ga) hg
  have hb' : 0 < b/g := Nat.div_pos (Nat.le_of_dvd hb gb) hg
  have hc' : 0 < c/g := Nat.div_pos (Nat.le_of_dvd hc gc) hg
  have hsum' : a/g + b/g = c/g := by rw [← Nat.add_div_of_dvd_right ga, hsum]
  have hcop : (a/g).Coprime (b/g) := Nat.coprime_div_gcd_div_gcd hg
  have habc' := habc (a/g) (b/g) (c/g) ha' hb' hc' hsum' hcop
  have hr : 0 < ((radical (a/g * (b/g) * (c/g)) : ℕ) : ℝ) := by
    exact_mod_cast rad_pos _
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hc') habc'
  rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos hr _).ne', Real.log_rpow hr] at hlog
  change ℓ (c/g) ≤ Real.log K + (1+ε)*R (a/g * (b/g) * (c/g)) at hlog
  have hrad : R (a/g * (b/g) * (c/g)) ≤ R a + R c + ℓ (b/g) := by
    linarith [R_mul (a/g * (b/g)) (c/g), R_mul (a/g) (b/g),
      R_dvd (Nat.div_dvd_of_dvd ga) ha, R_dvd (Nat.div_dvd_of_dvd gc) hc, R_le hb']
  have hbLog : ℓ b = ℓ (b/g) + ℓ g := by
    rw [← ℓ_mul hb' hg, Nat.div_mul_cancel gb]
  have hcLog : ℓ c = ℓ (c/g) + ℓ g := by
    rw [← ℓ_mul hc' hg, Nat.div_mul_cancel gc]
  have hcost := mul_le_mul_of_nonneg_left hrad (show 0 ≤ 1+ε by linarith)
  have hpay := mul_nonneg hε.le (ℓ_nonneg g)
  have hconst : Real.log K ≤ C := le_max_right _ _
  rw [hbLog, hcLog]
  linarith only [hlog, hcost, hpay, hconst]

/-- Signed differences obey the same payment ledger, because either the
difference already covers the larger magnitude or one magnitude is the
sum of the other magnitude and the difference. -/
theorem signed_bound {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (h : DifferenceBound ε C)
    {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hd : x ≠ y) :
    ℓ x.natAbs ≤ C + (1+ε)*(R x.natAbs + R y.natAbs + ℓ (x-y).natAbs) := by
  have hx' := Int.natAbs_pos.mpr hx
  have hy' := Int.natAbs_pos.mpr hy
  have hd' := Int.natAbs_pos.mpr (sub_ne_zero.mpr hd)
  by_cases hsmall : x.natAbs ≤ (x-y).natAbs
  · have hlog := ℓ_mono hsmall
    have hrad : 0 ≤ R x.natAbs + R y.natAbs := add_nonneg (ℓ_nonneg _) (ℓ_nonneg _)
    have hp := mul_nonneg hε.le (ℓ_nonneg (x-y).natAbs)
    have hrad' := mul_nonneg (show 0 ≤ 1+ε by linarith) hrad
    linarith
  · by_cases horder : x.natAbs ≤ y.natAbs
    · have he : x.natAbs + (x-y).natAbs = y.natAbs := by omega
      exact (ℓ_mono horder).trans (h _ _ _ hx' hd' hy' he)
    · have he : y.natAbs + (x-y).natAbs = x.natAbs := by omega
      simpa [add_comm (R y.natAbs) (R x.natAbs)] using h _ _ _ hy' hd' hx' he

end ShiftLedger
