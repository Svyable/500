import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace LogCut
open Filter

def LogQuestion : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ p k : ℕ, p.Prime ∧ p ^ k ∣ (2 * n).choose n ∧ c * Real.log n ≤ k

def FiniteBases : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
    ∃ p k : ℕ, p.Prime ∧ p ≤ 2^K ∧ p ^ k ∣ (2 * n).choose n ∧ 2*n ≤ 2^(K*k)

theorem cutoff {n p k K : ℕ} (hn : 1 < n) (hp : p.Prime)
    (hd : p^k ∣ (2*n).choose n) (hk : 2*n ≤ 2^(K*k)) : p ≤ 2^K := by
  have ha := (hp.pow_dvd_iff_le_factorization (Nat.choose_pos (by omega)).ne').mp hd
  have hb := Nat.pow_factorization_choose_le (p := p) (k := n) (n := 2*n) (by omega)
  have h : p^k ≤ 2^(K*k) := (Nat.pow_le_pow_right hp.pos ha).trans (hb.trans hk)
  have h0 : k ≠ 0 := by
    rintro rfl
    simp at hk
    omega
  rw [pow_mul] at h
  exact le_of_not_gt fun he => (Nat.pow_lt_pow_left he h0).not_ge h

theorem reduction : LogQuestion ↔ FiniteBases := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨K,hK⟩ := exists_nat_gt (2 / (c * Real.log 2))
    have hK' := (div_lt_iff₀ (mul_pos hc hl)).mp hK
    have hpos : 0 < K := by
      by_contra! hz
      norm_num [Nat.eq_zero_of_le_zero hz] at hK'
    refine ⟨K,hpos,?_⟩
    filter_upwards [h,eventually_ge_atTop 2] with n hn hn2
    obtain ⟨p,k,hp,hd,hk⟩ := hn
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hb : 2*n ≤ 2^(K*k) := by
      have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2) h2
      have he : Real.log (2*(n:ℝ)) ≤ Real.log ((2:ℝ)^(K*k)) := by
        rw [Real.log_mul (by norm_num) (by linarith), Real.log_pow, Nat.cast_mul]
        calc
          _ ≤ 2 * Real.log n := by linarith
          _ ≤ K * (c * Real.log 2) * Real.log n :=
            mul_le_mul_of_nonneg_right hK'.le (by linarith)
          _ = K * (c * Real.log n) * Real.log 2 := by ring
          _ ≤ _ := by gcongr
      exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp he
    exact ⟨p,k,hp,cutoff (by omega) hp hd hb,hd,hb⟩
  · rintro ⟨K,hK,h⟩
    refine ⟨1 / (K * Real.log 2), by positivity, ?_⟩
    filter_upwards [h,eventually_ge_atTop 1] with n hn hn1
    obtain ⟨p,k,hp,_,hd,hb⟩ := hn
    refine ⟨p,k,hp,hd,?_⟩
    have hh : (n:ℝ) ≤ (2:ℝ)^(K*k) := by exact_mod_cast (show n ≤ 2^(K*k) by omega)
    have he := Real.log_le_log (by positivity) hh
    rw [Real.log_pow,Nat.cast_mul] at he
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith


def carries (n p : ℕ) :=
  ((Finset.Ico 1 (Nat.log p (n+n)+1)).filter
    (fun i => p^i ≤ n % p^i + n % p^i)).card

theorem carry_eq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    carries n p = ((2*n).choose n).factorization p := by
  rw [two_mul, Nat.factorization_choose' (b := Nat.log p (n+n)+1) hp (by omega)]
  rfl

theorem failure : ¬ LogQuestion ↔
    ∀ K : ℕ, 0 < K → ∀ N : ℕ, ∃ n ≥ N, ∀ p : ℕ, p.Prime → p ≤ 2^K →
      2^(K * carries n p) < 2*n := by
  rw [reduction]
  constructor
  · intro h K hk N
    by_contra! bad
    apply h
    refine ⟨K,hk,?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨p,hp,hb,he⟩ := bad n hn
    refine ⟨p,carries n p,hp,hb,?_,he⟩
    rw [carry_eq hp]
    exact Nat.ordProj_dvd _ _
  · rintro h ⟨K,hk,ht⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 ht
    obtain ⟨n,hn,ha⟩ := h K hk N
    obtain ⟨p,k,hp,hb,hd,he⟩ := hN n hn
    have hu := ha p hp hb
    rw [carry_eq hp] at hu
    have hle := (hp.pow_dvd_iff_le_factorization (Nat.choose_pos (by omega)).ne').mp hd
    exact hu.not_ge (he.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left K hle)))

#print axioms reduction
#print axioms failure
end LogCut
