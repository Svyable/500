/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LicensedRow

/-!
# Actual prime-pair domination

No PNT input is needed for the diagonal: the licensed one-dimensional
upper sieve prices it too. These finite interfaces are stated on the
same dyadic window and prime gate as Escape.powers.
-/

@[expose] public noncomputable section

open Finset Filter
open scoped BigOperators Nat Topology Classical

namespace LicensedRomanoff

def event (X k : ℕ) : Finset ℕ :=
  (Ioc X (2*X)).filter fun n => X < n - 2^k ∧ (n - 2^k).Prime

def pairCount (X k l : ℕ) : ℕ := (event X k ∩ event X l).card

def volume (W z : ℕ) : ℝ :=
  ∏ p ∈ (Ioc W z).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))

def remainder (z b : ℕ) : ℝ := ((z : ℝ) + 1) * (z : ℝ) ^ (8*b+16)

def error (b : ℕ) : ℝ := 8 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ))

theorem volume_nonneg (W z : ℕ) : 0 ≤ volume W z := by
  unfold volume
  apply Finset.prod_nonneg
  intro p hp
  have h := (Finset.mem_filter.mp hp).2.two_le
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast h
  have hi : (1 : ℝ) / p ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  linarith

private theorem prime_avoids {X k n W z p : ℕ} (hz : z ≤ X)
    (hn : n ∈ event X k) (hp : p ∈ (Ioc W z).filter Nat.Prime) :
    ¬ p ∣ n - 2^k := by
  obtain ⟨_, hgt, hPrime⟩ := Finset.mem_filter.mp hn
  obtain ⟨hI, hp'⟩ := Finset.mem_filter.mp hp
  intro hd
  have hle := Nat.le_of_dvd hPrime.pos hd
  rcases (Nat.dvd_prime hPrime).mp hd with h | h
  · exact hp'.ne_one h
  · have hpz := (Finset.mem_Ioc.mp hI).2
    omega

theorem pairCount_comm (X k l : ℕ) : pairCount X k l = pairCount X l k := by
  simp [pairCount, Finset.inter_comm]

theorem diagonal_bound {W z b X k : ℕ} (hW_log : 40 ≤ Real.log (W : ℝ))
    (hWz : W ≤ z) (hz : z ≤ X) (hb : 12 ≤ b)
    (hsmall : 4 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ)) ≤ 1 / 2)
    (hk : 2^k ≤ X) :
    (pairCount X k k : ℝ) ≤ X * volume W z * (1 + error b) + remainder z b := by
  have hN : 2*X/2 = X := by omega
  have hM : 2*X - X = X := by omega
  have h := JSP000704.card_sifted_1d_upper (N := 2*X) hW_log hWz hb hsmall
    (by simpa [hN] using hk)
  rw [hN, hM] at h
  have hsub : event X k ⊆ (Ioc X (2*X)).filter
      (fun n => ∀ p ∈ (Ioc W z).filter Nat.Prime, ¬ p ∣ n - 2^k) := by
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1, fun p hp => prime_avoids hz hn hp⟩
  have hc : (pairCount X k k : ℝ) ≤
      (((Ioc X (2*X)).filter
        (fun n => ∀ p ∈ (Ioc W z).filter Nat.Prime, ¬ p ∣ n - 2^k)).card : ℝ) := by
    unfold pairCount
    rw [Finset.inter_self]
    exact_mod_cast Finset.card_le_card hsub
  exact hc.trans (by simpa [volume, error, remainder] using h)

private theorem pair_bound_ordered {W z b X k l : ℕ}
    (hW_log : 40 ≤ Real.log (W : ℝ)) (hWz : W ≤ z) (hz : z ≤ X) (hb : 12 ≤ b)
    (hsmall : 4 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ)) ≤ 1 / 2)
    (hkl : k < l) (hl : 2^l ≤ X) :
    (pairCount X k l : ℝ) ≤
      X * (volume W z)^2 * singular W z (l-k) * (1 + error b) + remainder z b := by
  have hN : 2*X/2 = X := by omega
  have hM : 2*X - X = X := by omega
  have h := JSP000704.card_sifted_2d_upper (N := 2*X) hW_log hWz hb hsmall hkl
    (by simpa [hN] using hl)
  rw [hN, hM] at h
  have hsub : event X k ∩ event X l ⊆ (Ioc X (2*X)).filter
      (fun n => (∀ p ∈ (Ioc W z).filter Nat.Prime, ¬ p ∣ n - 2^k) ∧
        (∀ p ∈ (Ioc W z).filter Nat.Prime, ¬ p ∣ n - 2^l)) := by
    intro n hn
    obtain ⟨hk, hl⟩ := Finset.mem_inter.mp hn
    exact mem_filter.mpr ⟨(mem_filter.mp hk).1,
      ⟨fun p hp => prime_avoids hz hk hp, fun p hp => prime_avoids hz hl hp⟩⟩
  have hc : (pairCount X k l : ℝ) ≤
      (((Ioc X (2*X)).filter
        (fun n => (∀ p ∈ (Ioc W z).filter Nat.Prime, ¬ p ∣ n - 2^k) ∧
          (∀ p ∈ (Ioc W z).filter Nat.Prime, ¬ p ∣ n - 2^l))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hc.trans (by simpa [volume, singular, error, remainder, Finset.filter_filter] using h)

theorem pair_bound {W z b X k l : ℕ}
    (hW_log : 40 ≤ Real.log (W : ℝ)) (hWz : W ≤ z) (hz : z ≤ X) (hb : 12 ≤ b)
    (hsmall : 4 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ)) ≤ 1 / 2)
    (hkl : k ≠ l) (hk : 2^k ≤ X) (hl : 2^l ≤ X) :
    (pairCount X k l : ℝ) ≤
      X * (volume W z)^2 * singular W z (Nat.dist k l) *
        (1 + error b) + remainder z b := by
  rcases lt_or_gt_of_ne hkl with h | h
  · rw [Nat.dist_eq_sub_of_le h.le]
    exact pair_bound_ordered hW_log hWz hz hb hsmall h hl
  · rw [pairCount_comm X k l, Nat.dist_comm, Nat.dist_eq_sub_of_le h.le]
    exact pair_bound_ordered hW_log hWz hz hb hsmall h hk

/-- The precise finite analytic interface; all dependence on the cutoff
is now the scalar pair of inequalities J*volume ≤ B and J²*remainder ≤ X. -/
theorem actual_row_cost {W z b X J k : ℕ} {B : ℝ} (hk : k < J)
    (_hB : 0 ≤ B) (hW_log : 40 ≤ Real.log (W : ℝ)) (hWz : W ≤ z) (hz : z ≤ X)
    (hb : 12 ≤ b)
    (hsmall : 4 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ)) ≤ 1 / 2)
    (hpow : ∀ l < J, 2^l ≤ X)
    (hs : ∑ l ∈ (range J).erase k, singular W z (Nat.dist k l) ≤ 4*(J : ℝ))
    (hvol : (J : ℝ) * volume W z ≤ B)
    (hrem : (J : ℝ)^2 * remainder z b ≤ X) :
    (J : ℝ) * ∑ l ∈ range J, (pairCount X k l : ℝ) ≤
      (2*B + 8*B^2 + 2) * X := by
  have he : error b ≤ 1 := by unfold error; linarith
  have hV := volume_nonneg W z
  have hR : 0 ≤ remainder z b := by unfold remainder; positivity
  have hdiag := diagonal_bound hW_log hWz hz hb hsmall (hpow k hk)
  have hd : (pairCount X k k : ℝ) ≤ 2*X*volume W z + remainder z b := by
    have hh := mul_le_mul_of_nonneg_left (show 1 + error b ≤ 2 by linarith)
      (show 0 ≤ (X:ℝ)*volume W z by positivity)
    linarith
  have ho : ∀ l ∈ (range J).erase k, (pairCount X k l : ℝ) ≤
      2*(X:ℝ)*(volume W z)^2*singular W z (Nat.dist k l) + remainder z b := by
    intro l hl
    obtain ⟨hne, hlJ⟩ := mem_erase.mp hl
    have h := pair_bound hW_log hWz hz hb hsmall hne.symm (hpow k hk)
      (hpow l (mem_range.mp hlJ))
    have hS := singular_nonneg W z (Nat.dist k l)
    have hh := mul_le_mul_of_nonneg_left (show 1 + error b ≤ 2 by linarith)
      (show 0 ≤ (X:ℝ)*(volume W z)^2*singular W z (Nat.dist k l) by positivity)
    linarith
  have h := row_cost hk (Nat.cast_nonneg X) hR
    (fun l => (pairCount X k l : ℝ)) (fun l => singular W z (Nat.dist k l))
    hd ho hs
  have hJ : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  have hJ2 : (J : ℝ) * remainder z b ≤ (J : ℝ)^2 * remainder z b := by
    nlinarith [mul_le_mul_of_nonneg_right hJ (show 0 ≤ (J:ℝ)*remainder z b by positivity)]
  have hvol2 := pow_le_pow_left₀ (show 0 ≤ (J:ℝ)*volume W z by positivity) hvol 2
  nlinarith only [h, hrem, hJ2,
    mul_le_mul_of_nonneg_left hvol (show 0 ≤ 2*(X:ℝ) by positivity),
    mul_le_mul_of_nonneg_left hvol2 (show 0 ≤ 8*(X:ℝ) by positivity)]

end LicensedRomanoff

#print axioms LicensedRomanoff.actual_row_cost
