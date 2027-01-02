/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-!
# Three residue buckets for finite prime-multiple blocks

An exact elementary finite bound for Erdős 1143 in the range of interval
length at least three times the largest prime. The modulus-three argument
is separate from the stronger asymptotic arithmetic-Kakeya estimates
of Green–Ruzsa and Katz–Tao. No conjecture resolution or priority claim.

The prime set below comprises only primes greater than three.
-/

@[expose] public section

namespace Erdos1143Residue

open Finset

/-- Distinct positions divisible by one of the specified primes. -/
def covered (P : Finset ℕ) (a k : ℕ) : Finset ℕ :=
  (Ioc a (a + k)).filter fun x => ∃ p ∈ P, p ∣ x

/-- First multiple of positive p strictly after a. -/
def start (a p : ℕ) : ℕ := a + p - a % p

/-- The member of the three-term progression in the selected residue class. -/
def pick (a p r : ℕ) : ℕ :=
  if a % 3 = r then a else if (a + p) % 3 = r then a + p else a + 2 * p

def bucket (S : Finset ℕ) (r : ℕ) : Finset ℕ := S.filter fun x => x % 3 = r

theorem pick_cases (a p r : ℕ) :
    pick a p r = a ∨ pick a p r = a + p ∨ pick a p r = a + 2 * p := by
  unfold pick
  split_ifs <;> simp

theorem pick_mod {a p r : ℕ} (hp : p % 3 ≠ 0) (hr : r < 3) :
    pick a p r % 3 = r := by
  unfold pick
  split_ifs with h₁ h₂
  · exact h₁
  · exact h₂
  · have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hpp : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rw [Nat.add_mod a p 3] at h₂
    rw [Nat.add_mod a (2 * p) 3, Nat.mul_mod 2 p 3]
    rcases ha with ha | ha | ha <;> rcases hpp with hpp | hpp <;>
      rw [ha] at h₁ <;> rw [ha, hpp] at h₂ ⊢ <;>
      norm_num at h₂ ⊢ <;> omega

theorem triple_gap {a p x y : ℕ}
    (hx : x = a ∨ x = a + p ∨ x = a + 2 * p)
    (hy : y = a ∨ y = a + p ∨ y = a + 2 * p) (hne : x ≠ y) :
    (x - y) + (y - x) = p ∨ (x - y) + (y - x) = 2 * p := by
  rcases hx with h | h | h <;> rcases hy with h' | h' | h' <;> omega

theorem odd_gap_unique {p q d : ℕ} (hp : p % 2 = 1) (hq : q % 2 = 1)
    (hdp : d = p ∨ d = 2 * p) (hdq : d = q ∨ d = 2 * q) : p = q := by
  rcases hdp with h | h <;> rcases hdq with h' | h' <;> omega

theorem start_dvd (a p : ℕ) (hp : 0 < p) : p ∣ start a p := by
  have h := Nat.div_add_mod a p
  have hm := Nat.mod_lt a hp
  have hsub : p ∣ a - a % p := ⟨a / p, by omega⟩
  have he : start a p = (a - a % p) + p := by
    unfold start
    have := Nat.mod_le a p
    omega
  rw [he]
  exact Nat.dvd_add hsub (dvd_refl p)

theorem pick_covered {P : Finset ℕ} {a k M p r : ℕ}
    (hp : p ∈ P) (hpos : 0 < p) (hle : p ≤ M) (hk : 3 * M ≤ k) :
    pick (start a p) p r ∈ covered P a k := by
  classical
  have hm := Nat.mod_lt a hpos
  have hs : a < start a p := by unfold start; omega
  have htop : start a p + 2 * p ≤ a + k := by unfold start; omega
  have hd := start_dvd a p hpos
  have h2 : p ∣ 2 * p := dvd_mul_left p 2
  rw [covered, Finset.mem_filter, Finset.mem_Ioc]
  rcases pick_cases (start a p) p r with h | h | h
  · rw [h]
    exact ⟨⟨hs, by omega⟩, p, hp, hd⟩
  · rw [h]
    exact ⟨⟨by omega, by omega⟩, p, hp, Nat.dvd_add hd (dvd_refl p)⟩
  · rw [h]
    exact ⟨⟨by omega, htop⟩, p, hp, Nat.dvd_add hd h2⟩

theorem prime_mod_three_ne_zero {p : ℕ} (hp : p.Prime) (hgt : 3 < p) :
    p % 3 ≠ 0 := by
  intro h
  have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
  have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
  omega

/-- Every prime contributes a distinct pair to each chosen pair of residue buckets. -/
theorem pair_bucket_capacity (P : Finset ℕ) (a k M r s : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ≤ M) (hk : 3 * M ≤ k)
    (hr : r < 3) (hs : s < 3) (hrs : r ≠ s) :
    P.card ≤ (bucket (covered P a k) r).card * (bucket (covered P a k) s).card := by
  classical
  let f : ℕ → ℕ × ℕ := fun p => (pick (start a p) p r, pick (start a p) p s)
  have hmem (p : ℕ) (h : p ∈ P) (i : ℕ) (hi : i < 3) :
      pick (start a p) p i ∈ bucket (covered P a k) i := by
    rw [bucket, Finset.mem_filter]
    exact ⟨pick_covered h (hp p h).1.pos (hp p h).2.2 hk,
      pick_mod (prime_mod_three_ne_zero (hp p h).1 (hp p h).2.1) hi⟩
  have hc : P.card ≤ ((bucket (covered P a k) r) ×ˢ
      (bucket (covered P a k) s)).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro p h
      exact Finset.mem_product.mpr ⟨hmem p h r hr, hmem p h s hs⟩
    · intro p hpp q hqq he
      have hp' := hp p hpp
      have hq' := hp q hqq
      have hpgt := hp'.2.1
      have hqgt := hq'.2.1
      have hop := hp'.1.eq_two_or_odd.resolve_left (by omega)
      have hoq := hq'.1.eq_two_or_odd.resolve_left (by omega)
      have hm₁ := pick_mod (a := start a p) (r := r)
        (prime_mod_three_ne_zero hp'.1 hp'.2.1) hr
      have hm₂ := pick_mod (a := start a p) (r := s)
        (prime_mod_three_ne_zero hp'.1 hp'.2.1) hs
      have hn : pick (start a p) p r ≠ pick (start a p) p s := by
        intro h
        rw [h] at hm₁
        exact hrs (hm₁.symm.trans hm₂)
      have hn' : pick (start a q) q r ≠ pick (start a q) q s := by
        intro h
        have h₁ := congrArg Prod.fst he
        have h₂ := congrArg Prod.snd he
        change pick (start a p) p r = pick (start a q) q r at h₁
        change pick (start a p) p s = pick (start a q) q s at h₂
        exact hn (h₁.trans (h.trans h₂.symm))
      have hg := triple_gap (pick_cases (start a p) p r) (pick_cases (start a p) p s) hn
      have hg' := triple_gap (pick_cases (start a q) q r) (pick_cases (start a q) q s) hn'
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      change pick (start a p) p r = pick (start a q) q r at h₁
      change pick (start a p) p s = pick (start a q) q s at h₂
      rw [← h₁, ← h₂] at hg'
      exact odd_gap_unique hop hoq hg hg'
  rwa [Finset.card_product] at hc

theorem bucket_card_sum (S : Finset ℕ) :
    (bucket S 0).card + (bucket S 1).card + (bucket S 2).card = S.card := by
  classical
  let T := S.filter fun x => ¬ x % 3 = 0
  have h₀ := Finset.card_filter_add_card_filter_not (s := S) (fun x => x % 3 = 0)
  have h₁ := Finset.card_filter_add_card_filter_not (s := T) (fun x => x % 3 = 1)
  have hT₁ : T.filter (fun x => x % 3 = 1) = bucket S 1 := by
    ext x
    simp only [T, bucket, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, _⟩, h₁⟩
      exact ⟨hx, h₁⟩
    · rintro ⟨hx, h₁⟩
      exact ⟨⟨hx, by omega⟩, h₁⟩
  have hT₂ : T.filter (fun x => ¬ x % 3 = 1) = bucket S 2 := by
    ext x
    simp only [T, bucket, Finset.mem_filter]
    have hm := Nat.mod_lt x (by decide : 0 < 3)
    constructor
    · rintro ⟨⟨hx, h₀⟩, h₁⟩
      exact ⟨hx, by omega⟩
    · rintro ⟨hx, h₂⟩
      exact ⟨⟨hx, by omega⟩, by omega⟩
  change (bucket S 0).card + T.card = S.card at h₀
  rw [hT₁, hT₂] at h₁
  omega

/-- Three residue classes yield the exact finite inequality 9 |P| ≤ |S|². -/
theorem nine_mul_card_le_square (P : Finset ℕ) (a k M : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ≤ M) (hk : 3 * M ≤ k) :
    9 * P.card ≤ (covered P a k).card ^ 2 := by
  let S := covered P a k
  let x := (bucket S 0).card
  let y := (bucket S 1).card
  let z := (bucket S 2).card
  have hxy : P.card ≤ x * y := pair_bucket_capacity P a k M 0 1 hp hk
    (by decide) (by decide) (by decide)
  have hxz : P.card ≤ x * z := pair_bucket_capacity P a k M 0 2 hp hk
    (by decide) (by decide) (by decide)
  have hyz : P.card ≤ y * z := pair_bucket_capacity P a k M 1 2 hp hk
    (by decide) (by decide) (by decide)
  have hsum : x + y + z = S.card := bucket_card_sum S
  have hxy' : (P.card : ℤ) ≤ (x : ℤ) * y := by exact_mod_cast hxy
  have hxz' : (P.card : ℤ) ≤ (x : ℤ) * z := by exact_mod_cast hxz
  have hyz' : (P.card : ℤ) ≤ (y : ℤ) * z := by exact_mod_cast hyz
  have hsq : (9 : ℤ) * P.card ≤ ((x : ℤ) + y + z) ^ 2 := by
    nlinarith [sq_nonneg ((x : ℤ) - y), sq_nonneg ((x : ℤ) - z),
      sq_nonneg ((y : ℤ) - z)]
  have h : 9 * P.card ≤ (x + y + z) ^ 2 := by exact_mod_cast hsq
  rw [hsum] at h
  exact h

/-- Exact single-prime sharp control; all three residue buckets contain one point. -/
theorem sharp_single : covered {5} 0 15 = {5, 10, 15} := by decide

end Erdos1143Residue
