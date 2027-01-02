/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Residue
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-!
# Parity refinements of the three residue bucket bound

Each odd prime supplies one same-parity edge and two opposite-parity edges
between distinct residues modulo three. The edge itself determines the prime.
These finite capacities do not settle the asymptotic conjecture.
-/

@[expose] public section

namespace Erdos1143Residue

open Finset

/-- Each of the three residue buckets is split again by parity. -/
def parityBucket (S : Finset ℕ) (r t : ℕ) : Finset ℕ :=
  (bucket S r).filter fun x => x % 2 = t

/-- The two possible parity patterns of a residue-pair edge. -/
def parityPair (S : Finset ℕ) (r s : ℕ) (same : Bool) : Finset (ℕ × ℕ) :=
  if same then
    (parityBucket S r 0 ×ˢ parityBucket S s 0) ∪
      (parityBucket S r 1 ×ˢ parityBucket S s 1)
  else
    (parityBucket S r 0 ×ˢ parityBucket S s 1) ∪
      (parityBucket S r 1 ×ˢ parityBucket S s 0)

def pairCapacity (S : Finset ℕ) (r s : ℕ) (same : Bool) : ℕ :=
  if same then
    (parityBucket S r 0).card * (parityBucket S s 0).card +
      (parityBucket S r 1).card * (parityBucket S s 1).card
  else
    (parityBucket S r 0).card * (parityBucket S s 1).card +
      (parityBucket S r 1).card * (parityBucket S s 0).card

/-- Across all three unordered residue pairs, with smaller residue first. -/
def parityEdges (S : Finset ℕ) (same : Bool) : Finset (ℕ × ℕ) :=
  parityPair S 0 1 same ∪ parityPair S 0 2 same ∪ parityPair S 1 2 same

def parityCapacity (S : Finset ℕ) (same : Bool) : ℕ :=
  pairCapacity S 0 1 same + pairCapacity S 0 2 same + pairCapacity S 1 2 same

theorem card_parityPair_le (S : Finset ℕ) (r s : ℕ) (same : Bool) :
    (parityPair S r s same).card ≤ pairCapacity S r s same := by
  cases same
  · simpa [parityPair, pairCapacity, Finset.card_product] using
      Finset.card_union_le (parityBucket S r 0 ×ˢ parityBucket S s 1)
        (parityBucket S r 1 ×ˢ parityBucket S s 0)
  · simpa [parityPair, pairCapacity, Finset.card_product] using
      Finset.card_union_le (parityBucket S r 0 ×ˢ parityBucket S s 0)
        (parityBucket S r 1 ×ˢ parityBucket S s 1)

theorem card_parityEdges_le (S : Finset ℕ) (same : Bool) :
    (parityEdges S same).card ≤ parityCapacity S same := by
  have h := Finset.card_union_le (parityPair S 0 1 same ∪ parityPair S 0 2 same)
    (parityPair S 1 2 same)
  have h' := Finset.card_union_le (parityPair S 0 1 same) (parityPair S 0 2 same)
  have h₁ := card_parityPair_le S 0 1 same
  have h₂ := card_parityPair_le S 0 2 same
  have h₃ := card_parityPair_le S 1 2 same
  unfold parityEdges parityCapacity
  omega

/-- Orientation by residue, not by numerical size. -/
def orient (x y : ℕ) : ℕ × ℕ :=
  if x % 3 < y % 3 then (x, y) else (y, x)

def edgeGap (e : ℕ × ℕ) : ℕ := (e.1 - e.2) + (e.2 - e.1)

theorem orient_gap (x y : ℕ) :
    edgeGap (orient x y) = (x - y) + (y - x) := by
  unfold orient edgeGap
  split_ifs
  · rfl
  · exact Nat.add_comm _ _

theorem orient_sum (x y : ℕ) :
    (orient x y).1 + (orient x y).2 = x + y := by
  unfold orient
  split_ifs
  · rfl
  · exact Nat.add_comm _ _

theorem ordered_mem_parityEdges {S : Finset ℕ} {x y : ℕ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x % 3 < y % 3) (same : Bool)
    (hpar : if same then x % 2 = y % 2 else x % 2 ≠ y % 2) :
    (x, y) ∈ parityEdges S same := by
  have hm (z r t : ℕ) (hz : z ∈ S) (hr : z % 3 = r) (ht : z % 2 = t) :
      z ∈ parityBucket S r t := by
    rw [parityBucket, Finset.mem_filter, bucket, Finset.mem_filter]
    exact ⟨⟨hz, hr⟩, ht⟩
  have hpair (r s : ℕ) (hr : x % 3 = r) (hs : y % 3 = s) :
      (x, y) ∈ parityPair S r s same := by
    cases same
    · change x % 2 ≠ y % 2 at hpar
      change (x, y) ∈ (parityBucket S r 0 ×ˢ parityBucket S s 1) ∪
        (parityBucket S r 1 ×ˢ parityBucket S s 0)
      apply Finset.mem_union.mpr
      by_cases hp : x % 2 = 0
      · exact Or.inl (Finset.mem_product.mpr
          ⟨hm x r 0 hx hr hp, hm y s 1 hy hs (by omega)⟩)
      · exact Or.inr (Finset.mem_product.mpr
          ⟨hm x r 1 hx hr (by omega), hm y s 0 hy hs (by omega)⟩)
    · change x % 2 = y % 2 at hpar
      change (x, y) ∈ (parityBucket S r 0 ×ˢ parityBucket S s 0) ∪
        (parityBucket S r 1 ×ˢ parityBucket S s 1)
      apply Finset.mem_union.mpr
      by_cases hp : x % 2 = 0
      · exact Or.inl (Finset.mem_product.mpr
          ⟨hm x r 0 hx hr hp, hm y s 0 hy hs (by omega)⟩)
      · exact Or.inr (Finset.mem_product.mpr
          ⟨hm x r 1 hx hr (by omega), hm y s 1 hy hs (by omega)⟩)
  have hc : (x % 3 = 0 ∧ y % 3 = 1) ∨
      (x % 3 = 0 ∧ y % 3 = 2) ∨ (x % 3 = 1 ∧ y % 3 = 2) := by omega
  unfold parityEdges
  rcases hc with h | h | h
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (hpair 0 1 h.1 h.2))))
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (hpair 0 2 h.1 h.2))))
  · exact Finset.mem_union.mpr (Or.inr (hpair 1 2 h.1 h.2))

theorem orient_mem_parityEdges {S : Finset ℕ} {x y : ℕ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x % 3 ≠ y % 3) (same : Bool)
    (hpar : if same then x % 2 = y % 2 else x % 2 ≠ y % 2) :
    orient x y ∈ parityEdges S same := by
  unfold orient
  split_ifs with h
  · exact ordered_mem_parityEdges hx hy h same hpar
  · exact ordered_mem_parityEdges hy hx (by omega) same
      (by cases same <;> simpa [eq_comm] using hpar)

theorem mod_step_ne (x p : ℕ) (hp : p % 3 ≠ 0) :
    x % 3 ≠ (x + p) % 3 := by
  rw [Nat.add_mod x p 3]
  omega

theorem mod_double_ne (x p : ℕ) (hp : p % 3 ≠ 0) :
    x % 3 ≠ (x + 2 * p) % 3 := by
  rw [Nat.add_mod x (2 * p) 3, Nat.mul_mod 2 p 3, show (2 : ℕ) % 3 = 2 by decide]
  omega

theorem three_positions_covered {P : Finset ℕ} {a k M p : ℕ}
    (hp : p ∈ P) (hpos : 0 < p) (hle : p ≤ M) (hk : 3 * M ≤ k) :
    start a p ∈ covered P a k ∧
      start a p + p ∈ covered P a k ∧ start a p + 2 * p ∈ covered P a k := by
  have hm := Nat.mod_lt a hpos
  have hs : a < start a p := by unfold start; omega
  have ht : start a p + 2 * p ≤ a + k := by unfold start; omega
  have hd := start_dvd a p hpos
  have hd2 : p ∣ 2 * p := dvd_mul_left p 2
  simp only [covered, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨⟨⟨hs, by omega⟩, p, hp, hd⟩,
    ⟨⟨by omega, by omega⟩, p, hp, Nat.dvd_add hd (dvd_refl p)⟩,
    ⟨⟨by omega, ht⟩, p, hp, Nat.dvd_add hd hd2⟩⟩

/-- The unique same-parity edge contributed by each three-term progression. -/
def sameEdge (a p : ℕ) : ℕ × ℕ := orient (start a p) (start a p + 2 * p)

/-- The two adjacent, opposite-parity edges. -/
def oppEdge (a p : ℕ) (b : Bool) : ℕ × ℕ :=
  if b then orient (start a p + p) (start a p + 2 * p)
  else orient (start a p) (start a p + p)

theorem sameEdge_gap (a p : ℕ) : edgeGap (sameEdge a p) = 2 * p := by
  rw [sameEdge, orient_gap]
  omega

theorem oppEdge_gap (a p : ℕ) (b : Bool) : edgeGap (oppEdge a p b) = p := by
  cases b
  · change edgeGap (orient (start a p) (start a p + p)) = p
    rw [orient_gap]
    omega
  · change edgeGap (orient (start a p + p) (start a p + 2 * p)) = p
    rw [orient_gap]
    omega

/-- One same-parity edge per prime consumes distinct capacity. -/
theorem same_parity_capacity (P : Finset ℕ) (a k M : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ≤ M) (hk : 3 * M ≤ k) :
    P.card ≤ parityCapacity (covered P a k) true := by
  refine le_trans (Finset.card_le_card_of_injOn (sameEdge a) ?_ ?_)
    (card_parityEdges_le (covered P a k) true)
  · intro p h
    have hh := hp p h
    have hc := three_positions_covered (a := a) h hh.1.pos hh.2.2 hk
    exact orient_mem_parityEdges hc.1 hc.2.2
      (mod_double_ne _ _ (prime_mod_three_ne_zero hh.1 hh.2.1)) true (by
        change start a p % 2 = (start a p + 2 * p) % 2
        omega)
  · intro p _ q _ he
    have hg := congrArg edgeGap he
    rw [sameEdge_gap, sameEdge_gap] at hg
    omega

/-- Two opposite-parity edges per prime consume distinct capacity. -/
theorem opp_parity_capacity (P : Finset ℕ) (a k M : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ≤ M) (hk : 3 * M ≤ k) :
    2 * P.card ≤ parityCapacity (covered P a k) false := by
  let f : ℕ × Bool → ℕ × ℕ := fun z => oppEdge a z.1 z.2
  have hle : (P ×ˢ (Finset.univ : Finset Bool)).card ≤
      (parityEdges (covered P a k) false).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · rintro ⟨p, b⟩ h
      have hp' := (Finset.mem_product.mp h).1
      have hh := hp p hp'
      have hgt := hh.2.1
      have hop := hh.1.eq_two_or_odd.resolve_left (by omega)
      have hmod := prime_mod_three_ne_zero hh.1 hh.2.1
      have hc := three_positions_covered (a := a) hp' hh.1.pos hh.2.2 hk
      cases b
      · exact orient_mem_parityEdges hc.1 hc.2.1 (mod_step_ne _ _ hmod)
          false (by
            change start a p % 2 ≠ (start a p + p) % 2
            omega)
      · have hsum : start a p + p + p = start a p + 2 * p := by omega
        have hn := mod_step_ne (start a p + p) p hmod
        rw [hsum] at hn
        exact orient_mem_parityEdges hc.2.1 hc.2.2 hn false (by
          change (start a p + p) % 2 ≠ (start a p + 2 * p) % 2
          omega)
    · rintro ⟨p, b⟩ hp' ⟨q, c⟩ _ he
      change oppEdge a p b = oppEdge a q c at he
      have hg := congrArg edgeGap he
      rw [oppEdge_gap, oppEdge_gap] at hg
      subst q
      have hpos := (hp p (Finset.mem_product.mp hp').1).1.pos
      have hs := congrArg (fun e : ℕ × ℕ => e.1 + e.2) he
      cases b <;> cases c <;> simp [oppEdge, orient_sum] at hs ⊢ <;> omega
  have hcard : (P ×ˢ (Finset.univ : Finset Bool)).card = 2 * P.card := by
    rw [Finset.card_product]
    simp [Nat.mul_comm]
  rw [hcard] at hle
  exact hle.trans (card_parityEdges_le (covered P a k) false)

/-- The three independently checkable bounds apply simultaneously. -/
theorem parity_refinement (P : Finset ℕ) (a k M : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ≤ M) (hk : 3 * M ≤ k) :
    P.card ≤ min (parityCapacity (covered P a k) true)
      (min (parityCapacity (covered P a k) false / 2) ((covered P a k).card ^ 2 / 9)) := by
  have h₁ := same_parity_capacity P a k M hp hk
  have h₂ := opp_parity_capacity P a k M hp hk
  have h₃ := nine_mul_card_le_square P a k M hp hk
  exact le_min h₁ (le_min (by omega) (by omega))

/-- A prime with precisely its first three multiples attains both capacities. -/
theorem parity_sharp_single :
    parityCapacity (covered {5} 0 15) true = 1 ∧
    parityCapacity (covered {5} 0 15) false = 2 := by decide

/-- The parity bound is strictly stronger than the square bound in this block. -/
theorem parity_strict_control :
    parityCapacity (covered {5, 7} 0 21) false / 2 = 4 ∧
      (covered {5, 7} 0 21).card ^ 2 / 9 = 5 := by decide

end Erdos1143Residue
