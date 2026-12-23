module
public import Development
public import Mathlib.Tactic
public import Mathlib.Data.Fintype.Powerset
@[expose] public section

namespace NinePiles
open Finset

def witness65 : Fin 9 → ℤ := ![12,5,4,3,7,4,13,5,12]

theorem witness65_nonneg : ∀ i, 0 ≤ witness65 i := by decide

theorem witness65_mass : ∑ i, witness65 i = 65 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem witness65_cap : Piles.Cap (k := 3) witness65 25 := by
  change ∀ s : Finset (Fin 9), _ 
  unfold Piles.Chain Piles.up Piles.down
  let (s : Finset (Fin 9)) : Decidable (∀ i ∈ s, ∀ j ∈ s, i ≠ j → i < j ∧ witness65 i ≤ witness65 j ∨ j < i ∧ witness65 j ≤ witness65 i) := Fintype.decidableForallFintype
  let (s : Finset (Fin 9)) : Decidable (∀ i ∈ s, ∀ j ∈ s, i ≠ j → i < j ∧ witness65 j ≤ witness65 i ∨ j < i ∧ witness65 i ≤ witness65 j) := Fintype.decidableForallFintype
  decide

def payout (N : ℤ) : Set ℤ := {S | ∃ x : Fin 9 → ℤ,
  (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = N ∧ Piles.Cap (k := 3) x S}

def predicted (N : ℤ) : ℤ :=
  3 * (N / 9) + 3 + if N % 9 = 0 then 0 else if N % 9 = 1 then 1 else if N % 9 ≤ 4 then 2 else 3

theorem witness65_mem : 25 ∈ payout 65 := ⟨witness65, witness65_nonneg, witness65_mass, witness65_cap⟩

theorem predicted65_false : ¬ IsLeast (payout 65) (predicted 65) := by
  intro h
  have hle := h.2 witness65_mem
  norm_num [predicted] at hle

/-- Any universal block threshold in the integer nine-pile game is at least eight.
This rules out every B ≤ 7 with the same concrete counterexample. -/
theorem threshold_necessary (B : ℤ)
    (h : ∀ N : ℤ, 9*B ≤ N → IsLeast (payout N) (predicted N)) : 8 ≤ B := by
  by_contra! bad
  exact predicted65_false (h 65 (by omega))

/-- The proposed formula is attainable already from B=3. -/
theorem attain_prediction (B : ℤ) (r : ℕ) (hb : 3 ≤ B) (hr : r < 9) :
    predicted (9*B+r) ∈ payout (9*B+r) := by
  let s : ℕ := if r = 0 then 0 else if r = 1 then 1 else if r ≤ 4 then 2 else 3
  have hs : s ≤ 3 := by unfold s; split_ifs <;> omega
  have hsq : r ≤ s*s := by unfold s; split_ifs <;> omega
  obtain ⟨x,hx,hm,hc⟩ := Piles.attain (k := 3) (B := B) hb hs hsq
  have he : predicted (9*B+r) = (↑(3:ℕ):ℤ)*B+Piles.tri 3+s := by
    rw [Piles.tri_eq]
    unfold predicted s
    have hdiv : (9*B+(r:ℤ))/9 = B := by omega
    have hmod : (9*B+(r:ℤ))%9 = r := by omega
    rw [hdiv,hmod]
    split_ifs <;> omega
  rw [he]
  exact ⟨x,hx,by simpa using hm,hc⟩

#print axioms witness65_cap
#print axioms threshold_necessary
#print axioms attain_prediction
end NinePiles
