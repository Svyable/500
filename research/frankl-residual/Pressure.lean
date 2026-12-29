/- Copyright 2026 Frontier contributors. Apache-2.0.
A product bound for arbitrary finite trace codes with a top word. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Basic

open Finset
namespace UnionClosed.Pressure

theorem charge (m t : ℕ) : m * 2^t ≤ t * 2^t + 2^m := by
  by_cases e : m ≤ t
  · exact le_trans (Nat.mul_le_mul_right _ e) (Nat.le_add_right _ _)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge e)
  rw [Nat.add_mul, pow_add, Nat.mul_comm k]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := k)).le) _

theorem weighted {α : Type*} [DecidableEq α] (P : Finset α) (w miss : α → ℕ)
    (t : ℕ) (ht : 0 < t) (z : α) (hz : z ∈ P) (pw : 0 < w z) (mz : miss z = 0)
    (bound : ∑ x ∈ P, w x * 2^(miss x) ≤ w z * 2^t) :
    ∑ x ∈ P, w x * miss x < (∑ x ∈ P, w x) * t := by
  have h : (∑ x ∈ P.erase z, w x * miss x) * 2^t ≤
      (∑ x ∈ P.erase z, w x) * t * 2^t + ∑ x ∈ P.erase z, w x * 2^(miss x) := by
    simp only [sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    simpa only [Nat.mul_assoc, Nat.mul_add] using Nat.mul_le_mul_left (w x) (charge (miss x) t)
  rw [← add_sum_erase _ _ hz, mz, pow_zero, Nat.mul_one] at bound
  rw [← add_sum_erase _ (fun x => w x * miss x) hz, mz, Nat.mul_zero, Nat.zero_add,
    ← add_sum_erase _ w hz, Nat.add_mul]
  apply Nat.lt_of_mul_lt_mul_right (a := 2^t)
  rw [Nat.add_mul (w z * t)]
  have aux : w z * 2^t ≤ w z * t * 2^t :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ ht)
  omega

variable {ι σ : Type*} [Fintype ι] [Fintype σ]

def mass (w : σ → ℕ) (x : ι → σ) := ∏ i, w (x i)
def cost (m : σ → ℕ) (x : ι → σ) := ∑ i, m (x i)

/-- One alphabet comparison controls every code length, including non-symmetric codes. -/
theorem product_bound (w m : σ → ℕ) (t : ℕ) (z : σ)
    (localBound : ∑ s, w s * 2^(m s) ≤ w z * 2^t) (P : Finset (ι → σ)) :
    ∑ x ∈ P, mass w x * 2^(cost m x) ≤
      mass w (fun _ : ι => z) * 2^(Fintype.card ι * t) := by
  classical
  calc
    _ ≤ ∑ x : ι → σ, mass w x * 2^(cost m x) :=
      sum_le_sum_of_subset (subset_univ _)
    _ = ∏ _ : ι, ∑ s, w s * 2^(m s) := by
      rw [Fintype.prod_sum (fun (_ : ι) (s : σ) => w s * 2^(m s))]
      apply sum_congr rfl
      intro x _
      rw [prod_mul_distrib, prod_pow_eq_pow_sum]
      rfl
    _ ≤ (w z * 2^t)^Fintype.card ι := by
      rw [prod_const, card_univ]
      exact Nat.pow_le_pow_left localBound _
    _ = _ := by
      simp only [mass, prod_const, card_univ, mul_pow, Nat.mul_comm (Fintype.card ι) t,
        pow_mul]

/-- With doubled missing-bit counts as cost, a copied bit is strictly above half. -/
theorem majority {κ : Type*} [Fintype κ] [Nonempty ι] [Nonempty κ]
    (w : σ → ℕ) (absent : σ → κ → ℕ) (z : σ)
    (pw : 0 < w z) (zero : ∀ j, absent z j = 0)
    (localBound : ∑ s, w s * 2^(∑ j, 2 * absent s j) ≤ w z * 2^Fintype.card κ)
    (P : Finset (ι → σ)) (hz : (fun _ => z) ∈ P) :
    ∃ i : ι, ∃ j : κ, 2 * (∑ x ∈ P, mass w x * absent (x i) j) < ∑ x ∈ P, mass w x := by
  classical
  let m := fun s => ∑ j, 2 * absent s j
  have h := weighted P (mass w) (cost m) _ (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
    _ hz (by simpa only [mass, prod_const, card_univ] using Nat.pow_pos (n := Fintype.card ι) pw)
    (by simp [cost, m, zero]) (product_bound w m _ z localBound P)
  by_contra! no
  apply (not_le.mpr h)
  calc
    _ = ∑ _ : ι, ∑ _ : κ, (∑ x ∈ P, mass w x) := by
      simp only [sum_const, card_univ]
      ring
    _ ≤ ∑ i : ι, ∑ j : κ, 2 * (∑ x ∈ P, mass w x * absent (x i) j) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => no i j
    _ = _ := by
      simp only [cost, m, mul_sum]
      rw [sum_comm (s := P)]
      apply sum_congr rfl
      intro i _
      rw [sum_comm (s := P)]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro x _
      ring
end UnionClosed.Pressure

namespace UnionClosed.Pressure
variable {σ : Type*}

theorem persists [Fintype σ] (w m : σ → ℕ) (z : σ) (t r : ℕ)
    (dominant : ∀ s, w s ≤ w z)
    (base : ∑ s, w s ^ r * 2^(m s) ≤ w z ^ r * 2^t) (k : ℕ) :
    ∑ s, w s ^ (r+k) * 2^(m s) ≤ w z ^ (r+k) * 2^t := by
  calc
    _ ≤ ∑ s, (w s ^ r * 2^(m s)) * w z^k := by
      apply sum_le_sum
      intro s _
      rw [pow_add, Nat.mul_right_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (dominant s) _)
    _ = (∑ s, w s ^ r * 2^(m s)) * w z^k := (sum_mul _ _ _).symm
    _ ≤ (w z ^ r * 2^t) * w z^k := Nat.mul_le_mul_right _ base
    _ = _ := by rw [pow_add, Nat.mul_right_comm]

/-- A finite join-closed code which collectively covers every coordinate
contains the top word. The function join can be supplied directly. -/
theorem cover {α : Type*} (P : Finset α) (U : Finset σ)
    (has : α → σ → Prop) (ne : P.Nonempty)
    (merge : ∀ x ∈ P, ∀ y ∈ P, ∃ z ∈ P, ∀ i, has x i ∨ has y i → has z i)
    (full : ∀ i ∈ U, ∃ x ∈ P, has x i) :
    ∃ x ∈ P, ∀ i ∈ U, has x i := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨ne.choose, ne.choose_spec, by simp⟩
  | @insert i U _ ih =>
    obtain ⟨x, hx, ex⟩ := full i (mem_insert_self _ _)
    obtain ⟨y, hy, ey⟩ := ih fun j hj => full j (mem_insert_of_mem hj)
    obtain ⟨z, hz, ez⟩ := merge x hx y hy
    refine ⟨z, hz, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | h
    · exact ez _ (.inl ex)
    · exact ez _ (.inr (ey j h))

end UnionClosed.Pressure

namespace UnionClosed.Pressure
def pairWeight (s : Fin 4) : ℕ := if s = 3 then 3 else 1
def missing (s : Fin 4) (j : Fin 2) : ℕ := if s.val.testBit j.val then 0 else 1

theorem six_pair {ι : Type*} [Fintype ι] [Nonempty ι] (P : Finset (ι → Fin 4))
    (hz : (fun _ => 3) ∈ P) (k : ℕ) :
    ∃ i : ι, ∃ j : Fin 2,
      2 * (∑ x ∈ P, mass (fun s => pairWeight s ^ (2+k)) x * missing (x i) j) <
      ∑ x ∈ P, mass (fun s => pairWeight s ^ (2+k)) x := by
  apply majority _ missing 3 (Nat.pow_pos (by decide : 0 < pairWeight 3)) (by decide) _ P hz
  exact persists pairWeight (fun s => ∑ j, 2 * missing s j) 3 (Fintype.card (Fin 2))
    2 (by decide) (by decide) k
end UnionClosed.Pressure

namespace UnionClosed.Pressure
def tripleWeight (s : Fin 8) : ℕ :=
  if s = 7 then 2 else if s = 0 ∨ s = 2 ∨ s = 5 ∨ s = 6 then 1 else 0

def tripleMissing (s : Fin 8) (j : Fin 3) : ℕ := if s.val.testBit j.val then 0 else 1

theorem six_triple {ι : Type*} [Fintype ι] [Nonempty ι] (P : Finset (ι → Fin 8))
    (hz : (fun _ => 7) ∈ P) (k : ℕ) :
    ∃ i : ι, ∃ j : Fin 3,
      2 * (∑ x ∈ P, mass (fun s => tripleWeight s ^ (4+k)) x * tripleMissing (x i) j) <
      ∑ x ∈ P, mass (fun s => tripleWeight s ^ (4+k)) x := by
  apply majority _ tripleMissing 7 (Nat.pow_pos (by decide : 0 < tripleWeight 7)) (by decide) _ P hz
  exact persists tripleWeight (fun s => ∑ j, 2 * tripleMissing s j) 7 (Fintype.card (Fin 3))
    4 (by decide) (by decide) k
end UnionClosed.Pressure
