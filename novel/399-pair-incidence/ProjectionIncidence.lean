module

public import Mathlib.Tactic

@[expose] public section

namespace TrifferenceIncidence
open Finset BigOperators
abbrev Word := Fin 6 → Fin 3

def diff (a b : Word) (i : Fin 6) : ℕ := if a i = b i then 0 else 1
def dist (a b : Word) : ℕ := ∑ i, diff a b i

def pairPay (a b : Word) (w : ℕ → ℕ) (i : Fin 6) (z : Fin 3) : ℕ :=
  if z ≠ a i ∧ z ≠ b i then w (dist a b - diff a b i) else 0

private theorem symbol_sum (a b : Fin 3) (v : ℕ) :
    (∑ z : Fin 3, if z ≠ a ∧ z ≠ b then v else 0) =
      if a = b then 2 * v else v := by
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three] <;> omega

theorem erased_distance (a b : Word) (i : Fin 6) :
    (∑ j ∈ (univ : Finset (Fin 6)).erase i, diff a b j) =
      dist a b - diff a b i := by
  have h := Finset.sum_erase_add (univ : Finset (Fin 6)) (diff a b) (mem_univ i)
  unfold dist
  omega

theorem pair_sum (a b : Word) (w : ℕ → ℕ) :
    (∑ i : Fin 6, ∑ z : Fin 3, pairPay a b w i z) =
      2 * (6 - dist a b) * w (dist a b) + dist a b * w (dist a b - 1) := by
  classical
  let same := (univ : Finset (Fin 6)).filter fun i => a i = b i
  let different := (univ : Finset (Fin 6)).filter fun i => a i ≠ b i
  have hd : different.card = dist a b := by
    simp [different, dist, diff, card_filter]
  have hs : same.card + different.card = 6 := by
    simp only [same, different, card_filter, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin 6, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : a i = b i <;> simp [h]
      _ = 6 := by simp
  have hs' : same.card = 6 - dist a b := by omega
  have he (i : Fin 6) : (∑ z : Fin 3, pairPay a b w i z) =
      (if a i = b i then 2 * w (dist a b) else w (dist a b - 1)) := by
    unfold pairPay
    rw [symbol_sum]
    by_cases h : a i = b i <;> simp [diff, h]
  have split (i : Fin 6) : (∑ z : Fin 3, pairPay a b w i z) =
      (if a i = b i then 2 * w (dist a b) else 0) +
      (if a i ≠ b i then w (dist a b - 1) else 0) := by
    rw [he]
    by_cases h : a i = b i <;> simp [h]
  simp_rw [split]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  change (∑ _ ∈ same, 2 * w (dist a b)) + (∑ _ ∈ different, w (dist a b - 1)) = _
  simp [hs', hd, mul_assoc, mul_left_comm, mul_comm]

def projectedSum (S : Finset (Word × Word)) (w : ℕ → ℕ) (i : Fin 6) (z : Fin 3) : ℕ :=
  ∑ p ∈ S, pairPay p.1 p.2 w i z

def weight (n : ℕ) : ℕ :=
  match n with
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 5
  | _ => 0

def atDist (d n : ℕ) : ℕ := if n = d then 1 else 0

lemma dist_le_six (a b : Word) : dist a b ≤ 6 := by
  calc
    dist a b ≤ ∑ _ : Fin 6, (1 : ℕ) := Finset.sum_le_sum (by
      intro i _
      unfold diff
      split <;> decide)
    _ = 6 := by simp

theorem aggregate (S : Finset (Word × Word)) (w : ℕ → ℕ) :
    (∑ i : Fin 6, ∑ z : Fin 3, projectedSum S w i z) =
        ∑ p ∈ S, (2 * (6 - dist p.1 p.2) * w (dist p.1 p.2) +
                 dist p.1 p.2 * w (dist p.1 p.2 - 1)) := by
  unfold projectedSum
  simp_rw [Finset.sum_comm (s := (univ : Finset (Fin 3))) (t := S)]
  rw [Finset.sum_comm (s := (univ : Finset (Fin 6))) (t := S)]
  simp_rw [pair_sum]

theorem projected_weight (S : Finset (Word × Word))
    (minDist : ∀ p ∈ S, 3 ≤ dist p.1 p.2) :
    (∑ i : Fin 6, ∑ z : Fin 3, projectedSum S weight i z) =
      5 * (∑ p ∈ S, dist p.1 p.2) := by
  rw [aggregate, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hl := minDist p hp
  have hu := dist_le_six p.1 p.2
  generalize dist p.1 p.2 = d at *
  interval_cases d <;> decide

theorem projected_two (S : Finset (Word × Word))
    (minDist : ∀ p ∈ S, 3 ≤ dist p.1 p.2) :
    (∑ i : Fin 6, ∑ z : Fin 3, projectedSum S (atDist 2) i z) =
      3 * (∑ p ∈ S, atDist 3 (dist p.1 p.2)) := by
  rw [aggregate, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hl := minDist p hp
  have hu := dist_le_six p.1 p.2
  generalize dist p.1 p.2 = d at *
  interval_cases d <;> decide

theorem projected_three (S : Finset (Word × Word))
    (minDist : ∀ p ∈ S, 3 ≤ dist p.1 p.2) :
    (∑ i : Fin 6, ∑ z : Fin 3, projectedSum S (atDist 3) i z) =
      6 * (∑ p ∈ S, atDist 3 (dist p.1 p.2)) +
      4 * (∑ p ∈ S, atDist 4 (dist p.1 p.2)) := by
  rw [aggregate, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hl := minDist p hp
  have hu := dist_le_six p.1 p.2
  generalize dist p.1 p.2 = d at *
  interval_cases d <;> decide

/-- Actual pair profiles for the 18 projections are inconsistent with the
sharp length-five leaf rule once the original balance count is supplied. -/
theorem inconsistent_projected_leaves (S : Finset (Word × Word))
    (minDist : ∀ p ∈ S, 3 ≤ dist p.1 p.2)
    (balance : (∑ p ∈ S, dist p.1 p.2) = 450)
    (leaf : ∀ i z, projectedSum S weight i z ≤ 125 ∧
        (projectedSum S weight i z = 125 →
          projectedSum S (atDist 2) i z = 10 ∧
          projectedSum S (atDist 3) i z = 10)) : False := by
  classical
  have W := projected_weight S minDist
  rw [balance] at W
  have allRows (i : Fin 6) : (∑ z : Fin 3, projectedSum S weight i z) ≤ 375 := by
    calc
      _ ≤ ∑ _ : Fin 3, (125 : ℕ) := Finset.sum_le_sum fun z _ => (leaf i z).1
      _ = 375 := by simp
  have rowEq (i : Fin 6) : (∑ z : Fin 3, projectedSum S weight i z) = 375 := by
    by_contra hn
    have ht : (∑ j : Fin 6, ∑ z : Fin 3, projectedSum S weight j z) <
        ∑ _ : Fin 6, (375 : ℕ) :=
      Finset.sum_lt_sum (fun j _ => allRows j)
        ⟨i, mem_univ i, lt_of_le_of_ne (allRows i) hn⟩
    simp [W] at ht
  have leafEq (i : Fin 6) (z : Fin 3) : projectedSum S weight i z = 125 := by
    by_contra hn
    have ht : (∑ k : Fin 3, projectedSum S weight i k) <
        ∑ _ : Fin 3, (125 : ℕ) :=
      Finset.sum_lt_sum (fun k _ => (leaf i k).1)
        ⟨z, mem_univ z, lt_of_le_of_ne (leaf i z).1 hn⟩
    simp [rowEq] at ht
  have two (i : Fin 6) (z : Fin 3) : projectedSum S (atDist 2) i z = 10 :=
    ((leaf i z).2 (leafEq i z)).1
  have three (i : Fin 6) (z : Fin 3) : projectedSum S (atDist 3) i z = 10 :=
    ((leaf i z).2 (leafEq i z)).2
  have A := projected_two S minDist
  have B := projected_three S minDist
  simp [two] at A
  simp [three] at B
  omega

def dualWeight (n : ℕ) : ℕ :=
  match n with
  | 2 => 9
  | 3 => 28
  | 4 => 39
  | 5 => 65
  | _ => 0

theorem dual_pullback (S : Finset (Word × Word))
    (minDist : ∀ p ∈ S, 3 ≤ dist p.1 p.2) :
    (∑ i : Fin 6, ∑ z : Fin 3, projectedSum S dualWeight i z) =
      65 * (∑ p ∈ S, dist p.1 p.2) +
      8 * (∑ p ∈ S, atDist 4 (dist p.1 p.2)) := by
  rw [aggregate, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hl := minDist p hp
  have hu := dist_le_six p.1 p.2
  generalize dist p.1 p.2 = d at *
  interval_cases d <;> decide

/-- Pull back a local cap of 1605 over the 18 actual projections. The global
distance moment is 450 for a balanced 15-word code, so 28890 < 29250. -/
theorem dual_projected_impossible (S : Finset (Word × Word))
    (minDist : ∀ p ∈ S, 3 ≤ dist p.1 p.2)
    (balance : (∑ p ∈ S, dist p.1 p.2) = 450)
    (leaf : ∀ i z, projectedSum S dualWeight i z ≤ 1605) : False := by
  have hc (i : Fin 6) : (∑ z : Fin 3, projectedSum S dualWeight i z) ≤ 4815 := by
    calc
      _ ≤ ∑ _ : Fin 3, (1605 : ℕ) := Finset.sum_le_sum fun z _ => leaf i z
      _ = 4815 := by simp
  have h : (∑ i : Fin 6, ∑ z : Fin 3, projectedSum S dualWeight i z) ≤ 28890 := by
    calc
      _ ≤ ∑ _ : Fin 6, (4815 : ℕ) := Finset.sum_le_sum fun i _ => hc i
      _ = 28890 := by simp
  rw [dual_pullback S minDist, balance] at h
  omega

end TrifferenceIncidence

#print axioms TrifferenceIncidence.erased_distance
#print axioms TrifferenceIncidence.pair_sum

#print axioms TrifferenceIncidence.aggregate
#print axioms TrifferenceIncidence.projected_weight
#print axioms TrifferenceIncidence.projected_two
#print axioms TrifferenceIncidence.projected_three

#print axioms TrifferenceIncidence.inconsistent_projected_leaves

#print axioms TrifferenceIncidence.dual_pullback
#print axioms TrifferenceIncidence.dual_projected_impossible
