module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic

@[expose] public section

namespace TrifferenceSix

/-- The count at a fixed distance in the original code, or in one of its projections. -/
abbrev Profile := Fin 7 → ℕ

def weight (d : Fin 7) : ℕ :=
  ![0, 0, 1, 2, 3, 5, 0] d

def moment (P : Profile) : ℕ :=
  P 2 + 2 * P 3 + 3 * P 4 + 5 * P 5

/-- Keeping two symbols and forgetting one coordinate preserves the pair's distance
in two projections at every agreeing coordinate, and lowers it by one in one
projection at every differing coordinate. -/
theorem pair_tariff :
    ∀ d : Fin 7, 3 ≤ d.val →
      2 * (6 - d.val) * weight d + d.val * weight (d - 1) = 5 * d.val := by
  decide

/-- The weight bound and its equality case for a capped ten-word projection. -/
def LeafRule (P : Profile) : Prop :=
  moment P ≤ 125 ∧ (moment P = 125 → P 2 = 10 ∧ P 3 = 10)

/-- The finite profile certificate only needs the four observed distance slots. -/
theorem observed_leaf_rule (P : Profile)
    (h : (P 2 = 10 ∧ P 3 = 10 ∧ P 4 = 15 ∧ P 5 = 10) ∨
         (P 2 = 2 ∧ P 3 = 18 ∧ P 4 = 23 ∧ P 5 = 2) ∨
         (P 2 = 1 ∧ P 3 = 19 ∧ P 4 = 23 ∧ P 5 = 2) ∨
         (P 2 = 1 ∧ P 3 = 18 ∧ P 4 = 23 ∧ P 5 = 3)) : LeafRule P := by
  rcases h with h | h | h | h <;> unfold LeafRule moment <;> omega

/-- Numeric core of the length-six obstruction. The hypotheses are the local
length-five certificate and exact pair-incidence sums from the 18 shortenings. -/
theorem projections_impossible (P : Fin 18 → Profile) (originalDist3 : ℕ)
    (leaf : ∀ i, LeafRule (P i))
    (weightTotal : ∑ i, moment (P i) = 2250)
    (distanceTwoTotal : ∑ i, P i 2 = 3 * originalDist3)
    (distanceThreeLower : 6 * originalDist3 ≤ ∑ i, P i 3) : False := by
  classical
  have hcap (i : Fin 18) : moment (P i) ≤ 125 := (leaf i).1
  have hsum : (∑ _ : Fin 18, (125 : ℕ)) = 2250 := by simp
  have heq (i : Fin 18) : moment (P i) = 125 := by
    by_contra ne
    have hlt : (∑ j, moment (P j)) < ∑ _ : Fin 18, (125 : ℕ) :=
      Finset.sum_lt_sum (fun j _ => hcap j)
        ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hcap i) ne⟩
    rw [weightTotal, hsum] at hlt
    exact (Nat.lt_irrefl 2250) hlt
  have two (i : Fin 18) : P i 2 = 10 := ((leaf i).2 (heq i)).1
  have three (i : Fin 18) : P i 3 = 10 := ((leaf i).2 (heq i)).2
  have s2 : (∑ i, P i 2) = 180 := by
    simp [two]
  have s3 : (∑ i, P i 3) = 180 := by
    simp [three]
  omega

/-- For a fixed coordinate, exclude the missing symbol of a two-symbol
shortening. Two exclusions retain an agreeing pair; one retains a differing pair. -/
theorem symbol_exclusions :
    ∀ a b : Fin 3,
      ((Finset.univ : Finset (Fin 3)).filter (fun z => z ≠ a ∧ z ≠ b)).card =
        if a = b then 2 else 1 := by
  decide

/-- Projections of a pair at distance d keep distance d in 2(6-d) copies
and lower it by one in d copies. These are the resulting aggregate identities. -/
theorem six_profile_impossible (P : Fin 18 → Profile) (O : Profile)
    (leaf : ∀ i, LeafRule (P i))
    (balance : 3 * O 3 + 4 * O 4 + 5 * O 5 + 6 * O 6 = 450)
    (weightTotal : ∑ i, moment (P i) = 15 * O 3 + 20 * O 4 + 25 * O 5 + 30 * O 6)
    (distanceTwoTotal : ∑ i, P i 2 = 3 * O 3)
    (distanceThreeTotal : ∑ i, P i 3 = 6 * O 3 + 4 * O 4) : False :=
  projections_impossible P (O 3) leaf (by omega) distanceTwoTotal (by omega)

end TrifferenceSix

#print axioms TrifferenceSix.pair_tariff
#print axioms TrifferenceSix.observed_leaf_rule
#print axioms TrifferenceSix.projections_impossible

#print axioms TrifferenceSix.symbol_exclusions
#print axioms TrifferenceSix.six_profile_impossible


namespace TrifferenceSix

def dualWeight (d : Fin 7) : ℕ := ![0, 0, 9, 28, 39, 65, 0] d

def dualMoment (P : Profile) : ℕ :=
  9 * P 2 + 28 * P 3 + 39 * P 4 + 65 * P 5

/-- The four length-five profiles imply a single inequality; no rigidity premise is needed. -/
theorem observed_dual_leaf (P : Profile)
    (h : (P 2 = 10 ∧ P 3 = 10 ∧ P 4 = 15 ∧ P 5 = 10) ∨
         (P 2 = 2 ∧ P 3 = 18 ∧ P 4 = 23 ∧ P 5 = 2) ∨
         (P 2 = 1 ∧ P 3 = 19 ∧ P 4 = 23 ∧ P 5 = 2) ∨
         (P 2 = 1 ∧ P 3 = 18 ∧ P 4 = 23 ∧ P 5 = 3)) : dualMoment P ≤ 1605 := by
  rcases h with h | h | h | h <;> unfold dualMoment <;> omega

/-- The projection operator pulls the one leaf inequality back to 65 times
Hamming distance, with an extra positive charge at distance four. -/
theorem dual_pair_tariff :
    ∀ d : Fin 7, 3 ≤ d.val →
      2 * (6 - d.val) * dualWeight d + d.val * dualWeight (d - 1) =
        65 * d.val + (if d = 4 then 8 else 0) := by
  decide

theorem six_direct_dual_impossible (P : Fin 18 → Profile) (O : Profile)
    (leaf : ∀ i, dualMoment (P i) ≤ 1605)
    (balance : 3 * O 3 + 4 * O 4 + 5 * O 5 + 6 * O 6 = 450)
    (tariff : ∑ i, dualMoment (P i) =
      195 * O 3 + 268 * O 4 + 325 * O 5 + 390 * O 6) : False := by
  have h : (∑ i, dualMoment (P i)) ≤ ∑ _ : Fin 18, (1605 : ℕ) :=
    Finset.sum_le_sum (fun i _ => leaf i)
  have cap : (∑ _ : Fin 18, (1605 : ℕ)) = 28890 := by simp
  rw [tariff, cap] at h
  omega

/-- The cap on the older moment and its exact aggregate do not by themselves
rule out a numerical profile. This is not a trifferent code. -/
theorem moment_only_fixture :
    ∃ (O P : Profile), O 3 + O 4 + O 5 + O 6 = 105 ∧
      3 * O 3 + 4 * O 4 + 5 * O 5 + 6 * O 6 = 450 ∧
      P 2 + P 3 + P 4 + P 5 = 45 ∧ moment P = 125 ∧
      2 * P 2 + 3 * P 3 + 4 * P 4 + 5 * P 5 = 165 ∧
      18 * P 2 = 3 * O 3 ∧ 18 * P 3 = 6 * O 3 + 4 * O 4 ∧
      18 * P 4 = 4 * O 4 + 5 * O 5 ∧ 18 * P 5 = 2 * O 5 + 6 * O 6 ∧
      1605 < dualMoment P := by
  refine ⟨![0, 0, 0, 0, 90, 0, 15], ![0, 0, 0, 20, 20, 5, 0], ?_⟩
  decide

end TrifferenceSix

#print axioms TrifferenceSix.observed_dual_leaf
#print axioms TrifferenceSix.dual_pair_tariff
#print axioms TrifferenceSix.six_direct_dual_impossible
#print axioms TrifferenceSix.moment_only_fixture
