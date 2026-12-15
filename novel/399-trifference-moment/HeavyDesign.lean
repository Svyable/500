import Lean
set_option warningAsError true

/-!
# The heavy-incidence moment constraints do not alone exclude forty words

For a hypothetical size-40 length-10 trifferent code whose heavy symbol
appears 14 times in each column and at exactly 4 words in each pair of
columns, the forty sets of heavy positions would have:
* 20 blocks of size 3 and 20 of size 4;
* each of the 10 positions in 14 blocks;
* each distinct pair of positions in exactly 4 blocks.

The list below is an explicit finite incidence design satisfying all
those necessary equalities. Thus none of those equalities, even taken
together, is by itself inconsistent. This is **not** a trifferent code,
and imposes no ternary light-symbol assignments or 3-wise condition.
Do not infer that T(10) = 40.
-/

namespace TrifferenceHeavyDesign

/-- Subsets of positions 0..9 encoded by their binary mask. -/
def blocks : List Nat :=
  [35,69,261,25,137,577,262,522,530,322,642,524,52,100,280,296,
   176,208,416,704,135,43,75,277,177,785,609,897,534,390,154,114,
   354,92,556,204,676,808,456,848]

def contains (mask position : Nat) : Bool :=
  (mask / (2 ^ position)) % 2 == 1

def blockSize (mask : Nat) : Nat :=
  ((List.range 10).filter fun i => contains mask i).length

def replication (position : Nat) : Nat :=
  (blocks.filter fun mask => contains mask position).length

def pairCount (i j : Nat) : Nat :=
  (blocks.filter fun mask => contains mask i && contains mask j).length

/-- Every block is a triple or quadruple, exactly twenty of each. -/
theorem block_profiles :
    blocks.length = 40 ∧ blocks.Nodup ∧
    (∀ b ∈ blocks, blockSize b = 3 ∨ blockSize b = 4) ∧
    (blocks.filter fun b => blockSize b == 3).length = 20 ∧
    (blocks.filter fun b => blockSize b == 4).length = 20 := by decide

/-- The heavy symbol has the exact necessary frequency in every column. -/
theorem heavy_replicates :
    ∀ i : Fin 10, replication i.val = 14 := by decide

/-- Every pair of columns has the exact necessary heavy-heavy count. -/
theorem heavy_pairs :
    ∀ i j : Fin 10, i ≠ j → pairCount i.val j.val = 4 := by decide

/-- Entire two-design witness, checked by Lean's kernel. -/
theorem heavy_incidence_feasible :
    blocks.length = 40 ∧ blocks.Nodup ∧
    (∀ b ∈ blocks, blockSize b = 3 ∨ blockSize b = 4) ∧
    (blocks.filter fun b => blockSize b == 3).length = 20 ∧
    (blocks.filter fun b => blockSize b == 4).length = 20 ∧
    (∀ i : Fin 10, replication i.val = 14) ∧
    (∀ i j : Fin 10, i ≠ j → pairCount i.val j.val = 4) := by
  exact ⟨block_profiles.1, block_profiles.2.1, block_profiles.2.2.1,
    block_profiles.2.2.2.1, block_profiles.2.2.2.2,
    heavy_replicates, heavy_pairs⟩

end TrifferenceHeavyDesign

#print axioms TrifferenceHeavyDesign.block_profiles
#print axioms TrifferenceHeavyDesign.heavy_replicates
#print axioms TrifferenceHeavyDesign.heavy_pairs
#print axioms TrifferenceHeavyDesign.heavy_incidence_feasible
