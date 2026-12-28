module
public import OddPairOrbits

@[expose] public section

/-!
# Equivariance and representative checks of developed block families

Inspired by Christopher Nelson, *Near-resolvable designs of odd prime-power order*,
https://hexagonmath.org/pdf/2612.10074v1 (December 2026).

The native theorem below supplies the client of `OddPairOrbits.representative_check`.
It counts block *indices*, so repeated blocks have their full multiplicity. It does
not formalize Nelson's concrete families or claim a new design construction.
-/

open scoped Pointwise BigOperators

namespace OddPairOrbits

variable {G X I J : Type*} [Group G] [DecidableEq X] [MulAction G X]

/-- The number of indices whose block contains the specified set of points.
Repeated underlying blocks are counted separately. -/
def blockCount [Fintype I] (block : I → Finset X) (s : Finset X) : ℕ :=
  (Finset.univ.filter fun i => s ⊆ block i).card

/-- A permutation of block indices implementing the point action preserves containment counts.
Neither freeness nor an odd group order is needed for this invariance. -/
theorem blockCount_smul [Fintype I] (block : I → Finset X) (move : G → Equiv.Perm I)
    (hmove : ∀ g i, block (move g i) = g • block i) (g : G) (s : Finset X) :
    blockCount block (g • s) = blockCount block s := by
  classical
  unfold blockCount
  symm
  refine Finset.card_equiv (move g) ?_
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hmove g i, Finset.smul_finset_subset_smul_finset_iff]

/-- An equivariant block family has constant pair multiplicity iff the desired count holds at
one representative of each unordered-pair orbit. -/
theorem pair_count_iff_representatives [Fintype I] (block : I → Finset X)
    (move : G → Equiv.Perm I) (hmove : ∀ g i, block (move g i) = g • block i) (n : ℕ) :
    (∀ s : Pair X, blockCount block s.val = n) ↔
      ∀ q : Orbits G X, blockCount block q.out.val = n := by
  apply representative_check (G := G) (fun s => blockCount block s.val = n)
  intro g s
  change blockCount block (g • s.val) = n ↔ blockCount block s.val = n
  rw [blockCount_smul block move hmove]

/-- Concrete representatives may be supplied as a finite set, with a coverage certificate.
This avoids having to compute the noncomputable quotient representative `q.out`. -/
theorem pair_count_iff_covering_set [Fintype I] (block : I → Finset X)
    (move : G → Equiv.Perm I) (hmove : ∀ g i, block (move g i) = g • block i)
    (R : Finset (Pair X)) (hcover : ∀ s : Pair X, ∃ r ∈ R, ∃ g : G, g • r = s)
    (n : ℕ) :
    (∀ s : Pair X, blockCount block s.val = n) ↔
      ∀ r ∈ R, blockCount block r.val = n := by
  constructor
  · intro h r _
    exact h r
  · intro h s
    obtain ⟨r, hr, g, rfl⟩ := hcover s
    change blockCount block (g • r.val) = n
    rw [blockCount_smul block move hmove]
    exact h r hr

/-- Count a developed family by summing each seed's contribution over its group translates.
This formula retains every indexed block, even when different seeds or translates coincide. -/
theorem developed_count [Fintype G] [Fintype J] (seed : J → Finset X) (s : Finset X) :
    blockCount (fun i : G × J => i.1 • seed i.2) s =
      ∑ j : J, blockCount (fun g : G => g • seed j) s := by
  classical
  unfold blockCount
  calc
    (Finset.univ.filter fun i : G × J => s ⊆ i.1 • seed i.2).card =
        ∑ i : G × J, if s ⊆ i.1 • seed i.2 then (1 : ℕ) else 0 := by
          simp only [Finset.sum_boole, Nat.cast_id]
    _ = ∑ j : J, ∑ g : G, if s ⊆ g • seed j then (1 : ℕ) else 0 :=
      Fintype.sum_prod_type_right _
    _ = ∑ j : J, (Finset.univ.filter fun g : G => s ⊆ g • seed j).card := by
      simp only [Finset.sum_boole, Nat.cast_id]

/-- For a developed family, the block permutations are automatic: left translation of the group
index implements the point action. Only the aggregate seed contributions at pair representatives
need to be checked. -/
theorem developed_pair_count_iff [Fintype G] [Fintype J] (seed : J → Finset X) (n : ℕ) :
    (∀ s : Pair X, blockCount (fun i : G × J => i.1 • seed i.2) s.val = n) ↔
      ∀ q : Orbits G X, (∑ j : J, blockCount (fun g : G => g • seed j) q.out.val) = n := by
  let move (g : G) : Equiv.Perm (G × J) :=
    Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl J)
  have hm (g : G) (i : G × J) :
      (move g i).1 • seed (move g i).2 = g • i.1 • seed i.2 := by
    change (g * i.1) • seed i.2 = g • (i.1 • seed i.2)
    exact mul_smul _ _ _
  rw [pair_count_iff_representatives (fun i : G × J => i.1 • seed i.2) move hm n]
  simp only [developed_count]

end OddPairOrbits

namespace OddPairOrbits.Regression
abbrev C3 := Multiplicative (ZMod 3)

def edgeSeed (_ : Unit) : Finset C3 := {1, Multiplicative.ofAdd 1}

/-- Three translates of a single two-point block cover every unordered pair exactly once.
This is a finite checker regression, not a proof of Nelson's construction. -/
theorem three_cycle_pair_count :
    ∀ s : Pair C3, blockCount (fun i : C3 × Unit => i.1 • edgeSeed i.2) s.val = 1 := by
  decide

end OddPairOrbits.Regression

#print axioms OddPairOrbits.blockCount
#print axioms OddPairOrbits.blockCount_smul
#print axioms OddPairOrbits.pair_count_iff_representatives
#print axioms OddPairOrbits.pair_count_iff_covering_set
#print axioms OddPairOrbits.developed_count
#print axioms OddPairOrbits.developed_pair_count_iff
#print axioms OddPairOrbits.Regression.C3
#print axioms OddPairOrbits.Regression.edgeSeed
#print axioms OddPairOrbits.Regression.three_cycle_pair_count
