import TriWall.Wall

/-!
# What sits on each side of the wall

* `mem_wallSet_267`, `thirty_three_not_rep`: the wall is not empty. `267 = 8·33 + 3` lies in
  it, so `33` is not a sum of at most three distinct triangular numbers. (A search to
  `4·10⁵` finds the wall to be `{19, 43, 67, 99, 163, 187, 267}`; only `267` is checked here.)
* `wallSet_finite_of_halterKochPair`: Halter-Koch's theorem on sums of three distinct
  squares (Acta Arith. 42 (1982), Cor. 1(c)), in the pairwise form isolated by Javi Lopez
  (`halterKochPair`, copied verbatim from Javilop/erdos-338-restricted-order,
  `TrianglePair.lean`), makes the wall finite. That theorem rests on the growth of class
  numbers of imaginary quadratic fields (Heilbronn, Siegel) and leaves one possible
  exception unlocated; it is not formalized here.
* `erdos_338_triangular_of`: FC's exact `erdos_338.variants.triangular` statement from the
  two named classical inputs.
-/

namespace Erdos338

lemma not_threeDistinctSquares_267 : ¬ ThreeDistinctSquares 267 := by
  rintro ⟨x, y, z, hxy, hyz, h⟩
  have hz : z ≤ 16 := by nlinarith
  have hy : y < 16 := by omega
  interval_cases z <;> interval_cases y <;> try omega
  all_goals (have hx : x < 16 := by omega
             interval_cases x <;> omega)

lemma mem_wallSet_267 : 267 ∈ wallSet := by
  refine ⟨by norm_num, not_threeDistinctSquares_267, ?_⟩
  rintro ⟨s, hs⟩
  have : s ≤ 16 := by nlinarith
  interval_cases s <;> omega

/-- `33` is not a sum of at most three distinct triangular numbers, so FC's restricted
order three is an eventual statement in an essential way. -/
theorem thirty_three_not_rep :
    ¬ ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ Tri) ∧ S.card ≤ 3 ∧ ∑ x ∈ S, x = 33 := by
  rintro ⟨S, hS, hc, hs⟩
  obtain ⟨-, hT, hsq⟩ := mem_wallSet_267
  rcases good_of_rep hS hc hs with h | h
  · exact hT h
  · exact hsq h

/-- Copied verbatim from Javilop/erdos-338-restricted-order, `TrianglePair.lean`. -/
def squareTriple (m : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ x < y ∧ y < z ∧ m = x^2 + y^2 + z^2

/-- Copied verbatim from Javilop/erdos-338-restricted-order, `TrianglePair.lean`: a
pairwise consequence of F. Halter-Koch, Acta Arith. 42 (1982), Corollary 1(c). -/
def halterKochPair : Prop :=
  ∀ m n : ℕ, 627 < m → 627 < n → m % 8 = 3 → n % 8 = 3 → m ≠ n →
    squareTriple m ∨ squareTriple n

theorem wallSet_finite_of_halterKochPair (hk : halterKochPair) : wallSet.Finite := by
  have hsub : wallSet ⊆ Set.Iic 627 ∪ {n | 627 < n ∧ n % 8 = 3 ∧ ¬ squareTriple n} := by
    intro n ⟨h8, hT, _⟩
    by_cases hn : n ≤ 627
    · exact Or.inl hn
    · exact Or.inr ⟨by omega, h8, fun ⟨x, y, z, _, hxy, hyz, he⟩ => hT ⟨x, y, z, hxy, hyz, he.symm⟩⟩
  refine (Set.finite_Iic 627 |>.union (Set.Subsingleton.finite ?_)).subset hsub
  intro m ⟨hm, hm8, hmT⟩ n ⟨hn, hn8, hnT⟩
  by_contra hne
  rcases hk m n hm hn hm8 hn8 hne with h | h
  · exact hmT h
  · exact hnT h

/-- FC's `erdos_338.variants.triangular`, verbatim, from Gauss's three-triangular theorem
and finiteness of the wall. -/
theorem erdos_338_triangular_of (hG : GaussEureka) (hW : wallSet.Finite) :
    basisOrder (Set.range fun k : ℕ ↦ k * (k + 1) / 2) = 3 ∧
      restrictedOrder (Set.range fun k : ℕ ↦ k * (k + 1) / 2) = 3 :=
  ⟨basisOrder_tri_eq_three hG, restrictedOrder_tri_eq_three_iff.2 hW⟩

/-- The same from Gauss's theorem and Halter-Koch's theorem. -/
theorem erdos_338_triangular_of_halterKoch (hG : GaussEureka) (hk : halterKochPair) :
    basisOrder (Set.range fun k : ℕ ↦ k * (k + 1) / 2) = 3 ∧
      restrictedOrder (Set.range fun k : ℕ ↦ k * (k + 1) / 2) = 3 :=
  erdos_338_triangular_of hG (wallSet_finite_of_halterKochPair hk)

end Erdos338
