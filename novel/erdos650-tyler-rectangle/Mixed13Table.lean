import Mixed13CoreReplay
namespace Tyler650.Mixed13
open Finset
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem pruned_counts :
    (candidates 0).card=34 ∧ (candidates 1).card=37 ∧
    (candidates 2).card=38 ∧ (candidates 3).card=34 := by
  decide +kernel

/-- Canonical order on candidate pairs avoids testing both orientations.
All four diagonal placements are checked; reflection pairs them geometrically,
but no symmetry assumption is needed by the kernel. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pair_bad_table (k : Fin 4) :
    ∀ p∈candidates k, ∀ q∈candidates k, candCode p<candCode q →
      ci p≠ci q ∨ cj p≠cj q → PairBad (pairLedger k p q) := by
  fin_cases k <;> decide +kernel


theorem pair_table_closed : PairTable := pair_bad_table
theorem translated_no_two_double_closed {k : Fin 4} {g : G} {C : ℝ} {p q : Cand}
    (hg : posG g) (h : TranslatedData k g C) (hp : DoubleData k g C p) (hq : DoubleData k g C q)
    (hcell : ci p≠ci q ∨ cj p≠cj q)
    (hd : ev (gapV k p) g ≠ ev (gapV k q) g) : False :=
  translated_no_two_double pair_table_closed hg h hp hq hcell hd
#print axioms pruned_counts
#print axioms pair_bad_table
#print axioms pair_table_closed
#print axioms translated_no_two_double_closed
end Tyler650.Mixed13
