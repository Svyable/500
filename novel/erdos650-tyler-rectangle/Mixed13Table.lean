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
theorem nat_window_13_single_two_double_no_profile_closed
    {x : ℝ} {N d1 d2 : ℕ} {S Pool T : Finset ℕ}
    (hx : 1≤x) (steps : ∀ f∈S, 0<f ∧ f≤N)
    (marks : ∀ m : ℕ, m∈Pool ↔ x<(m:ℝ) ∧ (m:ℝ)<x+3*(N:ℝ) ∧ ∃ f∈S, f∣m)
    (hL : (Pool.filter fun a : ℕ => (a:ℝ)≤x+N).card=4)
    (hM : (Pool.filter fun b : ℕ => x+N<(b:ℝ) ∧ (b:ℝ)≤x+2*N).card=7)
    (hR : (Pool.filter fun c : ℕ => x+2*N<(c:ℝ)).card=4)
    (h13 : T.card=13)
    (hSingle : ∀ d∈T, ∃ b∈Pool, d≤b ∧ x+N<(b:ℝ) ∧ (b:ℝ)≤x+2*N ∧
      b-d∈Pool ∧ ((b-d:ℕ):ℝ)≤x+N ∧ b+d∈Pool ∧ x+2*N<((b+d:ℕ):ℝ))
    (hdS1 : d1∈S) (hdS2 : d2∈S)
    (hD1 : ∃ a∈Pool, ∃ b∈Pool, d1∣a ∧ d1∣b ∧ a+d1=b ∧
      x+N<(a:ℝ) ∧ (b:ℝ)≤x+2*N ∧ (Pool.filter fun m => d1∣m).card≤6)
    (hD2 : ∃ a∈Pool, ∃ b∈Pool, d2∣a ∧ d2∣b ∧ a+d2=b ∧
      x+N<(a:ℝ) ∧ (b:ℝ)≤x+2*N ∧ (Pool.filter fun m => d2∣m).card≤6)
    (hd : d1≠d2) (hd1 : d1∉T) (hd2 : d2∉T) : False :=
  nat_window_13_single_two_double_no_profile pair_table_closed hx steps marks hL hM hR h13 hSingle hdS1 hdS2 hD1 hD2 hd hd1 hd2

#print axioms nat_window_13_single_two_double_no_profile_closed
#print axioms pruned_counts
#print axioms pair_bad_table
#print axioms pair_table_closed
#print axioms translated_no_two_double_closed
end Tyler650.Mixed13
