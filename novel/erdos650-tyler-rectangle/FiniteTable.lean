import Tyler650Replay

namespace Tyler650
open Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem generic_table (v w : ℤ) (h : SpacingPattern v w) :
    (genericGaps v w).card ≤ 8 := by
  rcases h with h | h | h | h | h <;> obtain ⟨rfl,rfl⟩ := h <;> decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem quick_exceptional_table (v w : ℤ) (h : SpacingPattern v w) :
    ∀ t ∈ exceptionalRoots v w, (quickRationalGaps v w t).card ≤ 12 := by
  rcases h with h | h | h | h | h <;> obtain ⟨rfl,rfl⟩ := h <;> decide +kernel

theorem exceptional_table (v w : ℤ) (h : SpacingPattern v w) :
    ∀ t ∈ exceptionalRoots v w, (rationalGaps v w t).card ≤ 12 := by
  intro t ht
  exact (card_le_card (rationalGaps_sub_quick v w t)).trans (quick_exceptional_table v w h t ht)



theorem normalized_gap_bound_closed (v w : ℤ) (h : SpacingPattern v w)
    (t : ℝ) (ht : (v+w+2 : ℤ) < t) : (realGaps v w t).card ≤ 12 :=
  normalized_gap_bound v w (generic_table v w h) (exceptional_table v w h) t ht

theorem normalized_rectangle_label_bound_closed {P D : Finset ℝ} {t v w aligned : ℝ}
    (hv : 0<v) (hw : 0<w) (hL : 4<t) (hR : v+w+2<t)
    (hnv : v≠2) (hnw : w≠2) (hnvw : v+w≠2)
    (hpool : normalizedPool t v w ⊆ P) (hcard : P.card ≤ 15)
    (hlabels : ∀ d∈D, d=aligned ∨
      ∃ a∈P, ∃ b∈P, ∃ c∈P, a<b ∧ 2*b=a+c ∧ d=b-a) : D.card ≤ 13 :=
  normalized_rectangle_label_bound hv hw hL hR hnv hnw hnvw hpool hcard
    (fun i j hpat => ⟨generic_table i j hpat,exceptional_table i j hpat⟩) hlabels

#print axioms generic_table
#print axioms exceptional_table
#print axioms normalized_gap_bound_closed
#print axioms normalized_rectangle_label_bound_closed
end Tyler650
