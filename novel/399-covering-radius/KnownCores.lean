import Cert00
import Cert01
import Cert02
import Cert03
import Cert04
import Cert05
import Cert06
import Cert07
import Cert08
import Cert09
import Cert10

namespace Cover399

/-- All eleven literal cores from Kurz's appendix have covering radius
at most four. Generated packed witnesses are checked in Cert00..Cert10. -/
theorem all_known_cover (i : Nat) (hi : i < 11) : Covers (core i) := by
  have he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact known_cover_0
  · exact known_cover_1
  · exact known_cover_2
  · exact known_cover_3
  · exact known_cover_4
  · exact known_cover_5
  · exact known_cover_6
  · exact known_cover_7
  · exact known_cover_8
  · exact known_cover_9
  · exact known_cover_10

/-- A mask at distance at least four from every word is supplied for each
core. Together with all_known_cover this gives exact covering radius four. -/
theorem all_known_far (i : Nat) (hi : i < 11) :
    ∃ h : Nat, h < 19683 ∧ ∀ w ∈ core i, hits 9 w h ≤ 5 := by
  have he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact known_far_0
  · exact known_far_1
  · exact known_far_2
  · exact known_far_3
  · exact known_far_4
  · exact known_far_5
  · exact known_far_6
  · exact known_far_7
  · exact known_far_8
  · exact known_far_9
  · exact known_far_10

/-- The forced moment identities rule out every one of the eleven known
cores as a subset of the projection of a 40-word code. -/
theorem no_known_core_under_moments (i : Nat) (hi : i < 11)
    (C : List Nat) (H : Nat)
    (hproj : ∀ v ∈ core i, ∃ w ∈ C, w % 19683 = v)
    (hlen : C.length = 40)
    (h1 : TrifferenceMoment.sumI (counts C H) = 140)
    (h2 : TrifferenceMoment.sumFact (counts C H) = 360) : False :=
  cover_moment_contra (all_known_cover i hi) hproj hlen h1 h2

/-- The same obstruction includes any equivalent core, once its agreement
preserving re-encoding and inverse on masks are supplied. -/
theorem no_equivalent_core_under_moments (i : Nat) (hi : i < 11)
    (C K : List Nat) (H : Nat) (f g : Nat → Nat)
    (hf : ∀ w ∈ core i, f w ∈ K) (hg : ∀ h < 19683, g h < 19683)
    (he : ∀ w ∈ core i, ∀ h < 19683, hits 9 (f w) h = hits 9 w (g h))
    (hproj : ∀ v ∈ K, ∃ w ∈ C, w % 19683 = v)
    (hlen : C.length = 40)
    (h1 : TrifferenceMoment.sumI (counts C H) = 140)
    (h2 : TrifferenceMoment.sumFact (counts C H) = 360) : False :=
  cover_moment_contra (cover_transport (all_known_cover i hi) f g hf hg he)
    hproj hlen h1 h2

end Cover399

#print axioms Cover399.all_known_cover
#print axioms Cover399.all_known_far
#print axioms Cover399.no_known_core_under_moments
#print axioms Cover399.no_equivalent_core_under_moments
