/- Copyright 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
import C9Loss4NativeHallAdapter

namespace Erdos934Subcubic

/-- The actual finite Hall cut excludes any native selection satisfying the
exact row-domain and column-budget transport. -/
theorem no_native_hall_selection (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames)
    (pp : List C9Loss4.Edge) (hpp : pp∈C9Loss4.ppChoices)
    (p : C9Loss4.PPData) (hp : C9Loss4.preparePP true (C9Loss4.frameData f) pp=some p)
    (path : Bool) (S : Nat→Finset Nat)
    (hrow : ∀ b<6,S b⊆Finset.range 10)
    (hsize : ∀ b<6,(S b).card=3-(C9Loss4.neighbours (C9Loss4.bbEdges path) b).length)
    (hDom : ∀ b<6,∀ u∈S b,
      ((C9Loss4.domains true (C9Loss4.frameData f) p path).getD b []).any
        (fun s=>s.contains u)=true)
    (hcap : ∀ u<10,((Finset.range 6).filter fun b=>u∈S b).card≤p.rem.getD u 0) :
    False := by
  obtain ⟨U,hU,hbad⟩ := C9Loss4.extract_hall f hf pp hpp p hp path
  exact no_native_hall_selection_of_cut f p path S U hU hbad hrow hsize hDom hcap

#print axioms no_native_hall_selection
end Erdos934Subcubic
