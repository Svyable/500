import Uniform

/-! The union of all closed triple families is canonical and closed when
nonempty. All active anchors on a block can use the very same family. -/
namespace ProofAtlas500.Trifference.Network
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (Word n)} {S : Block n} {x : Word n}

noncomputable def common (C : Finset (Word n)) (S : Block n) :=
  C.powerset.filter fun B => ∃ F, Closed C S F ∧ B ∈ F

theorem subset_common {F : Family n} (h : Closed C S F) : F ⊆ common C S := by
  intro B hb
  exact mem_filter.mpr ⟨mem_powerset.mpr (h.2.1 B hb).1,F,h,hb⟩

private theorem more {F G : Family n} (sub : F ⊆ G) {a b c : Word n}
    (h : Realizes F a b c) : Realizes G a b c := by
  obtain ⟨ab,ac,bc,B,hb,e,f,g⟩ := h
  exact ⟨ab,ac,bc,B,sub hb,e,f,g⟩

theorem common_closed (hne : (common C S).Nonempty) : Closed C S (common C S) := by
  refine ⟨hne,?_,?_,?_,?_⟩
  · intro B hb
    obtain ⟨F,h,hb'⟩ := (mem_filter.mp hb).2
    exact h.2.1 B hb'
  · intro B hb x hx
    obtain ⟨F,h,hb'⟩ := (mem_filter.mp hb).2
    apply (h.2.2.1 B hb' x hx).trans_le
    apply card_le_card
    intro y hy
    obtain ⟨hy,ne,D,hd,a,b⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,ne,D,subset_common h hd,a,b⟩
  · rintro x y ⟨ne,B,hb,hx,hy⟩
    obtain ⟨F,h,hb'⟩ := (mem_filter.mp hb).2
    apply (h.2.2.2.1 x y ⟨ne,B,hb',hx,hy⟩).trans_le
    apply card_le_card
    apply image_mono
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,more (subset_common h) (mem_filter.mp hz).2⟩
  · rintro x y z ⟨xy,xz,yz,B,hb,hx,hy,hz⟩
    obtain ⟨F,h,hb'⟩ := (mem_filter.mp hb).2
    apply (h.2.2.2.2 x y z ⟨xy,xz,yz,B,hb',hx,hy,hz⟩).trans_le
    apply card_le_card
    intro w hw
    obtain ⟨hw,hr,e⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hw,more (subset_common h) hr,e⟩

theorem common_iff : Active C S x ↔ ∃ B ∈ common C S, x ∈ B := by
  constructor
  · rintro ⟨F,h,B,hb,hx⟩
    exact ⟨B,subset_common h hb,hx⟩
  rintro ⟨B,hb,hx⟩
  exact ⟨_,common_closed ⟨B,hb⟩,B,hb,hx⟩

/-- One subcode for all blocks and a single family per block.
The exceptional blocks are counted separately at each word. -/
theorem simultaneous (hn : 9000 ≤ n) (hc : Trifferent C) :
    ∃ A ⊆ C, Trifferent A ∧ far n A ∧
      (C.card - A.card) * 8000^n ≤ (loss+1)*11999^n ∧
      (∀ S, (common A S).Nonempty → Closed A S (common A S)) ∧
      ∀ x ∈ A, 2^(n/10000) *
        ((blocks n).filter fun S => ¬ ∃ B ∈ common A S, x ∈ B).card ≤ (blocks n).card := by
  obtain ⟨A,sub,ht,hp,hb⟩ := uniform hn hc
  refine ⟨A,sub,ht,hp.1,hb,fun _ => common_closed,?_⟩
  intro x hx
  have h := hp.2 x hx
  simpa only [misses,common_iff] using h

#print axioms common_closed
#print axioms simultaneous
end ProofAtlas500.Trifference.Network
