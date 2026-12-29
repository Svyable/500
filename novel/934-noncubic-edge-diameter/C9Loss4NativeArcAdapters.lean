/- Copyright 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
import C9Loss4NativeArcs
import C9Loss4ArcSemantics

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Cycle9Frame
variable (T : Cycle9Frame G)

/-- A native PP edge satisfies the exact static arc coverage check
whenever its numeric positive-neighbor list contains all native
positive neighbors and carries the actual raw arc bits. -/
theorem native_ppCover9
    (hf : ¬HasFarEdges G 4) (ht : (∑ x∈T.X9s,degIn G T.X9s x)=0)
    (d : C9Loss4.Data) (pp : List C9Loss4.Edge) (lab : Nat→V)
    (h4 : ∀ j i, T.Raw4Hit9 i (lab j) → (d.a4.getD j 0).testBit i.val=true)
    (h2 : ∀ j i, T.Raw2Hit9 i (lab j) → (d.a2.getD j 0).testBit i.val=true)
    (ha2 : ∀ j,C9Loss4.Bounded9 (d.a2.getD j 0))
    (ha4 : ∀ j,C9Loss4.Bounded9 (d.a4.getD j 0))
    {u v : Nat}
    (hN : ∀ j, j=u ∨ j=v → ∀ i y, y∈G.neighborFinset (lab j)∩T.O9s →
      T.Raw2Hit9 i y → ∃ k∈C9Loss4.neighbours pp j,lab k=y)
    (hu : lab u∈T.O9s) (hv : lab v∈T.O9s) (he : G.Adj (lab u) (lab v)) :
    C9Loss4.ppCover d pp (u,v)=true := by
  apply (C9Loss4.ppCover_iff d pp (u,v) ha2 ha4).mpr
  intro i hi
  let j : Fin 9 := ⟨i,hi⟩
  rcases T.native_outer_edge_raw9 hf ht hu hv he j with h|h|⟨y,hy,h⟩|⟨y,hy,h⟩
  · exact Or.inl (h4 u j h)
  · exact Or.inr (Or.inl (h4 v j h))
  · have hy' := mem_erase.mp hy
    obtain ⟨k,hk,hky⟩ := hN u (Or.inl rfl) j y hy'.2 h
    have hkne : k≠v := by
      intro heq
      subst k
      exact hy'.1 hky.symm
    have hkm : k∈C9Loss4.removeLabel (C9Loss4.neighbours pp u) v :=
      List.mem_filter.mpr ⟨hk,by simpa using hkne⟩
    exact Or.inr (Or.inr ⟨k,List.mem_append.mpr (Or.inl hkm),h2 k j (hky.symm ▸ h)⟩)
  · have hy' := mem_erase.mp hy
    obtain ⟨k,hk,hky⟩ := hN v (Or.inr rfl) j y hy'.2 h
    have hkne : k≠u := by
      intro heq
      subst k
      exact hy'.1 hky.symm
    have hkm : k∈C9Loss4.removeLabel (C9Loss4.neighbours pp v) u :=
      List.mem_filter.mpr ⟨hk,by simpa using hkne⟩
    exact Or.inr (Or.inr ⟨k,List.mem_append.mpr (Or.inr hkm),h2 k j (hky.symm ▸ h)⟩)

/-- For a native blank with no raw direct labels, every actual positive
neighbor list satisfies the exact cross-domain arc coverage check.
Only the positive neighbors of either endpoint can carry a third flag. -/
theorem native_crossCover9
    (hf : ¬HasFarEdges G 4) (ht : (∑ x∈T.X9s,degIn G T.X9s x)=0)
    (d : C9Loss4.Data) (p : C9Loss4.PPData) (lab : Nat→V) (s : List Nat) (z : V)
    (hz : z∈T.O9s)
    (hblank : ∀ i, ¬T.Raw4Hit9 i z)
    (hS : ∀ u∈s,lab u∈T.O9s ∧ G.Adj (lab u) z)
    (h4 : ∀ j i, T.Raw4Hit9 i (lab j) → (d.a4.getD j 0).testBit i.val=true)
    (h2 : ∀ j i, T.Raw2Hit9 i (lab j) → (d.a2.getD j 0).testBit i.val=true)
    (ha2 : ∀ j,C9Loss4.Bounded9 (d.a2.getD j 0))
    (ha4 : ∀ j,C9Loss4.Bounded9 (d.a4.getD j 0))
    (hN : ∀ j∈s,∀ i y, y∈G.neighborFinset (lab j)∩T.O9s →
      T.Raw2Hit9 i y → ∃ k∈C9Loss4.neighbours p.pp j,lab k=y)
    (hB : ∀ i y,y∈G.neighborFinset z∩T.O9s →
      T.Raw2Hit9 i y → ∃ k∈s,lab k=y) :
    C9Loss4.crossCover d p s=true := by
  apply (C9Loss4.crossCover_iff d p s ha2 ha4).mpr
  intro u hu i hi
  let j : Fin 9 := ⟨i,hi⟩
  obtain ⟨huO,huz⟩ := hS u hu
  rcases T.native_outer_edge_raw9 hf ht huO hz huz j with h|h|⟨y,hy,h⟩|⟨y,hy,h⟩
  · exact Or.inl (h4 u j h)
  · exact False.elim (hblank j h)
  · obtain ⟨k,hk,hky⟩ := hN u hu j y (mem_erase.mp hy).2 h
    exact Or.inr (Or.inl ⟨k,hk,h2 k j (hky.symm ▸ h)⟩)
  · have hy' := mem_erase.mp hy
    obtain ⟨k,hk,hky⟩ := hB j y hy'.2 h
    have hkne : k≠u := by
      intro heq
      subst k
      exact hy'.1 hky.symm
    have hkm : k∈C9Loss4.removeLabel s u :=
      List.mem_filter.mpr ⟨hk,by simpa using hkne⟩
    exact Or.inr (Or.inr ⟨k,hkm,h2 k j (hky.symm ▸ h)⟩)

#print axioms native_ppCover9
#print axioms native_crossCover9
end Cycle9Frame
end Erdos934Subcubic
