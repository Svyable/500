import TwoBlock

namespace Trifference.TwoBlock
open Finset
open scoped Classical
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Repeated symbols on one side of a support. -/
noncomputable def repeated (s : Finset (A × B)) : Finset A := by
  classical
  exact univ.filter fun a => ∃ b c, (a,b) ∈ s ∧ (a,c) ∈ s ∧ b ≠ c

noncomputable def centers (s : Finset (A × B)) : Finset (A × B) := by
  classical
  exact s.filter fun p => p.1 ∈ repeated s ∧ p.2 ∈ repeated (s.image Prod.swap)

theorem mem_centers (s : Finset (A × B)) (a : A) (b : B) :
    (a,b) ∈ centers s ↔ (a,b) ∈ s ∧
      (∃ d, (a,d) ∈ s ∧ b ≠ d) ∧ (∃ c, (c,b) ∈ s ∧ a ≠ c) := by
  classical
  have sw (u : B) (v : A) : (u,v) ∈ s.image Prod.swap ↔ (v,u) ∈ s := by
    constructor
    · rintro h
      obtain ⟨p,hp,eq⟩ := mem_image.mp h
      have e : p = (v,u) := congrArg Prod.swap eq
      exact e ▸ hp
    · exact fun h => mem_image.mpr ⟨(v,u),h,rfl⟩
  simp only [centers, repeated, mem_filter, mem_univ, true_and, sw]
  constructor
  · rintro ⟨h,⟨d,e,hd,he,hde⟩,c,f,hc,hf,hcf⟩
    refine ⟨h,?_,?_⟩
    · by_cases eq : b = d
      · exact ⟨e,he,eq.symm ▸ hde⟩
      · exact ⟨d,hd,eq⟩
    · by_cases eq : a = c
      · exact ⟨f,hf,eq.symm ▸ hcf⟩
      · exact ⟨c,hc,eq⟩
  · rintro ⟨h,⟨d,hd,hbd⟩,c,hc,hac⟩
    exact ⟨h,⟨b,d,h,hd,hbd⟩,a,c,h,hc,hac⟩

/-- A noncenter can be decoded from a single unrepeated endpoint. -/
theorem center_budget (s : Finset (A × B)) :
    let r := (repeated s).card
    let c := (repeated (s.image Prod.swap)).card
    s.card + r + c ≤ Fintype.card A + Fintype.card B + (centers s).card ∧
      (centers s).card ≤ r*c := by
  classical
  let R : Finset A := repeated s
  let C : Finset B := repeated (s.image Prod.swap)
  let X := s.filter fun p => p.1 ∉ R
  let Y := s.filter fun p => p.2 ∉ C
  have hx : X.card ≤ (univ \ R).card := by
    apply card_le_card_of_injOn Prod.fst
    · exact fun p hp => mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
    · rintro ⟨a,b⟩ hp ⟨d,e⟩ hq eq
      change a = d at eq
      subst d
      refine Prod.ext rfl ?_
      by_contra ne
      exact (mem_filter.mp hp).2 (mem_filter.mpr
        ⟨mem_univ _,b,e,(mem_filter.mp hp).1,(mem_filter.mp hq).1,ne⟩)
  have hy : Y.card ≤ (univ \ C).card := by
    apply card_le_card_of_injOn Prod.snd
    · exact fun p hp => mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
    · rintro ⟨a,b⟩ hp ⟨d,e⟩ hq eq
      change b = e at eq
      subst e
      refine Prod.ext ?_ rfl
      by_contra ne
      exact (mem_filter.mp hp).2 (mem_filter.mpr
        ⟨mem_univ _,a,d,mem_image.mpr ⟨(a,b),(mem_filter.mp hp).1,rfl⟩,
          mem_image.mpr ⟨(d,b),(mem_filter.mp hq).1,rfl⟩,ne⟩)
  have cover : s ⊆ X ∪ Y ∪ centers s := by
    intro p hp
    by_cases hr : p.1 ∈ R
    · by_cases hc : p.2 ∈ C
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,hr,hc⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,hc⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,hr⟩))
  constructor
  · have h := card_le_card cover
    have h₁ := card_union_le X Y
    have h₂ := card_union_le (X ∪ Y) (centers s)
    have ha := card_sdiff_add_card_eq_card (subset_univ R)
    have hb := card_sdiff_add_card_eq_card (subset_univ C)
    rw [card_univ] at ha hb
    change s.card + R.card + C.card ≤ _
    omega
  · rw [← card_product]
    exact card_le_card fun p hp => mem_product.mpr (mem_filter.mp hp).2

#print axioms mem_centers
#print axioms center_budget
end Trifference.TwoBlock
