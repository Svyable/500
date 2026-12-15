import Spectrum

/-!
# One anchor determines the simultaneous period problem

Only the anchor's cardinality is assumed to be a prime power. All other
cardinalities are forced by the existence of a shared complement.
-/

namespace Atlas426.Newman

variable {p k : ℕ} {A B : Finset ℤ} {C : Set ℤ} {D : Set (Finset ℤ)}

private theorem card_le_of_shared (ha : Tiles A C) (hb : Tiles B C) :
    A.card ≤ B.card := by
  choose f hf using fun a : ℤ => (hb (-a)).exists
  apply Finset.card_le_card_of_injOn f (fun a _ => (hf a).1)
  intro a h b h' e
  apply (ha (-f b)).unique
  · exact ⟨h, by rw [← e, show -f a - a = -a - f a by omega]; exact (hf a).2⟩
  · exact ⟨h', by rw [show -f b - b = -b - f b by omega]; exact (hf b).2⟩

theorem shared_card (ha : Tiles A C) (hb : Tiles B C) : A.card = B.card :=
  le_antisymm (card_le_of_shared ha hb) (card_le_of_shared hb ha)

/-- A finite arithmetic test per tile for simultaneous tiling with
prescribed fundamental period. Includes arbitrary signed offsets. -/
theorem exact_spectrum (hp : p.Prime) (hA : A ∈ D) (hc : A.card = p ^ (k+1)) (P : ℤ) :
    (∃ C, (∀ B ∈ D, Tiles B C) ∧ Fundamental C P) ↔
      (levels p A).card = k+1 ∧
      (∀ B ∈ D, B.card = A.card ∧ levels p B = levels p A) ∧
      ∃ (hne : (levels p A).Nonempty) (d : ℤ), 0 < d ∧ ¬ (p : ℤ) ∣ d ∧
        P = d * (p : ℤ)^((levels p A).max' hne + 1) ∧
        ∀ B ∈ D, ∀ a ∈ B, ∀ b ∈ B,
          Level p ((levels p A).max' hne) (a-b) → d ∣ a-b := by
  constructor
  · rintro ⟨C,ht,hP⟩
    have hs := (newman_iff hp hc).mp ⟨C,ht A hA⟩
    have hn := Finset.card_pos.mp (show 0 < (levels p A).card by omega)
    have hc' (B : Finset ℤ) (hB : B ∈ D) := shared_card (ht B hB) (ht A hA)
    have hl (B : Finset ℤ) (hB : B ∈ D) :=
      same_levels hp ((hc' B hB).trans hc) hc (ht B hB) (ht A hA)
    refine ⟨hs,fun B hB => ⟨hc' B hB,hl B hB⟩,hn,?_⟩
    exact (family_spectrum hp ⟨A,hA⟩ hn (fun B hB => by rw [hc' B hB,hc,hs]) hl P).mp
      ⟨C,ht,hP⟩
  · rintro ⟨hs,h,hn,hd⟩
    exact (family_spectrum hp ⟨A,hA⟩ hn
      (fun B hB => by rw [(h B hB).1,hc,hs]) (fun B hB => (h B hB).2) P).mpr hd

/-- A different complement may witness every pair, and the same
prescribed *least* period is retained on passing to the whole family. -/
theorem anchor_period_iff (hp : p.Prime) (hA : A ∈ D) (hc : A.card = p ^ (k+1)) (P : ℤ) :
    (∃ C, (∀ B ∈ D, Tiles B C) ∧ Fundamental C P) ↔
      ∀ B ∈ D, ∃ C, Tiles A C ∧ Tiles B C ∧ Fundamental C P := by
  constructor
  · rintro ⟨C,ht,hf⟩ B hB
    exact ⟨C,ht A hA,ht B hB,hf⟩
  · intro h
    obtain ⟨C,h₀,_⟩ := h A hA
    have hs := (newman_iff hp hc).mp ⟨C,h₀⟩
    have hn := Finset.card_pos.mp (show 0 < (levels p A).card by omega)
    have hc' (B : Finset ℤ) (hB : B ∈ D) : B.card = p ^ (levels p A).card := by
      obtain ⟨_,ha,hb,_⟩ := h B hB
      rw [shared_card hb ha, hc, hs]
    have hl (B : Finset ℤ) (hB : B ∈ D) : levels p B = levels p A := by
      obtain ⟨_,ha,hb,_⟩ := h B hB
      exact same_levels hp ((shared_card hb ha).trans hc) hc hb ha
    apply (simultaneous_period_iff hp ⟨A,hA⟩ hn hc' hl P).mpr
    intro B hB
    obtain ⟨C',_,hb,hf⟩ := h B hB
    exact ⟨C',hb,hf⟩

end Atlas426.Newman

#print axioms Atlas426.Newman.shared_card
#print axioms Atlas426.Newman.exact_spectrum
#print axioms Atlas426.Newman.anchor_period_iff
