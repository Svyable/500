import Strip

namespace PrimePatterns.Selection
open Finset

/-- Delete points of either of two consecutive quotient colors.
Every translated triple meets each of the five possible deletions. -/
theorem skew_upper {d p q : ℕ} (hd : 0 < d) (hw : Witness (skew d) p q) :
    5*p < 2*q := by
  obtain ⟨W,_,hW⟩ := hw
  let mark := fun a c : ℕ => a/d%5 = c ∨ (a/d+1)%5 = c
  let F := fun c => W.filter (fun a => mark a c)
  have per (c) (hc : c ∈ range 5) : p*W.card < q*(F c).card := by
    have hn : ¬ Contains (W \ F c) (skew d) := by
      rintro ⟨z,hz⟩
      have h (a : ℕ) (ha : a ∈ skew d) : ¬ mark (z+a) c := by
        obtain ⟨hm,hu⟩ := mem_sdiff.mp (hz a ha)
        exact fun hmark => hu (mem_filter.mpr ⟨hm,hmark⟩)
      have h0 := h 0 (by simp [skew])
      have h1 := h d (by simp [skew])
      have h3 := h (3*d) (by simp [skew])
      unfold mark at h0 h1 h3
      rw [Nat.add_zero] at h0
      rw [Nat.add_div_right _ hd] at h1
      rw [show z+3*d = z+d+d+d by omega,Nat.add_div_right _ hd,
        Nat.add_div_right _ hd,Nat.add_div_right _ hd] at h3
      have := mem_range.mp hc
      omega
    have h := hW _ sdiff_subset hn
    rwa [Finset.sdiff_sdiff_eq_self (show F c ⊆ W from filter_subset _ _)] at h
  have cnt : (∑ c ∈ range 5, (F c).card) ≤ 2*W.card := by
    simp only [F,card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _a ∈ W, (2 : ℕ) := by
        apply sum_le_sum
        intro a _
        rw [← card_filter]
        have hs : (range 5).filter (fun c => mark a c) ⊆ {a/d%5,(a/d+1)%5} := by
          intro c hc
          rcases (mem_filter.mp hc).2 with h | h
          · exact mem_insert.mpr (.inl h.symm)
          · exact mem_insert.mpr (.inr (mem_singleton.mpr h.symm))
        exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))
      _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  have h := sum_lt_sum_of_nonempty (show (range 5).Nonempty from ⟨0,by simp⟩) per
  rw [sum_const,Nat.nsmul_eq_mul,card_range,← Nat.mul_assoc,← Finset.mul_sum] at h
  have h' := lt_of_lt_of_le h (Nat.mul_le_mul_left q cnt)
  rw [Nat.mul_left_comm q 2,← Nat.mul_assoc 2] at h'
  exact Nat.lt_of_mul_lt_mul_right h'

/-- The spacing can depend on the missed fraction. -/
theorem two_fifths_iff {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    (∃ d : ℕ, 0 < d ∧ Achievable (skew d) p q e) ↔ 5*p < 2*q := by
  refine ⟨?_,fun h => skew_lower hq h e growth⟩
  rintro ⟨d,hd,h⟩
  exact skew_upper hd (extract_witness (by simp [skew]) (show d ∈ skew d by simp [skew]) hd hp h)

end PrimePatterns.Selection
