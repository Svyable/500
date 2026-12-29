import Model

namespace Fair
open Finset

/-- Removing the outer clause permits all groups to be inactive.
Removing a group clause or an edge clause permits that group alone
to be active. In the edge case only the exempted coordinate is true
in the active group. -/
theorem minimal_blocks {m k : ℕ} (hk : 0 < k) : Minimal (blocks m k) := by
  let j₀ : Fin k := ⟨0, hk⟩
  constructor
  · intro a
    by_cases h : ∃ i : Fin m, a (y i) = true
    · obtain ⟨i, hi⟩ := h
      by_cases g : ∃ j : Fin k, a (x i j) = true
      · obtain ⟨j, hj⟩ := g
        refine ⟨edge i j, ?_⟩
        intro l hl
        rcases mem_insert.mp hl with rfl | hl
        · simpa only [hi] using (by decide : true ≠ false)
        · obtain rfl := mem_singleton.mp hl
          simpa only [hj] using (by decide : true ≠ false)
      · refine ⟨big i, ?_⟩
        intro l hl
        obtain ⟨j, _, rfl⟩ := mem_image.mp hl
        exact fun e => g ⟨j,e⟩
    · refine ⟨none, ?_⟩
      intro l hl
      obtain ⟨i, _, rfl⟩ := mem_image.mp hl
      exact fun e => h ⟨i,e⟩
  · rintro (_ | (i | ⟨i,j⟩))
    · refine ⟨Sum.elim (fun _ => false) (fun _ => true), ?_⟩
      rintro (_ | (r | ⟨r,s⟩)) ne
      · exact (ne rfl).elim
      · exact ⟨(x r j₀, true), mem_image.mpr ⟨j₀, mem_univ _, rfl⟩, rfl⟩
      · exact ⟨(y r, false), mem_insert_self _ _, rfl⟩
    · let a : Var m k → Bool := Sum.elim (fun r => decide (r = i))
        (fun z => decide (z.1 ≠ i))
      refine ⟨a, ?_⟩
      rintro (_ | (r | ⟨r,s⟩)) ne
      · exact ⟨(y i, true), mem_image.mpr ⟨i, mem_univ _, rfl⟩, by simp [a]⟩
      · have h : r ≠ i := fun e => ne (by rw [e])
        exact ⟨(x r j₀, true), mem_image.mpr ⟨j₀, mem_univ _, rfl⟩, by simp [a,h]⟩
      · by_cases h : r = i
        · exact ⟨(x r s, false), mem_insert_of_mem (mem_singleton_self _), by simp [a,h]⟩
        · exact ⟨(y r, false), mem_insert_self _ _, by simp [a,h]⟩
    · let a : Var m k → Bool := Sum.elim (fun r => decide (r = i))
        (fun z => decide (z.1 ≠ i ∨ z.2 = j))
      refine ⟨a, ?_⟩
      rintro (_ | (r | ⟨r,s⟩)) ne
      · exact ⟨(y i, true), mem_image.mpr ⟨i, mem_univ _, rfl⟩, by simp [a]⟩
      · exact ⟨(x r j, true), mem_image.mpr ⟨j, mem_univ _, rfl⟩, by simp [a]⟩
      · by_cases h : r = i
        · have g : s ≠ j := fun e => ne (by rw [h,e])
          exact ⟨(x r s, false), mem_insert_of_mem (mem_singleton_self _), by simp [a,h,g]⟩
        · exact ⟨(y r, false), mem_insert_self _ _, by simp [a,h]⟩

/-- Two identical indexed clauses would contradict deletion minimality. -/
theorem injective_blocks {m k : ℕ} (hk : 0 < k) : Function.Injective (blocks m k) := by
  have h : Minimal (blocks m k) := minimal_blocks hk
  intro c d eq
  by_contra ne
  obtain ⟨a, ha⟩ := h.2 c
  obtain ⟨b, hb⟩ := h.1 a
  by_cases e : b = c
  · obtain ⟨l, hl, sat⟩ := ha d (Ne.symm ne)
    exact hb l (by rw [e,eq]; exact hl) sat
  · obtain ⟨l, hl, sat⟩ := ha b e
    exact hb l hl sat

end Fair
