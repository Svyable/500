import FixedWindow

namespace PrimePatterns.Selection
open Finset

/-- Everything in the test is bounded, including the prime and shift checks. -/
def accepts (H : Finset ℕ) (M p q : ℕ) : Bool :=
  decide (∃ W ∈ (range M).powerset,
    (∀ l ∈ range (W.card+1), l.Prime → ∃ r ∈ range l, ∀ x ∈ W, x%l ≠ r) ∧
    ∀ B ∈ W.powerset, (∃ z ∈ B, ∀ a ∈ H, z+a ∈ B) ∨ p*W.card < q*(W \ B).card)

theorem accepts_iff {H : Finset ℕ} {w M p q : ℕ} (h0 : 0 ∈ H)
    (step : Steps H w) (wheel : Wheel w M) (hwpos : 0 < w) :
    accepts H M p q = true ↔ Witness H p q := by
  unfold accepts
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨W,_,ha,hc⟩
    refine ⟨W,?_,?_⟩
    · intro l hl
      by_cases hm : W.card < l
      · exact large_prime hm
      obtain ⟨r,hr,miss⟩ := ha l (mem_range.mpr (by omega)) hl
      exact ⟨r,mem_range.mp hr,miss⟩
    intro B hb hn
    rcases hc B (mem_powerset.mpr hb) with ⟨z,_,hz⟩|h
    · exact (hn ⟨z,hz⟩).elim
    exact h
  intro h
  obtain ⟨W,hW,ha,hc⟩ := bound_witness h0 step wheel hwpos h
  refine ⟨W,mem_powerset.mpr hW,?_,?_⟩
  · intro l _ hl
    obtain ⟨r,hr,miss⟩ := ha l hl
    exact ⟨r,mem_range.mpr hr,miss⟩
  intro B hb
  by_cases hit : Contains B H
  · obtain ⟨z,hz⟩ := hit
    exact .inl ⟨z,by simpa using hz 0 h0,hz⟩
  exact .inr (hc B (mem_powerset.mp hb) hit)

theorem fixed_decision {H : Finset ℕ} (h0 : 0 ∈ H) {d : ℕ} (hd : d ∈ H)
    (hdp : 0 < d) :
    ∃ M, Wheel (H.sup id) M ∧ ∀ p q : ℕ, 0 < p → 0 < q →
      ∀ e : ℕ → ℕ, (∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) →
        (Achievable H p q e ↔ accepts H M p q = true) := by
  obtain ⟨M,hm⟩ := wheel_exists (H.sup id)
  refine ⟨M,hm,?_⟩
  intro p q hp hq e growth
  rw [finite_iff h0 hd hdp hp hq e growth,
    accepts_iff h0 (span_steps H) hm (hdp.trans_le (le_sup (f := id) hd))]

example : accepts {0,2} 3 1 3 = true := by decide
example : accepts {0,2} 3 1 2 = false := by decide

end PrimePatterns.Selection
