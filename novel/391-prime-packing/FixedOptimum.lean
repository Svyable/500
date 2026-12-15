import FixedDecision

namespace PrimePatterns.Selection
open Finset
open scoped Classical

/-- An actual optimal deletion count on a given host. -/
def MinimumLoss (H W : Finset ℕ) (v : ℕ) : Prop :=
  (∃ B ⊆ W, ¬ Contains B H ∧ (W \ B).card = v) ∧
  ∀ B ⊆ W, ¬ Contains B H → v ≤ (W \ B).card

theorem loss_exists {H : Finset ℕ} (h0 : 0 ∈ H) (W : Finset ℕ) :
    ∃ v, MinimumLoss H W v := by
  let S := W.powerset.filter (fun B => ¬ Contains B H)
  have ne : S.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    rintro ⟨z,hz⟩
    exact notMem_empty _ (hz 0 h0)
  obtain ⟨B,hb,least⟩ := S.exists_min_image (fun A => (W \ A).card) ne
  obtain ⟨hsub,avoid⟩ := mem_filter.mp hb
  exact ⟨_,⟨B,mem_powerset.mp hsub,avoid,rfl⟩,fun A ha hn =>
    least A (mem_filter.mpr ⟨mem_powerset.mpr ha,hn⟩)⟩

/-- A single nonempty admissible optimizer works simultaneously for
all tolerances. The common denominator M! is only used for comparing
candidates. The actual threshold has denominator at most M. -/
theorem fixed_optimum {H : Finset ℕ} {w M : ℕ} (h0 : 0 ∈ H) (step : Steps H w)
    (wheel : Wheel w M) (hwpos : 0 < w) :
    ∃ W ⊆ range M, Admissible W ∧ W.Nonempty ∧ ∃ v, MinimumLoss H W v ∧
      ∀ p q, Witness H p q ↔ p*W.card < q*v := by
  choose loss spec using loss_exists h0
  let S := (range M).powerset.filter (fun W => Admissible W ∧ W.Nonempty)
  have ne : S.Nonempty := by
    refine ⟨{0},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr
      (mem_range.mpr wheel.1)),?_,singleton_nonempty _⟩⟩
    intro l hl
    exact ⟨1,hl.one_lt,by simp⟩
  let score := fun W : Finset ℕ => loss W * (M.factorial / W.card)
  have compare (W : Finset ℕ) (hW : W ∈ S) (p q : ℕ) :
      p*W.card < q*loss W ↔ p*M.factorial < q*score W := by
    obtain ⟨hs,_,hne⟩ := mem_filter.mp hW
    have le : W.card ≤ M := (card_le_card (mem_powerset.mp hs)).trans (card_range M).le
    have dv := Nat.dvd_factorial (card_pos.mpr hne) le
    have pos := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos M) dv) (card_pos.mpr hne)
    unfold score
    have he : p*M.factorial = p*W.card*(M.factorial/W.card) := by
      rw [Nat.mul_assoc,Nat.mul_div_cancel' dv]
    rw [he,← Nat.mul_assoc q]
    exact ⟨fun h => Nat.mul_lt_mul_of_pos_right h pos,Nat.lt_of_mul_lt_mul_right⟩
  obtain ⟨W,hW,best⟩ := S.exists_max_image score ne
  obtain ⟨hs,hadm,hne⟩ := mem_filter.mp hW
  refine ⟨W,mem_powerset.mp hs,hadm,hne,loss W,spec W,?_⟩
  intro p q
  constructor
  · intro witness
    obtain ⟨A,hA,ha,cost⟩ := bound_witness h0 step wheel hwpos witness
    obtain ⟨B,hb,avoid,eq⟩ := (spec A).1
    have h := cost B hb avoid
    have ane : A.Nonempty := by
      by_contra hn
      have he := not_nonempty_iff_eq_empty.mp hn
      simp [he] at h
    rw [eq] at h
    have hmem : A ∈ S := mem_filter.mpr ⟨mem_powerset.mpr hA,ha,ane⟩
    exact (compare W hW p q).mpr (lt_of_lt_of_le ((compare A hmem p q).mp h)
      (Nat.mul_le_mul_left q (best A hmem)))
  intro h
  exact ⟨W,hadm,fun B hb hn => h.trans_le (Nat.mul_le_mul_left q ((spec W).2 B hb hn))⟩

theorem rational_cutoff {H : Finset ℕ} (h0 : 0 ∈ H) {d : ℕ} (hd : d ∈ H) (hdp : 0 < d) :
    ∃ M, Wheel (H.sup id) M ∧ ∃ v s : ℕ, 0 < s ∧ s ≤ M ∧ v ≤ s ∧
      ∀ p q : ℕ, 0 < p → 0 < q → ∀ e : ℕ → ℕ, (∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) →
        (Achievable H p q e ↔ p*s < q*v) := by
  obtain ⟨M,hm⟩ := wheel_exists (H.sup id)
  obtain ⟨W,hW,_,ne,v,hv,opt⟩ := fixed_optimum h0 (span_steps H) hm
    (hdp.trans_le (le_sup (f := id) hd))
  obtain ⟨B,_,_,eq⟩ := hv.1
  refine ⟨M,hm,v,W.card,card_pos.mpr ne,(card_le_card hW).trans (card_range M).le,
    by rw [← eq]; exact card_le_card sdiff_subset,?_⟩
  intro p q hp hq e growth
  exact (finite_iff h0 hd hdp hp hq e growth).trans (opt p q)

end PrimePatterns.Selection
