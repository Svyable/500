module
public import Mathlib

@[expose] public section
open scoped BigOperators

namespace PackingSurplus

variable {α : Type*} [DecidableEq α]

/-- A packing is a subfamily of the menu with disjoint supports. -/
def Pack (F P : Finset (Finset α)) : Prop :=
  P ⊆ F ∧ ∀ s ∈ P, ∀ t ∈ P, s ≠ t → Disjoint s t

noncomputable def mass (m : α → ℝ) (U : Finset α) : ℝ :=
  ∑ x ∈ U, m x

noncomputable def value (w : Finset α → ℝ) (P : Finset (Finset α)) : ℝ :=
  ∑ s ∈ P, w s

def covered (P : Finset (Finset α)) : Finset α := P.biUnion id

noncomputable def surplus (m : α → ℝ) (w : Finset α → ℝ)
    (P : Finset (Finset α)) : ℝ :=
  ∑ s ∈ P, (w s - mass m s)

theorem covered_subset {F P : Finset (Finset α)} {U : Finset α}
    (hP : Pack F P) (hF : ∀ s ∈ F, s ⊆ U) :
    covered P ⊆ U := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx
  exact hF s (hP.1 hs) hxs

theorem covered_mass (m : α → ℝ) {F P : Finset (Finset α)}
    (hP : Pack F P) : mass m (covered P) = ∑ s ∈ P, mass m s := by
  unfold mass covered
  apply Finset.sum_biUnion
  intro s hs t ht hne
  exact hP.2 s hs t ht hne

/-- The entire excess of the baseline over a packing is its uncovered mass. -/
theorem accounting (m : α → ℝ) (w : Finset α → ℝ)
    {F P : Finset (Finset α)} {U : Finset α}
    (hP : Pack F P) (hF : ∀ s ∈ F, s ⊆ U) :
    value w P = mass m U + surplus m w P - mass m (U \ covered P) := by
  have h := Finset.sum_sdiff (f := m) (covered_subset hP hF)
  change mass m (U \ covered P) + mass m (covered P) = mass m U at h
  rw [covered_mass m hP] at h
  unfold value surplus
  rw [Finset.sum_sub_distrib]
  linarith

omit [DecidableEq α] in
theorem pack_filter {F P : Finset (Finset α)} (hP : Pack F P)
    (p : Finset α → Prop) [DecidablePred p] : Pack F (P.filter p) := by
  refine ⟨fun s hs => hP.1 (Finset.mem_filter.mp hs).1, ?_⟩
  intro s hs t ht hne
  exact hP.2 s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1 hne

omit [DecidableEq α] in
/-- Discard nonpositive excesses, without sacrificing the surplus maximum. -/
theorem positive_pruning (m : α → ℝ) (w : Finset α → ℝ)
    (P : Finset (Finset α)) :
    surplus m w P ≤ surplus m w (P.filter fun s => 0 < w s - mass m s) := by
  classical
  unfold surplus
  have h := Finset.sum_filter_add_sum_filter_not
    P (fun s => 0 < w s - mass m s) (fun s => w s - mass m s)
  have hneg : (∑ s ∈ P.filter (fun s => ¬ 0 < w s - mass m s),
      (w s - mass m s)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro s hs
    exact le_of_not_gt (Finset.mem_filter.mp hs).2
  linarith

/-- A missing atom can be inserted as its singleton without overlap. -/
theorem insert_missing {F P : Finset (Finset α)} {x : α}
    (hP : Pack F P) (hx : x ∉ covered P) (hf : {x} ∈ F) :
    Pack F (insert {x} P) := by
  have hmiss : ∀ s ∈ P, x ∉ s := by
    intro s hs hxs
    exact hx (Finset.mem_biUnion.mpr ⟨s, hs, hxs⟩)
  refine ⟨?_, ?_⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hf
    · exact hP.1 hs
  · intro s hs t ht hne
    rcases Finset.mem_insert.mp hs with rfl | hs
    · rcases Finset.mem_insert.mp ht with rfl | ht
      · exact (hne rfl).elim
      · exact Finset.disjoint_singleton_left.mpr (hmiss t ht)
    · rcases Finset.mem_insert.mp ht with rfl | ht
      · exact (Finset.disjoint_singleton_left.mpr (hmiss s hs)).symm
      · exact hP.2 s hs t ht hne

/-- Singleton saturation completes any packing without changing its surplus. -/
theorem complete (m : α → ℝ) (w : Finset α → ℝ)
    {F P : Finset (Finset α)} {U : Finset α}
    (hP : Pack F P) (hF : ∀ s ∈ F, s ⊆ U)
    (hs : ∀ x ∈ U, {x} ∈ F ∧ w {x} = m x) :
    ∃ Q, Pack F Q ∧ P ⊆ Q ∧ covered Q = U ∧ surplus m w Q = surplus m w P := by
  classical
  let C := F.powerset.filter fun Q => Pack F Q ∧ P ⊆ Q ∧
    surplus m w Q = surplus m w P
  have hC : C.Nonempty := ⟨P, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hP.1, hP, Finset.Subset.rfl, rfl⟩⟩
  obtain ⟨Q, hQ, hmax⟩ := Finset.exists_max_image C (fun Q => (covered Q).card) hC
  have hq := (Finset.mem_filter.mp hQ).2
  have hsub := covered_subset hq.1 hF
  have hc : covered Q = U := by
    apply Finset.Subset.antisymm hsub
    intro x hx
    by_contra hm
    have hsing : ({x} : Finset α) ∉ Q := by
      intro hmem
      exact hm (Finset.mem_biUnion.mpr ⟨{x}, hmem, by simp⟩)
    have hp := insert_missing hq.1 hm (hs x hx).1
    have hv : surplus m w (insert {x} Q) = surplus m w P := by
      unfold surplus
      rw [Finset.sum_insert hsing, (hs x hx).2]
      simp only [mass, Finset.sum_singleton, sub_self, zero_add]
      exact hq.2.2
    have hmem : insert {x} Q ∈ C := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hp.1, hp, fun s h => Finset.mem_insert_of_mem (hq.2.1 h), hv⟩
    have heq : covered (insert {x} Q) = insert x (covered Q) := by
      simp [covered, Finset.biUnion_insert]
    have hh := hmax _ hmem
    rw [heq, Finset.card_insert_of_notMem hm] at hh
    omega
  exact ⟨Q, hq.1, hq.2.1, hc, hq.2.2⟩

/-- Sharp finite exception-packing identity, with attained optima on both sides.
No laminarity is needed; the disjoint-support and singleton hypotheses are explicit. -/
theorem exact_maxima (m : α → ℝ) (w : Finset α → ℝ)
    (F : Finset (Finset α)) (U : Finset α)
    (hm : ∀ x ∈ U, 0 ≤ m x) (hF : ∀ s ∈ F, s ⊆ U)
    (hs : ∀ x ∈ U, {x} ∈ F ∧ w {x} = m x) :
    ∃ A B, Pack F A ∧ Pack F B ∧
      (∀ s ∈ B, 0 < w s - mass m s) ∧
      (∀ P, Pack F P → value w P ≤ value w A) ∧
      (∀ P, Pack F P → surplus m w P ≤ surplus m w B) ∧
      value w A = mass m U + surplus m w B := by
  classical
  let C := F.powerset.filter fun P => Pack F P
  have hC : C.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [Pack]⟩⟩
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image C (surplus m w) hC
  have hd : Pack F D := (Finset.mem_filter.mp hD).2
  let B := D.filter fun s => 0 < w s - mass m s
  have hb : Pack F B := pack_filter hd _
  have hpos : ∀ s ∈ B, 0 < w s - mass m s :=
    fun s h => (Finset.mem_filter.mp h).2
  have hbest : ∀ P, Pack F P → surplus m w P ≤ surplus m w B := by
    intro P hp
    have hp' : P ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hp.1, hp⟩
    exact (hmax P hp').trans (positive_pruning m w D)
  obtain ⟨A, ha, _, hc, hv⟩ := complete m w hb hF hs
  have he := accounting m w ha hF
  simp only [hc, Finset.sdiff_self, mass, Finset.sum_empty, sub_zero, hv] at he
  change value w A = mass m U + surplus m w B at he
  refine ⟨A, B, ha, hb, hpos, ?_, hbest, he⟩
  intro P hp
  have h := accounting m w hp hF
  have hn : 0 ≤ mass m (U \ covered P) := Finset.sum_nonneg
    (fun x hx => hm x (Finset.mem_sdiff.mp hx).1)
  linarith [hbest P hp]

/-- Without singleton saturation the baseline need not be attainable. -/
theorem empty_menu_falsifier :
    ¬ ∃ P : Finset (Finset (Fin 1)), Pack ∅ P ∧
      value (fun _ => (0 : ℝ)) P = mass (α := Fin 1) (fun _ => (1 : ℝ)) Finset.univ := by
  rintro ⟨P, _, h⟩
  simp [value, mass] at h

#print axioms empty_menu_falsifier
#print axioms covered_subset
#print axioms covered_mass
#print axioms accounting
#print axioms pack_filter
#print axioms positive_pruning
#print axioms insert_missing
#print axioms complete
#print axioms exact_maxima

end PackingSurplus
