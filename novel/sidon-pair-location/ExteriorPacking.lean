import ExteriorRepair

/-!
# Exterior Sidon insertion: integral dual packing (rho = rho* core)

For an exterior candidate the conflict certificates form a forest
(`exterior_forest`). This file proves the integrality consequence that the
fractional repair cost cannot underprice the integral one: at the optimum
budget `k` there are `k` pairwise label-disjoint certificates. Any fractional
cover assigns weight at least `1` to the label set of each packed
certificate, and those label sets are disjoint, so every fractional cover has
total weight at least `k`; the integral cover of size `k` is itself a
fractional cover. Hence rho = rho* for exterior candidates. The Lean content
is the integral dual packing and its weak-duality bound against every
integral cover; the fractional sandwich is the one-paragraph argument above
(see EXTERIOR-PACKING.md), not a formalized LP.

Mechanism: leaf induction. A leaf certificate `p` with shared label `v` is
label-disjoint from *every* certificate in the residual `avoid v L`: a
residual certificate sharing any label with `p` would be a neighbor of `p`,
hence hit by `v`, contradicting residual membership. So the optimal packing
of the residual extends by `p`, matching the exact budget recurrence
`leaf_step_budget_iff` step for step.

Interior falsifier: the triangle certificates of `interior_triangle` are
pairwise label-sharing, so every packing has size at most `1`, while no
single label covers all three: budget `2` with packing `1`. Integrality is
an exterior phenomenon, exactly as the forest characterization predicts.
-/

namespace SidonInsertionRepair

open SidonPairLocation

/-- A packing: distinct certificates sharing no label. This is an integral
dual feasible solution of value `P.length` for the cover LP. -/
def LabelDisjoint (P : List Triple) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ v, Hits v p → ¬ Hits v q

/-- Weak duality against integral covers: a packing lower-bounds every
cover, with no exterior hypothesis. Each cover label can hit at most one
packed certificate. -/
theorem packing_le_cover {P : List Triple} {D : List Nat}
    (hP : P.Nodup) (hpack : LabelDisjoint P)
    (hcover : ∀ p ∈ P, ∃ v ∈ D, Hits v p) : P.length ≤ D.length := by
  induction P generalizing D with
  | nil => exact Nat.zero_le _
  | cons p P ih =>
    rw [List.nodup_cons] at hP
    obtain ⟨v, hvD, hvp⟩ := hcover p (List.mem_cons_self)
    have hcover' : ∀ q ∈ P, ∃ u ∈ D.erase v, Hits u q := by
      intro q hqP
      obtain ⟨u, huD, huq⟩ := hcover q (List.mem_cons_of_mem p hqP)
      refine ⟨u, (List.mem_erase_of_ne ?_).mpr huD, huq⟩
      intro he
      have hpq : p ≠ q := fun e => hP.1 (e ▸ hqP)
      exact hpack p (List.mem_cons_self) q (List.mem_cons_of_mem p hqP)
        hpq v hvp (he ▸ huq)
    have ih' := ih hP.2
      (fun a ha b hb hab w haw =>
        hpack a (List.mem_cons_of_mem p ha) b (List.mem_cons_of_mem p hb)
          hab w haw) hcover'
    have hlen := List.length_erase_of_mem hvD
    have hvpos : 0 < D.length := List.length_pos_iff_exists_mem.mpr ⟨v, hvD⟩
    simp only [List.length_cons]
    omega

/-- Integral dual packing at the optimum, by leaf induction on the residual.
Strong induction on `L.length`; the budget recurrence and the packing
extension consume exactly the same leaf step. -/
theorem exterior_packing_of_minimal {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (hside : Exterior A x) :
    ∀ (n : Nat) (L : List Triple), L.length ≤ n →
      (∀ p ∈ L, Valid A x p) → ∀ k : Nat, Budget L k →
      (k = 0 ∨ ¬ Budget L (k - 1)) →
      ∃ P : List Triple, (∀ p ∈ P, p ∈ L) ∧ P.Nodup ∧
        P.length = k ∧ LabelDisjoint P := by
  intro n
  induction n with
  | zero =>
    intro L hLn hvalid k hbudget hmin
    have hL : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hLn)
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact ⟨[], by simp, List.nodup_nil, by simp [hk],
        by simp [LabelDisjoint]⟩
    · rcases hmin with h0 | hnot
      · omega
      · exact absurd ⟨[], by simp, by simp [Covers, hL]⟩ hnot
  | succ n ih =>
    intro L hLn hvalid k hbudget hmin
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact ⟨[], by simp, List.nodup_nil, by simp [hk],
        by simp [LabelDisjoint]⟩
    · have hL : L ≠ [] := by
        intro he
        rcases hmin with h0 | hnot
        · omega
        · exact hnot ⟨[], by simp, by simp [Covers, he]⟩
      obtain ⟨p, hp, hleaf⟩ := exterior_forest hA hx hside L hvalid hL
      obtain ⟨v, hh, hmax⟩ := leaf_label hleaf
      have hstep := leaf_step_budget_iff hp hh hmax (k - 1)
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1] at hstep
      have hbudget' : Budget (avoid v L) (k - 1) := hstep.mp hbudget
      have hmin' : k - 1 = 0 ∨ ¬ Budget (avoid v L) (k - 1 - 1) := by
        by_cases hk2 : k - 1 = 0
        · exact Or.inl hk2
        · refine Or.inr ?_
          intro hb
          rcases hmin with h0 | hnot
          · omega
          · apply hnot
            have hstep2 := leaf_step_budget_iff hp hh hmax (k - 1 - 1)
            have : k - 1 - 1 + 1 = k - 1 := by omega
            rw [this] at hstep2
            exact hstep2.mpr hb
      have hlt : (avoid v L).length ≤ n := by
        have := avoid_length_lt hp hh; omega
      obtain ⟨P, hPsub, hPnodup, hPlen, hPpack⟩ :=
        ih (avoid v L) hlt
          (fun q hq => hvalid q ((mem_avoid v L q).mp hq).1)
          (k - 1) hbudget' hmin'
      have hpP : p ∉ P := by
        intro h
        exact ((mem_avoid v L p).mp (hPsub p h)).2 hh
      refine ⟨p :: P, ?_, List.nodup_cons.mpr ⟨hpP, hPnodup⟩, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hp
        · exact ((mem_avoid v L q).mp (hPsub q hq)).1
      · simp only [List.length_cons, hPlen]; omega
      · intro a ha b hb hab w haw hbw
        by_cases hap : a = p
        · subst hap
          rcases List.mem_cons.mp hb with hbp | hbP
          · exact hab hbp.symm
          · exact ((mem_avoid v L b).mp (hPsub b hbP)).2
              (hmax b ((mem_avoid v L b).mp (hPsub b hbP)).1
                ⟨hab, w, haw, hbw⟩)
        · by_cases hbp : b = p
          · subst hbp
            rcases List.mem_cons.mp ha with hap' | haP
            · exact hap hap'
            · exact ((mem_avoid v L a).mp (hPsub a haP)).2
                (hmax a ((mem_avoid v L a).mp (hPsub a haP)).1
                  ⟨fun e => hab e.symm, w, hbw, haw⟩)
          · rcases List.mem_cons.mp ha with hap' | haP
            · exact hap hap'
            · rcases List.mem_cons.mp hb with hbp' | hbP
              · exact hbp hbp'
              · exact hPpack a haP b hbP hab w haw hbw

/-- The optimum exterior repair budget is attained by a packing: rho equals
the integral dual optimum, hence (written sandwich, EXTERIOR-PACKING.md)
rho = rho* against every fractional cover. -/
theorem exterior_rho_eq_packing {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (hside : Exterior A x)
    (L : List Triple) (hvalid : ∀ p ∈ L, Valid A x p)
    (k : Nat) (hbudget : Budget L k) (hmin : k = 0 ∨ ¬ Budget L (k - 1)) :
    ∃ P : List Triple, (∀ p ∈ P, p ∈ L) ∧ P.Nodup ∧ P.length = k ∧
      LabelDisjoint P ∧
      ∀ D : List Nat, Covers D L → P.length ≤ D.length := by
  obtain ⟨P, hsub, hnodup, hlen, hpack⟩ :=
    exterior_packing_of_minimal hA hx hside L.length L (Nat.le_refl _) hvalid k
      hbudget hmin
  exact ⟨P, hsub, hnodup, hlen, hpack, fun D hD =>
    packing_le_cover hnodup hpack
      (fun p hp => hD p (hsub p hp))⟩

/-- Interior falsifier: on the triangle certificates every packing has size
at most one, yet budget one is impossible. Packing integrality fails
interior, so the exterior hypothesis is essential, not decorative. -/
theorem interior_packing_gap :
    let p : Triple := ⟨0, 2, 2⟩
    let q : Triple := ⟨2, 3, 3⟩
    let r : Triple := ⟨3, 0, 7⟩
    Budget [p, q, r] 2 ∧ ¬ Budget [p, q, r] 1 ∧
    ∀ P : List Triple, (∀ c ∈ P, c ∈ [p, q, r]) → P.Nodup →
      LabelDisjoint P → P.length ≤ 1 := by
  refine ⟨⟨[2, 3], by decide, ?_⟩, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨2, by decide, Or.inr (Or.inl rfl)⟩
    · exact ⟨2, by decide, Or.inl rfl⟩
    · exact ⟨3, by decide, Or.inl rfl⟩
  · rintro ⟨D, hDlen, hcover⟩
    obtain ⟨a, haD, hap⟩ := hcover ⟨0, 2, 2⟩ (by decide)
    obtain ⟨b, hbD, hbq⟩ := hcover ⟨2, 3, 3⟩ (by decide)
    obtain ⟨c, hcD, hcr⟩ := hcover ⟨3, 0, 7⟩ (by decide)
    -- D has at most one element, so a = b = c hits all three certificates.
    have hab : a = b := by
      match D, haD, hbD, hDlen with
      | [], ha, _, _ => exact absurd ha (by simp)
      | [d], ha, hb, _ =>
        simp only [List.mem_singleton] at ha hb; rw [ha, hb]
      | d :: e :: _, _, _, hlen => simp at hlen
    have hac : a = c := by
      match D, haD, hcD, hDlen with
      | [], ha, _, _ => exact absurd ha (by simp)
      | [d], ha, hc, _ =>
        simp only [List.mem_singleton] at ha hc; rw [ha, hc]
      | d :: e :: _, _, _, hlen => simp at hlen
    rcases hap with h | h | h <;> rcases hbq with h' | h' | h' <;>
      rcases hcr with h'' | h'' | h'' <;> dsimp only at h h' h'' <;> omega
  · intro P hsub hnodup hpack
    by_cases hle : P.length ≤ 1
    · exact hle
    · exfalso
      have hgt : 1 < P.length := by omega
      -- Two distinct members of P share a label (pairwise, by cases).
      obtain ⟨a, haP, b, hbP, hab⟩ : ∃ a ∈ P, ∃ b ∈ P, a ≠ b := by
        match P, hgt with
        | [], h => simp at h
        | [_], h => simp at h
        | a :: b :: _, _ =>
          exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem a
            (List.mem_cons_self), by
            intro e
            rw [List.nodup_cons] at hnodup
            exact hnodup.1 (e ▸ List.mem_cons_self)⟩
      have ha := hsub a haP
      have hb := hsub b hbP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact hab rfl
      · exact hpack _ haP _ hbP hab 2 (Or.inr (Or.inl rfl)) (Or.inl rfl)
      · exact hpack _ haP _ hbP hab 0 (Or.inl rfl) (Or.inr (Or.inl rfl))
      · exact hpack _ haP _ hbP hab 2 (Or.inl rfl) (Or.inr (Or.inl rfl))
      · exact hab rfl
      · exact hpack _ haP _ hbP hab 3 (Or.inr (Or.inl rfl)) (Or.inl rfl)
      · exact hpack _ haP _ hbP hab 0 (Or.inr (Or.inl rfl)) (Or.inl rfl)
      · exact hpack _ haP _ hbP hab 3 (Or.inl rfl) (Or.inr (Or.inl rfl))
      · exact hab rfl

/-- Boundary control: empty residual, budget zero, empty packing. -/
theorem packing_boundary :
    LabelDisjoint ([] : List Triple) ∧ Budget ([] : List Triple) 0 :=
  ⟨by simp [LabelDisjoint], ⟨[], by simp, by simp [Covers]⟩⟩

#print axioms packing_le_cover
#print axioms exterior_packing_of_minimal
#print axioms exterior_rho_eq_packing
#print axioms interior_packing_gap
#print axioms packing_boundary


end SidonInsertionRepair
