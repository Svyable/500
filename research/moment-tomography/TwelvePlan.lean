import TwelveBase

/-!
# Two explicit protocols on the rebased switch family

The candidate set is the seventeen indicated images. The construction
does not assume that they exhaust their entire moment fibre.
-/

namespace MomentTomography

private abbrev Image := Grid 12 12
private abbrev Tag := Option (Fin 4 × Fin 4)
private abbrev Cell := Fin 12 × Fin 12

/-- The background and sixteen switches on the same report. -/
def switchFamily12 (P : Grid 12 12) : Prop := ∃ t, switchGrid hard12 hard12 t = P

private inductive Plan : ℕ → Type
  | done : Plan 0
  | step {d} (i j : Fin 12) (no yes : Plan d) : Plan (d+1)

private def Plan.read : {d : ℕ} → Plan d → Image → ℕ
  | 0, .done, _ => 0
  | _+1, .step i j no yes, P =>
    if P i j then 2 * yes.read P + 1 else 2 * no.read P

private theorem Plan.resolves {d : ℕ} (t : Plan d) {S : Image → Prop}
    (h : ∀ P Q, S P → S Q → t.read P = t.read Q → P = Q) : Resolves d S := by
  induction t generalizing S with
  | done => exact fun P Q p q => h P Q p q rfl
  | step i j no yes ih₀ ih₁ =>
    refine ⟨i, j, ?_⟩
    intro b
    cases b
    · apply ih₀
      rintro P Q ⟨p, hp⟩ ⟨q, hq⟩ eq
      exact h P Q p q (by simp [Plan.read, hp, hq, eq])
    · apply ih₁
      rintro P Q ⟨p, hp⟩ ⟨q, hq⟩ eq
      exact h P Q p q (by simp [Plan.read, hp, hq, eq])

private def finalRead (i j : Fin 12) : Plan 1 := .step i j .done .done

private def penultimate (i j : Fin 12) : Plan 2 :=
  .step i j (finalRead 0 0) (finalRead 0 0)

private def plan12 : Plan 5 :=
  .step 4 4
    (.step 2 3
      (.step 2 0 (penultimate 1 2) (penultimate 2 5))
      (.step 0 2 (penultimate 2 1) (penultimate 5 2)))
    (.step 0 0
      (.step 0 1 (penultimate 6 4) (.step 1 0 (finalRead 4 6) (finalRead 0 0)))
      (.step 0 5 (penultimate 5 0) (penultimate 5 0)))

private def panel12 : Fin 6 → Cell := ![(0,0), (0,4), (4,6), (6,11), (10,2), (11,8)]

private def label (p : Fin 17) : Tag :=
  if h : p.val = 16 then none else some (⟨p.val / 4, by omega⟩, ⟨p.val % 4, by omega⟩)

private theorem covers : ∀ t : Tag, ∃ p, label p = t := by
  rintro (_ | ⟨i,j⟩)
  · exact ⟨16,rfl⟩
  · revert i j
    decide +kernel

private def frame (p : Fin 17) : Image := switchGrid hard12 hard12 (label p)

set_option maxHeartbeats 1600000 in
private theorem splitTags : ∀ p q, plan12.read (frame p) = plan12.read (frame q) → p = q := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem identify : ∀ p q, (∀ i, frame p (panel12 i).1 (panel12 i).2 =
    frame q (panel12 i).1 (panel12 i).2) → p = q := by
  decide +kernel

theorem five_adaptive_switches : Resolves 5 switchFamily12 := by
  apply plan12.resolves
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ h
  obtain ⟨p,rfl⟩ := covers a
  obtain ⟨q,rfl⟩ := covers b
  rw [splitTags p q h]

theorem four_adaptive_switches_fail : ¬ Resolves 4 switchFamily12 := by
  intro h
  have small := card_le_of_resolves h _ (switchGrid_injective hard12 hard12)
    (fun i => ⟨i, rfl⟩)
  exact (by decide : ¬ Fintype.card Tag ≤ 2^4) small

theorem six_fixed_switches :
    ∃ q : Fin 6 → Fin 12 × Fin 12, ∀ P Q, switchFamily12 P → switchFamily12 Q →
      (∀ i, P (q i).1 (q i).2 = Q (q i).1 (q i).2) → P = Q := by
  refine ⟨panel12, ?_⟩
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ h
  obtain ⟨p,rfl⟩ := covers a
  obtain ⟨r,rfl⟩ := covers b
  rw [identify p r h]

#print axioms five_adaptive_switches
#print axioms four_adaptive_switches_fail
#print axioms six_fixed_switches

end MomentTomography
