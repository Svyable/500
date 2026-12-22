/-
Copyright (c) 2026 Svyable contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean

/-! One-hole binary dictionaries: the phase obstruction and an alternating-six gap bound.
The phase model represents the intersection of a word with aligned length-k blocks.
The last theorem is a lower bound on the ordered-start model, not a theorem about
arbitrary variable-length dictionaries or an implementation of the general gcd formula.
-/

namespace OneHole

abbrev PartialBlock (k : Nat) := Fin k → Option Bool
abbrev Block (k : Nat) := Fin k → Bool

def Agrees {k : Nat} (p : PartialBlock k) (b : Block k) : Prop :=
  ∀ i c, p i = some c → b i = c

theorem no_completion_iff_full_hole {k : Nat} (p : PartialBlock k) (w : Block k) :
    (¬ ∃ b, b ≠ w ∧ Agrees p b) ↔ ∀ i, p i = some (w i) := by
  classical
  constructor
  · intro h i
    cases hi : p i with
    | none =>
      exfalso
      apply h
      let b : Block k := fun j =>
        if j = i then !(w j) else (p j).getD (w j)
      refine ⟨b, ?_, ?_⟩
      · intro E
        have H := congrFun E i
        cases hw : w i <;> simp [b, hw] at H
      · intro j c hj
        by_cases E : j = i
        · subst j
          rw [hi] at hj
          contradiction
        · simp [b, E, hj]
    | some c =>
      by_cases hc : c = w i
      · simp [hc]
      · exfalso
        apply h
        let b : Block k := fun j => (p j).getD (w j)
        refine ⟨b, ?_, ?_⟩
        · intro E
          apply hc
          have H := congrFun E i
          simpa [b, hi] using H
        · intro j d hj
          simp [b, hj]
  · intro h ⟨b, hb, ha⟩
    apply hb
    funext i
    exact ha i (w i) (h i)

theorem factor_blocked_iff_every_phase_hit {k : Nat} (w : Block k)
    {Phase Index : Type} (blocks : Phase → Index → PartialBlock k) :
    (¬ ∃ r, ∀ j, ∃ b, b ≠ w ∧ Agrees (blocks r j) b) ↔
      ∀ r, ∃ j, ∀ i, blocks r j i = some (w i) := by
  classical
  constructor
  · intro h r
    by_cases hn : ∃ j, ∀ i, blocks r j i = some (w i)
    · exact hn
    · exfalso
      apply h
      refine ⟨r, fun j => ?_⟩
      by_cases hb : ∃ b, b ≠ w ∧ Agrees (blocks r j) b
      · exact hb
      · exact False.elim (hn ⟨j, (no_completion_iff_full_hole (blocks r j) w).mp hb⟩)
  · intro h ⟨r, hr⟩
    obtain ⟨j, hj⟩ := h r
    exact (no_completion_iff_full_hole (blocks r j) w).mpr hj (hr j)

def altSix : Block 6 := fun i => i.val % 2 == 1

def twentyOne : Block 21 := fun i =>
  if i.val < 10 then i.val % 2 == 1 else
    if i.val = 10 then false else i.val % 2 == 0

def starts : Fin 6 → Nat := fun i =>
  if i.val < 3 then 2 * i.val else 2 * i.val + 5

theorem twentyOne_has_all_phases :
    ∀ r : Fin 6, ∃ j : Fin 6,
      starts j % 6 = r.val ∧ starts j + 6 ≤ 21 ∧
      ∀ i : Fin 6,
        twentyOne ⟨(starts j + i.val) % 21, Nat.mod_lt _ (by decide)⟩ = altSix i := by
  decide

theorem alt_six_ordered_start_lower (a : Nat → Nat)
    (inc : ∀ i < 5, a i < a (i + 1))
    (diff : ∀ i < 5, a i % 6 ≠ a (i + 1) % 6)
    (overlap : ∀ i < 5, a (i + 1) - a i < 6 → (a (i + 1) - a i) % 2 = 0)
    (oddGap : ∃ i < 5, (a (i + 1) - a i) % 2 = 1) :
    21 ≤ a 5 + 6 := by
  have small (i : Nat) (hi : i < 5) : 2 ≤ a (i + 1) - a i := by
    have hp := inc i hi
    by_cases h : 2 ≤ a (i + 1) - a i
    · exact h
    · have he := overlap i hi (by omega)
      omega
  have big (i : Nat) (hi : i < 5) (ho : (a (i + 1) - a i) % 2 = 1) :
      7 ≤ a (i + 1) - a i := by
    have hp := inc i hi
    by_cases h : 7 ≤ a (i + 1) - a i
    · exact h
    · by_cases hs : a (i + 1) - a i < 6
      · have he := overlap i hi hs
        omega
      · have hd := diff i hi
        omega
  obtain ⟨i, hi, ho⟩ := oddGap
  have hb := big i hi ho
  have h0 := small 0 (by decide)
  have h1 := small 1 (by decide)
  have h2 := small 2 (by decide)
  have h3 := small 3 (by decide)
  have h4 := small 4 (by decide)
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hcases with H | H | H | H | H <;> subst i <;> omega

#print axioms no_completion_iff_full_hole
#print axioms factor_blocked_iff_every_phase_hit
#print axioms twentyOne_has_all_phases
#print axioms alt_six_ordered_start_lower

end OneHole
