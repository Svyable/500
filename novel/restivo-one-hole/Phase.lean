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
  change 2 ≤ a 1 - a 0 at h0
  change 2 ≤ a 2 - a 1 at h1
  change 2 ≤ a 3 - a 2 at h2
  change 2 ≤ a 4 - a 3 at h3
  change 2 ≤ a 5 - a 4 at h4
  rcases hcases with H | H | H | H | H
  · subst i
    change 7 ≤ a 1 - a 0 at hb
    omega
  · subst i
    change 7 ≤ a 2 - a 1 at hb
    omega
  · subst i
    change 7 ≤ a 3 - a 2 at hb
    omega
  · subst i
    change 7 ≤ a 4 - a 3 at hb
    omega
  · subst i
    change 7 ≤ a 5 - a 4 at hb
    omega

def OccursSix (word : Nat → Bool) (n s : Nat) : Prop :=
  s + 6 ≤ n ∧ ∀ i : Fin 6, word (s + i.val) = altSix i

theorem gap_even_of_short_overlap {word : Nat → Bool} {n x y : Nat}
    (hx : OccursSix word n x) (hy : OccursSix word n y)
    (hxy : x ≤ y) (hg : y - x < 6) :
    (y - x) % 2 = 0 := by
  have h1 := hx.2 ⟨y - x, hg⟩
  have h2 := hy.2 ⟨0, by decide⟩
  change word (x + (y - x)) = ((y - x) % 2 == 1) at h1
  change word (y + 0) = false at h2
  rw [show x + (y - x) = y by omega] at h1
  have h := h1.symm.trans (by simpa only [Nat.add_zero] using h2)
  by_cases H : (y - x) % 2 = 1
  · simp [H] at h
  · omega

def gapSafe (x y : Nat) : Bool :=
  decide (6 ≤ y - x ∨ (y - x) % 2 = 0)

def placementsSafe (xs : List Nat) : Bool :=
  xs.all fun x => xs.all fun y => gapSafe x y

theorem no_placement20 :
    ∀ a b c : Fin 3, ∀ d e f : Fin 2,
      placementsSafe [6*a.val, 1+6*b.val, 2+6*c.val,
        3+6*d.val, 4+6*e.val, 5+6*f.val] = false := by
  decide

theorem actual_alt_six_lower (word : Nat → Bool) (n : Nat)
    (cover : ∀ r : Fin 6, ∃ s, s % 6 = r.val ∧ OccursSix word n s) : 21 ≤ n := by
  classical
  by_cases hn : 21 ≤ n
  · exact hn
  · obtain ⟨s₀, hm₀, h₀⟩ := cover ⟨0, by decide⟩
    obtain ⟨s₁, hm₁, h₁⟩ := cover ⟨1, by decide⟩
    obtain ⟨s₂, hm₂, h₂⟩ := cover ⟨2, by decide⟩
    obtain ⟨s₃, hm₃, h₃⟩ := cover ⟨3, by decide⟩
    obtain ⟨s₄, hm₄, h₄⟩ := cover ⟨4, by decide⟩
    obtain ⟨s₅, hm₅, h₅⟩ := cover ⟨5, by decide⟩
    have b₀ := h₀.1
    have b₁ := h₁.1
    have b₂ := h₂.1
    have b₃ := h₃.1
    have b₄ := h₄.1
    have b₅ := h₅.1
    change s₀ % 6 = 0 at hm₀
    change s₁ % 6 = 1 at hm₁
    change s₂ % 6 = 2 at hm₂
    change s₃ % 6 = 3 at hm₃
    change s₄ % 6 = 4 at hm₄
    change s₅ % 6 = 5 at hm₅
    have rejected := no_placement20
      ⟨s₀/6, by omega⟩ ⟨s₁/6, by omega⟩ ⟨s₂/6, by omega⟩
      ⟨s₃/6, by omega⟩ ⟨s₄/6, by omega⟩ ⟨s₅/6, by omega⟩
    change placementsSafe [6*(s₀/6), 1+6*(s₁/6), 2+6*(s₂/6),
      3+6*(s₃/6), 4+6*(s₄/6), 5+6*(s₅/6)] = false at rejected
    rw [show 6*(s₀/6) = s₀ by omega, show 1+6*(s₁/6) = s₁ by omega,
      show 2+6*(s₂/6) = s₂ by omega, show 3+6*(s₃/6) = s₃ by omega,
      show 4+6*(s₄/6) = s₄ by omega, show 5+6*(s₅/6) = s₅ by omega] at rejected
    have occurs (s : Nat) (hs : s ∈ [s₀,s₁,s₂,s₃,s₄,s₅]) : OccursSix word n s := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with H | H | H | H | H | H <;> subst s <;> assumption
    have accepted : placementsSafe [s₀,s₁,s₂,s₃,s₄,s₅] = true := by
      unfold placementsSafe
      apply List.all_eq_true.mpr
      intro x hx
      apply List.all_eq_true.mpr
      intro y hy
      unfold gapSafe
      apply decide_eq_true
      by_cases g : y - x < 6
      · right
        by_cases hxy : x ≤ y
        · exact gap_even_of_short_overlap (occurs x hx) (occurs y hy) hxy g
        · omega
      · left
        omega
    rw [accepted] at rejected
    contradiction

theorem alt_six_optimum_in_occurrence_model :
    (∃ word : Nat → Bool, ∀ r : Fin 6, ∃ s, s % 6 = r.val ∧ OccursSix word 21 s) ∧
    (∀ (word : Nat → Bool) n,
      (∀ r : Fin 6, ∃ s, s % 6 = r.val ∧ OccursSix word n s) → 21 ≤ n) := by
  constructor
  · refine ⟨fun t => twentyOne ⟨t % 21, Nat.mod_lt _ (by decide)⟩, ?_⟩
    intro r
    obtain ⟨j, hr, hn, hw⟩ := twentyOne_has_all_phases r
    exact ⟨starts j, hr, hn, hw⟩
  · intro word n h
    exact actual_alt_six_lower word n h

/-- The unique placement of six residue representatives in a word of length 21. -/
theorem unique_placement21 :
    ∀ a b c d : Fin 3, ∀ e f : Fin 2,
      placementsSafe [6*a.val, 1+6*b.val, 2+6*c.val,
        3+6*d.val, 4+6*e.val, 5+6*f.val] = true →
      a.val = 0 ∧ b.val = 2 ∧ c.val = 0 ∧ d.val = 2 ∧ e.val = 0 ∧ f.val = 1 := by
  decide

private theorem occurrence_lists_safe {word : Nat → Bool} {n : Nat} (xs : List Nat)
    (occurs : ∀ s ∈ xs, OccursSix word n s) :
    placementsSafe xs = true := by
  unfold placementsSafe
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  unfold gapSafe
  apply decide_eq_true
  by_cases g : y - x < 6
  · right
    by_cases hxy : x ≤ y
    · exact gap_even_of_short_overlap (occurs x hx) (occurs y hy) hxy g
    · omega
  · left
    omega

theorem starts_forced21 (word : Nat → Bool)
    (cover : ∀ r : Fin 6, ∃ s, s % 6 = r.val ∧ OccursSix word 21 s)
    (j : Fin 6) : OccursSix word 21 (starts j) := by
  obtain ⟨s₀, hm₀, h₀⟩ := cover ⟨0, by decide⟩
  obtain ⟨s₁, hm₁, h₁⟩ := cover ⟨1, by decide⟩
  obtain ⟨s₂, hm₂, h₂⟩ := cover ⟨2, by decide⟩
  obtain ⟨s₃, hm₃, h₃⟩ := cover ⟨3, by decide⟩
  obtain ⟨s₄, hm₄, h₄⟩ := cover ⟨4, by decide⟩
  obtain ⟨s₅, hm₅, h₅⟩ := cover ⟨5, by decide⟩
  have b₀ := h₀.1
  have b₁ := h₁.1
  have b₂ := h₂.1
  have b₃ := h₃.1
  have b₄ := h₄.1
  have b₅ := h₅.1
  change s₀ % 6 = 0 at hm₀
  change s₁ % 6 = 1 at hm₁
  change s₂ % 6 = 2 at hm₂
  change s₃ % 6 = 3 at hm₃
  change s₄ % 6 = 4 at hm₄
  change s₅ % 6 = 5 at hm₅
  have occurs (s : Nat) (hs : s ∈ [s₀,s₁,s₂,s₃,s₄,s₅]) : OccursSix word 21 s := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with H | H | H | H | H | H <;> subst s <;> assumption
  have accepted := occurrence_lists_safe [s₀,s₁,s₂,s₃,s₄,s₅] occurs
  have rigid := unique_placement21
    ⟨s₀/6, by omega⟩ ⟨s₁/6, by omega⟩ ⟨s₂/6, by omega⟩
    ⟨s₃/6, by omega⟩ ⟨s₄/6, by omega⟩ ⟨s₅/6, by omega⟩
  change placementsSafe [6*(s₀/6), 1+6*(s₁/6), 2+6*(s₂/6),
    3+6*(s₃/6), 4+6*(s₄/6), 5+6*(s₅/6)] = true →
    s₀/6 = 0 ∧ s₁/6 = 2 ∧ s₂/6 = 0 ∧ s₃/6 = 2 ∧ s₄/6 = 0 ∧ s₅/6 = 1 at rigid
  rw [show 6*(s₀/6) = s₀ by omega, show 1+6*(s₁/6) = s₁ by omega,
    show 2+6*(s₂/6) = s₂ by omega, show 3+6*(s₃/6) = s₃ by omega,
    show 4+6*(s₄/6) = s₄ by omega, show 5+6*(s₅/6) = s₅ by omega] at rigid
  obtain ⟨q₀,q₁,q₂,q₃,q₄,q₅⟩ := rigid accepted
  apply occurs
  rw [show s₀ = 0 by omega, show s₁ = 13 by omega, show s₂ = 2 by omega,
    show s₃ = 15 by omega, show s₄ = 4 by omega, show s₅ = 11 by omega]
  exact (show ∀ j : Fin 6, starts j ∈ [0,13,2,15,4,11] by decide) j

def editCenter (b : Bool) : Block 21 := fun i => if i.val = 10 then b else twentyOne i

def lift21 (word : Block 21) : Nat → Bool :=
  fun t => word ⟨t % 21, Nat.mod_lt _ (by decide)⟩

def CoversAllPhases (word : Block 21) : Prop :=
  ∀ r : Fin 6, ∃ s, s % 6 = r.val ∧ OccursSix (lift21 word) 21 s

private theorem witness_at_start (b : Bool) (j : Fin 6) :
    OccursSix (lift21 (editCenter b)) 21 (starts j) := by
  cases b with
  | false =>
    exact (show ∀ j : Fin 6, OccursSix (lift21 (editCenter false)) 21 (starts j) by decide) j
  | true =>
    exact (show ∀ j : Fin 6, OccursSix (lift21 (editCenter true)) 21 (starts j) by decide) j

theorem alt_six_exact_two (word : Block 21) :
    CoversAllPhases word ↔ word = editCenter false ∨ word = editCenter true := by
  constructor
  · intro cover
    have rigid (i : Fin 21) (hi : i.val ≠ 10) : word i = twentyOne i := by
      have fill : ∀ i : Fin 21, i.val ≠ 10 →
          ∃ j : Fin 6, ∃ t : Fin 6, starts j + t.val = i.val := by decide
      obtain ⟨j,t,ht⟩ := fill i hi
      have A := (starts_forced21 (lift21 word) cover j).2 t
      have B := (witness_at_start false j).2 t
      rw [ht] at A B
      have E : (⟨i.val % 21, Nat.mod_lt _ (by decide)⟩ : Fin 21) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.isLt)
      unfold lift21 at A B
      rw [E] at A B
      simpa [editCenter, hi] using A.trans B.symm
    have E : word = editCenter (word ⟨10, by decide⟩) := by
      funext i
      by_cases hi : i.val = 10
      · have t : i = (⟨10, by decide⟩ : Fin 21) := Fin.ext hi
        subst i
        rfl
      · simpa [editCenter, hi] using rigid i hi
    cases h : word ⟨10, by decide⟩ with
    | false => exact Or.inl (by simpa only [h] using E)
    | true => exact Or.inr (by simpa only [h] using E)
  · intro hv
    have works (b : Bool) (r : Fin 6) : ∃ s, s % 6 = r.val ∧
        OccursSix (lift21 (editCenter b)) 21 s := by
      obtain ⟨j, h, _⟩ := twentyOne_has_all_phases r
      exact ⟨starts j, h, witness_at_start b j⟩
    rcases hv with h | h <;> subst word <;> exact works _

theorem center_witnesses_distinct : editCenter false ≠ editCenter true := by
  intro h
  have H := congrFun h (⟨10, by decide⟩ : Fin 21)
  contradiction

#print axioms alt_six_exact_two
#print axioms center_witnesses_distinct

#print axioms alt_six_optimum_in_occurrence_model

#print axioms actual_alt_six_lower

#print axioms no_completion_iff_full_hole
#print axioms factor_blocked_iff_every_phase_hit
#print axioms twentyOne_has_all_phases
#print axioms alt_six_ordered_start_lower

end OneHole
