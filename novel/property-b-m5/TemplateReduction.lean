namespace ProofAtlas500.PropertyB.Template

/-!
# Template reduction and 50-edge wall for Property B, m(5)

Pure core Lean 4 (no Mathlib) formalization of the paper argument in
`novel/property-b-m5/README.md` (PR #235):

Given a core vertex type `α` and five families `S : Fin 5 → List (List α)`,
the Abbott–Hanson template hypergraph `H` consists of:
- the 16-edge U–V block `parity` on `Fin 10`, and
- the edges `{u i, v i} ∪ T` for each `i : Fin 5` and `T ∈ S i`.

1. `template_not_twoColorable_iff`: Given the exact U–V block rule
   (`forcesMono_iff` from `PropertyB5.lean`), `H` is not 2-colourable if and
   only if for every core colouring `χ : α → Bool`, either all five `S i`
   contain a red triple, all five contain a blue triple, or at least four
   contain both a red and a blue triple.
2. `exists_family_le_six`: Any five families with total size `≤ 34` (the
   budget to beat 50 edges together with the 16-edge U–V block) contain a
   family of size `≤ 6`.
3. `template_50_wall`: If `H` has at most 50 edges (`∑ |S i| ≤ 34`) and is not
   2-colourable, then some `S i` has `≤ 6` triples and every proper 2-colouring
   of `S i` forces all four other families `j ≠ i` to contain both a red and
   a blue triple.

Note: This file is standalone (does not import the 3-minute `m5_le_51` kernel
check) and takes `PropertyB5.lean`'s `forcesMono_iff` hypothesis explicitly so
it compiles in under a second.
-/

/-- A hyperedge is monochromatic under `f`. -/
def IsMono {n : Nat} (f : Fin n → Bool) (e : List (Fin n)) : Prop :=
  ∃ b : Bool, ∀ x ∈ e, f x = b

/-- A core edge `T` is monochromatic of colour `c` under `χ`. -/
def IsCoreMono {α : Type} (c : Bool) (χ : α → Bool) (T : List α) : Prop :=
  ∀ x ∈ T, χ x = c

/-- Family `S` contains a red (true) monochromatic edge under `χ`. -/
def HasRed {α : Type} (χ : α → Bool) (S : List (List α)) : Prop :=
  ∃ T ∈ S, IsCoreMono true χ T

/-- Family `S` contains a blue (false) monochromatic edge under `χ`. -/
def HasBlue {α : Type} (χ : α → Bool) (S : List (List α)) : Prop :=
  ∃ T ∈ S, IsCoreMono false χ T

/-- A colouring `f` of the U–V block respects pair-wise predicates `R`, `B`. -/
def AllowedPred (u v : Fin 5 → Fin 10) (R B : Fin 5 → Prop) (f : Fin 10 → Bool) : Prop :=
  ∀ i : Fin 5,
    (R i → ¬ (f (u i) = true ∧ f (v i) = true)) ∧
    (B i → ¬ (f (u i) = false ∧ f (v i) = false))

/-- The three forcing shapes stated on `Fin 5 → Prop` predicates. -/
def ShapePred (R B : Fin 5 → Prop) : Prop :=
  (∀ i : Fin 5, R i) ∨
  (∀ i : Fin 5, B i) ∨
  ∃ k : Fin 5, ∀ i : Fin 5, i ≠ k → R i ∧ B i

/-- Bitmask encoding of a `Fin 5 → Prop` predicate as a `Nat`. -/
noncomputable def maskOfPred (P : Fin 5 → Prop) : Nat :=
  open Classical in
  (if P 0 then 1 else 0) +
  (if P 1 then 2 else 0) +
  (if P 2 then 4 else 0) +
  (if P 3 then 8 else 0) +
  (if P 4 then 16 else 0)

theorem testBit_maskOfPred (P : Fin 5 → Prop) (i : Fin 5) :
    (maskOfPred P).testBit i.val = true ↔ P i := by
  classical
  unfold maskOfPred
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    match i with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
    | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
    | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | ⟨4, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
    by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2 <;>
    by_cases h3 : P 3 <;> by_cases h4 : P 4 <;>
    simp [h0, h1, h2, h3, h4] <;> decide

/-- Exact template 2-colourability predicate for core families `S : Fin 5 → List (List α)`. -/
def TemplateColorable {α : Type}
    (parity : List (List (Fin 10))) (u v : Fin 5 → Fin 10)
    (S : Fin 5 → List (List α)) : Prop :=
  ∃ (χ : α → Bool) (f : Fin 10 → Bool),
    (∀ e ∈ parity, ¬ IsMono f e) ∧
    (∀ i : Fin 5, ∀ T ∈ S i,
      ¬ (f (u i) = true ∧ f (v i) = true ∧ IsCoreMono true χ T) ∧
      ¬ (f (u i) = false ∧ f (v i) = false ∧ IsCoreMono false χ T))

/-- **Template reduction theorem.**
Given the U–V block characterization (`hblock`, proved unconditionally as
`ProofAtlas500.PropertyB.forcesMono_iff` in `PropertyB5.lean`), the template
hypergraph is not 2-colourable if and only if every core colouring `χ` yields
one of the three forcing shapes. -/
theorem template_not_twoColorable_iff {α : Type}
    (parity : List (List (Fin 10))) (u v : Fin 5 → Fin 10)
    (hblock : ∀ r b : Nat,
      (∀ f : Fin 10 → Bool,
        AllowedPred u v (fun i => r.testBit i.val = true) (fun i => b.testBit i.val = true) f →
        ∃ e ∈ parity, IsMono f e) ↔
      ShapePred (fun i => r.testBit i.val = true) (fun i => b.testBit i.val = true))
    (S : Fin 5 → List (List α)) :
    ¬ TemplateColorable parity u v S ↔
      ∀ χ : α → Bool, ShapePred (fun i => HasRed χ (S i)) (fun i => HasBlue χ (S i)) := by
  have hallow_iff (χ : α → Bool) (f : Fin 10 → Bool) :
      AllowedPred u v (fun i => HasRed χ (S i)) (fun i => HasBlue χ (S i)) f ↔
      (∀ i : Fin 5, ∀ T ∈ S i,
        ¬ (f (u i) = true ∧ f (v i) = true ∧ IsCoreMono true χ T) ∧
        ¬ (f (u i) = false ∧ f (v i) = false ∧ IsCoreMono false χ T)) := by
    constructor
    · intro ha i T hT
      constructor
      · rintro ⟨hu, hv, hTred⟩
        exact (ha i).1 ⟨T, hT, hTred⟩ ⟨hu, hv⟩
      · rintro ⟨hu, hv, hTblue⟩
        exact (ha i).2 ⟨T, hT, hTblue⟩ ⟨hu, hv⟩
    · intro hT i
      constructor
      · rintro ⟨T, hmem, hred⟩ ⟨hu, hv⟩
        exact (hT i T hmem).1 ⟨hu, hv, hred⟩
      · rintro ⟨T, hmem, hblue⟩ ⟨hu, hv⟩
        exact (hT i T hmem).2 ⟨hu, hv, hblue⟩
  have hmask_equiv (χ : α → Bool) :
      ShapePred (fun i => (maskOfPred (fun j => HasRed χ (S j))).testBit i.val = true)
                (fun i => (maskOfPred (fun j => HasBlue χ (S j))).testBit i.val = true) ↔
      ShapePred (fun i => HasRed χ (S i)) (fun i => HasBlue χ (S i)) := by
    unfold ShapePred
    have hr := testBit_maskOfPred (fun j => HasRed χ (S j))
    have hb := testBit_maskOfPred (fun j => HasBlue χ (S j))
    constructor
    · rintro (h | h | ⟨k, hk⟩)
      · exact Or.inl fun i => (hr i).mp (h i)
      · exact Or.inr (Or.inl fun i => (hb i).mp (h i))
      · exact Or.inr (Or.inr ⟨k, fun i hi => ⟨(hr i).mp (hk i hi).1, (hb i).mp (hk i hi).2⟩⟩)
    · rintro (h | h | ⟨k, hk⟩)
      · exact Or.inl fun i => (hr i).mpr (h i)
      · exact Or.inr (Or.inl fun i => (hb i).mpr (h i))
      · exact Or.inr (Or.inr ⟨k, fun i hi => ⟨(hr i).mpr (hk i hi).1, (hb i).mpr (hk i hi).2⟩⟩)
  constructor
  · intro hnot χ
    refine (hmask_equiv χ).mp ((hblock _ _).mp ?_)
    intro f hf
    apply Classical.byContradiction
    intro hno
    apply hnot
    have hno' : ∀ e ∈ parity, ¬ IsMono f e := fun e he hm => hno ⟨e, he, hm⟩
    have hf' : AllowedPred u v (fun i => HasRed χ (S i)) (fun i => HasBlue χ (S i)) f := by
      intro i
      constructor
      · intro hri
        exact (hf i).1 ((testBit_maskOfPred _ i).mpr hri)
      · intro hbi
        exact (hf i).2 ((testBit_maskOfPred _ i).mpr hbi)
    exact ⟨χ, f, hno', (hallow_iff χ f).mp hf'⟩
  · intro hshape ⟨χ, f, hno, hT⟩
    have hmask : ShapePred
        (fun i => (maskOfPred (fun j => HasRed χ (S j))).testBit i.val = true)
        (fun i => (maskOfPred (fun j => HasBlue χ (S j))).testBit i.val = true) :=
      (hmask_equiv χ).mpr (hshape χ)
    have hf' : AllowedPred u v
        (fun i => (maskOfPred (fun j => HasRed χ (S j))).testBit i.val = true)
        (fun i => (maskOfPred (fun j => HasBlue χ (S j))).testBit i.val = true) f := by
      have ha := (hallow_iff χ f).mpr hT
      intro i
      constructor
      · intro hri
        exact (ha i).1 ((testBit_maskOfPred _ i).mp hri)
      · intro hbi
        exact (ha i).2 ((testBit_maskOfPred _ i).mp hbi)
    obtain ⟨e, he, hm⟩ := (hblock _ _).mpr hmask f hf'
    exact hno e he hm

/-- Total edge count across the five core families. -/
def totalSize {α : Type} (S : Fin 5 → List (List α)) : Nat :=
  (S 0).length + (S 1).length + (S 2).length + (S 3).length + (S 4).length

/-- Pigeonhole: to reach `≤ 50` edges (`16 + totalSize S ≤ 50`), at least one
core family has at most 6 triples. -/
theorem exists_family_le_six {α : Type} (S : Fin 5 → List (List α))
    (hbudget : totalSize S ≤ 34) :
    ∃ i : Fin 5, (S i).length ≤ 6 := by
  unfold totalSize at hbudget
  by_cases h0 : (S 0).length ≤ 6
  · exact ⟨0, h0⟩
  · by_cases h1 : (S 1).length ≤ 6
    · exact ⟨1, h1⟩
    · by_cases h2 : (S 2).length ≤ 6
      · exact ⟨2, h2⟩
      · by_cases h3 : (S 3).length ≤ 6
        · exact ⟨3, h3⟩
        · exact ⟨4, by omega⟩

/-- **The exact 50-edge wall.** If a template hypergraph has total size `≤ 50`
(`totalSize S ≤ 34`) and is not 2-colourable, then some family `S i` has at most
6 triples and *every* proper 2-colouring `χ` of `S i` forces all four other
families `j ≠ i` to contain both a red triple and a blue triple. -/
theorem template_50_wall {α : Type}
    (parity : List (List (Fin 10))) (u v : Fin 5 → Fin 10)
    (hblock : ∀ r b : Nat,
      (∀ f : Fin 10 → Bool,
        AllowedPred u v (fun i => r.testBit i.val = true) (fun i => b.testBit i.val = true) f →
        ∃ e ∈ parity, IsMono f e) ↔
      ShapePred (fun i => r.testBit i.val = true) (fun i => b.testBit i.val = true))
    (S : Fin 5 → List (List α))
    (hbudget : totalSize S ≤ 34)
    (hnc : ¬ TemplateColorable parity u v S) :
    ∃ i : Fin 5, (S i).length ≤ 6 ∧
      ∀ χ : α → Bool,
        ¬ HasRed χ (S i) → ¬ HasBlue χ (S i) →
        ∀ j : Fin 5, j ≠ i → HasRed χ (S j) ∧ HasBlue χ (S j) := by
  have hshape := (template_not_twoColorable_iff parity u v hblock S).mp hnc
  obtain ⟨i, hi⟩ := exists_family_le_six S hbudget
  refine ⟨i, hi, ?_⟩
  intro χ hnoR hnoB j hji
  rcases hshape χ with hR | hB | ⟨k, hk⟩
  · exact absurd (hR i) hnoR
  · exact absurd (hB i) hnoB
  · have hik : k = i := by
      apply Classical.byContradiction
      intro hne
      exact hnoR (hk i (fun h => hne h.symm)).1
    subst hik
    exact hk j hji

#print axioms testBit_maskOfPred
#print axioms template_not_twoColorable_iff
#print axioms exists_family_le_six
#print axioms template_50_wall

end ProofAtlas500.PropertyB.Template
