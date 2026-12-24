/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.
-/
module
public import Mathlib
@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Svyable.BoundarySignature

variable {V C : Type*}

/-- The boundary data invariant under renaming the palette. -/
def SameSignature (f g : V → C) : Prop :=
  ∀ x y, f x = f y ↔ g x = g y

/-- The equality pattern is a complete invariant of finite boundary assignments.
The palette itself need not be finite. -/
theorem sameSignature_iff_exists_perm [Finite V] (f g : V → C) :
    SameSignature f g ↔ ∃ σ : Equiv.Perm C, ∀ x, σ (f x) = g x := by
  classical
  constructor
  · intro h
    haveI : Finite (Set.range f) :=
      Finite.of_surjective _ (Set.codRestrict_range_surjective f)
    let rep (x : Set.range f) : V := Classical.choose x.property
    have hrep (x : Set.range f) : f (rep x) = x.val :=
      Classical.choose_spec x.property
    let g' (x : Set.range f) : C := g (rep x)
    have hg' : Function.Injective g' := by
      intro x y heq
      apply Subtype.ext
      exact (hrep x).symm.trans (((h (rep x) (rep y)).mpr heq).trans (hrep y))
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
      (fun x : Set.range f => (x : C)) g' Subtype.val_injective hg'
    refine ⟨σ, ?_⟩
    intro x
    let a : Set.range f := ⟨f x, ⟨x, rfl⟩⟩
    have he : f (rep a) = f x := hrep a
    calc
      σ (f x) = g (rep a) := hσ a
      _ = g x := (h (rep a) x).mp he
  · rintro ⟨σ, hσ⟩ x y
    constructor
    · intro h
      rw [← hσ x, ← hσ y, h]
    · intro h
      apply σ.injective
      rw [hσ x, hσ y, h]

/-- A triple constraint forbids all three entries having the same colour. -/
def TripleSafe (T : Set (V × V × V)) (f : V → C) : Prop :=
  ∀ t ∈ T, ¬ (f t.1 = f t.2.1 ∧ f t.1 = f t.2.2)

/-- Every constraint of a piece is supported entirely on that piece. -/
def Supported (T : Set (V × V × V)) (A : Set V) : Prop :=
  ∀ t ∈ T, t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A

def AgreeOnBoundary (A B : Set V) (f g : V → C) : Prop :=
  SameSignature (fun x : (A ∩ B : Set V) => f x.val)
    (fun x : (A ∩ B : Set V) => g x.val)

/-- Exact gluing: common feasible signatures, not merely local feasible palettes.
Each triple must belong to a side and be supported on that side. -/
theorem colorable_union_iff (A B : Set V) [Finite (A ∩ B : Set V)]
    (T U : Set (V × V × V)) (hT : Supported T A) (hU : Supported U B) :
    (∃ c : V → C, TripleSafe (T ∪ U) c) ↔
      ∃ f g : V → C, TripleSafe T f ∧ TripleSafe U g ∧ AgreeOnBoundary A B f g := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, c, ?_, ?_, ?_⟩
    · intro t ht
      exact hc t (Or.inl ht)
    · intro t ht
      exact hc t (Or.inr ht)
    · intro x y
      exact Iff.rfl
  · rintro ⟨f, g, hf, hg, hab⟩
    obtain ⟨σ, hσ⟩ := (sameSignature_iff_exists_perm
      (fun x : (A ∩ B : Set V) => f x.val)
      (fun x : (A ∩ B : Set V) => g x.val)).mp hab
    let c : V → C := fun x => if x ∈ A then σ (f x) else g x
    have hleft (x : V) (hx : x ∈ A) : c x = σ (f x) := by
      simp [c, hx]
    have hright (x : V) (hx : x ∈ B) : c x = g x := by
      by_cases ha : x ∈ A
      · exact (hleft x ha).trans (hσ ⟨x, ⟨ha, hx⟩⟩)
      · simp [c, ha]
    refine ⟨c, ?_⟩
    intro t ht hbad
    rcases ht with ht | ht
    · obtain ⟨h1, h2, h3⟩ := hT t ht
      exact hf t ht ⟨σ.injective ((hleft t.1 h1).symm.trans
        (hbad.1.trans (hleft t.2.1 h2))),
        σ.injective ((hleft t.1 h1).symm.trans
        (hbad.2.trans (hleft t.2.2 h3)))⟩
    · obtain ⟨h1, h2, h3⟩ := hU t ht
      exact hg t ht ⟨(hright t.1 h1).symm.trans (hbad.1.trans (hright t.2.1 h2)),
        (hright t.1 h1).symm.trans (hbad.2.trans (hright t.2.2 h3))⟩

/-- A boundary of at most one point makes signature agreement automatic. -/
theorem glue_subsingleton (A B : Set V) [Finite (A ∩ B : Set V)]
    [Subsingleton (A ∩ B : Set V)]
    (T U : Set (V × V × V)) (hT : Supported T A) (hU : Supported U B)
    (f g : V → C) (hf : TripleSafe T f) (hg : TripleSafe U g) :
    ∃ c : V → C, TripleSafe (T ∪ U) c := by
  apply (colorable_union_iff A B T U hT hU).mpr
  refine ⟨f, g, hf, hg, ?_⟩
  intro x y
  have h : x = y := Subsingleton.elim _ _
  subst y
  simp

/-- Dropping the two-point signature condition is not valid. -/
theorem two_point_signature_falsifier :
    ¬ SameSignature (fun _ : Bool => false) (fun x : Bool => x) := by
  intro h
  have h' : false = true := (h false true).mp rfl
  cases h'

theorem two_point_no_permutation :
    ¬ ∃ σ : Equiv.Perm Bool, ∀ x : Bool, σ false = x := by
  intro h
  exact two_point_signature_falsifier
    ((sameSignature_iff_exists_perm (fun _ : Bool => false) (fun x : Bool => x)).mpr h)

#print axioms sameSignature_iff_exists_perm
#print axioms colorable_union_iff
#print axioms glue_subsingleton
#print axioms two_point_signature_falsifier
#print axioms two_point_no_permutation

end Svyable.BoundarySignature
