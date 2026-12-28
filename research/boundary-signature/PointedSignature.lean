/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.
-/
module
public import BoundarySignature
@[expose] public section

/-!
# Marked-zero boundary signatures

The ordinary equality signature from BoundarySignature is insufficient when
one color has a distinguished meaning. In the Erdős–Hajnal–Rado countable
partition relation (#1168), zero has a large homogeneous-set target and
positive colors have triangle targets. The exact extra datum is the zero
fiber. A single artificial shared point fixed to zero reduces its extension
problem to the existing finite signature theorem.

The finite clause interface below requires full coverage of each positive
triangle and each forbidden all-zero edge set in one of the two pieces.
It is not a cardinal-scale or cofinality construction, nor a resolution
of the unrestricted partition relation.
-/

namespace Svyable.BoundarySignature

variable {V C : Type*}

/-- Equality pattern plus the marked zero fiber. -/
def PointedSignature (z : C) (f g : V → C) : Prop :=
  SameSignature f g ∧ ∀ x, f x = z ↔ g x = z

/-- Add one shared artificial point carrying the distinguished color. -/
def anchor (z : C) (f : V → C) : Option V → C
  | none => z
  | some v => f v

/-- The ordinary signature on the extended boundary is precisely the
pointed signature on the original boundary. -/
theorem pointedSignature_iff_anchor (z : C) (f g : V → C) :
    PointedSignature z f g ↔ SameSignature (anchor z f) (anchor z g) := by
  constructor
  · intro h x y
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => simpa only [anchor, eq_comm] using h.2 y
    | some x =>
      cases y with
      | none => exact h.2 x
      | some y => exact h.1 x y
  · intro h
    exact ⟨fun x y => h (some x) (some y), fun x => h (some x) none⟩

/-- Exact extension by a zero-fixing palette permutation, using the
existing finite signature theorem once on the anchored domain. -/
theorem pointedSignature_iff_exists_perm [Finite V] (z : C) (f g : V → C) :
    PointedSignature z f g ↔
      ∃ σ : Equiv.Perm C, σ z = z ∧ ∀ x, σ (f x) = g x := by
  rw [pointedSignature_iff_anchor]
  constructor
  · intro h
    obtain ⟨σ,hσ⟩ := (sameSignature_iff_exists_perm (anchor z f) (anchor z g)).mp h
    exact ⟨σ,hσ none,fun x => hσ (some x)⟩
  · rintro ⟨σ,hz,hσ⟩
    apply (sameSignature_iff_exists_perm (anchor z f) (anchor z g)).mpr
    refine ⟨σ, ?_⟩
    intro x
    cases x with
    | none => exact hz
    | some x => exact hσ x

/-- A positive monochromatic triple is forbidden; all-zero is allowed
by this clause alone. -/
def PositiveTripleSafe (z : C) (T : Set (V × V × V)) (f : V → C) : Prop :=
  ∀ t ∈ T, f t.1 = f t.2.1 → f t.1 = f t.2.2 → f t.1 = z

/-- Every listed forbidden all-zero set must have a nonzero member. -/
def ZeroSafe (z : C) (H : Set (Set V)) (f : V → C) : Prop :=
  ∀ S ∈ H, ∃ x ∈ S, f x ≠ z

/-- The two types of clause have different interpretations. -/
def PointedSafe (z : C) (T : Set (V × V × V)) (H : Set (Set V)) (f : V → C) : Prop :=
  PositiveTripleSafe z T f ∧ ZeroSafe z H f

/-- Every all-zero exclusion must also be contained in its piece. -/
def SupportedZero (H : Set (Set V)) (A : Set V) : Prop :=
  ∀ S ∈ H, S ⊆ A

/-- Boundary compatibility includes both equality and the zero fiber. -/
def PointedAgree (z : C) (A B : Set V) (f g : V → C) : Prop :=
  PointedSignature z (fun x : (A ∩ B : Set V) => f x.val)
    (fun x : (A ∩ B : Set V) => g x.val)

/-- Exact pointed gluing for both kinds of clauses. A positive triangle or
a zero exclusion cannot be split across pieces without additional data. -/
theorem pointed_colorable_union_iff (z : C) (A B : Set V) [Finite (A ∩ B : Set V)]
    (T U : Set (V × V × V)) (H K : Set (Set V))
    (hT : Supported T A) (hU : Supported U B)
    (hH : SupportedZero H A) (hK : SupportedZero K B) :
    (∃ c : V → C, PointedSafe z (T ∪ U) (H ∪ K) c) ↔
      ∃ f g : V → C, PointedSafe z T H f ∧ PointedSafe z U K g ∧
        PointedAgree z A B f g := by
  classical
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,c,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro t ht
      exact hc.1 t (Or.inl ht)
    · intro S hS
      exact hc.2 S (Or.inl hS)
    · intro t ht
      exact hc.1 t (Or.inr ht)
    · intro S hS
      exact hc.2 S (Or.inr hS)
    · intro x y
      rfl
    · intro x
      rfl
  · rintro ⟨f,g,hf,hg,hab⟩
    obtain ⟨σ,hzero,hσ⟩ := (pointedSignature_iff_exists_perm z
      (fun x : (A ∩ B : Set V) => f x.val)
      (fun x : (A ∩ B : Set V) => g x.val)).mp hab
    let c : V → C := fun x => if x ∈ A then σ (f x) else g x
    have hleft (x : V) (hx : x ∈ A) : c x = σ (f x) := by simp [c,hx]
    have hright (x : V) (hx : x ∈ B) : c x = g x := by
      by_cases ha : x ∈ A
      · exact (hleft x ha).trans (hσ ⟨x,⟨ha,hx⟩⟩)
      · simp [c,ha]
    refine ⟨c,⟨?_,?_⟩⟩
    · intro t ht h1 h2
      rcases ht with ht|ht
      · obtain ⟨ha,hb,hc⟩ := hT t ht
        have he := hf.1 t ht
          (σ.injective ((hleft t.1 ha).symm.trans (h1.trans (hleft t.2.1 hb))))
          (σ.injective ((hleft t.1 ha).symm.trans (h2.trans (hleft t.2.2 hc))))
        exact (hleft t.1 ha).trans ((congrArg σ he).trans hzero)
      · obtain ⟨ha,hb,hc⟩ := hU t ht
        exact (hright t.1 ha).trans (hg.1 t ht
          ((hright t.1 ha).symm.trans (h1.trans (hright t.2.1 hb)))
          ((hright t.1 ha).symm.trans (h2.trans (hright t.2.2 hc))))
    · intro S hS
      rcases hS with hS|hS
      · obtain ⟨x,hx,hne⟩ := hf.2 S hS
        refine ⟨x,hx,fun e => hne (σ.injective ?_)⟩
        exact (hleft x (hH S hS hx)).symm.trans (e.trans hzero.symm)
      · obtain ⟨x,hx,hne⟩ := hg.2 S hS
        exact ⟨x,hx,fun e => hne ((hright x (hK S hS hx)).symm.trans e)⟩

/-- Smallest missing invariant: ordinary singleton signatures agree but
no permutation can send zero to one while fixing zero. -/
theorem singleton_zero_falsifier :
    SameSignature (fun _ : Unit => (0 : ℕ)) (fun _ : Unit => (1 : ℕ)) ∧
      ¬ PointedSignature 0 (fun _ : Unit => (0 : ℕ)) (fun _ : Unit => (1 : ℕ)) := by
  refine ⟨fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
  intro h
  exact Nat.one_ne_zero ((h.2 ()).mp rfl)

section RamseyCarrier

variable {W : Type*}

/-- Actual pair variables of a triangle on distinct original vertices. -/
def triangleClauses : Set (Sym2 W × Sym2 W × Sym2 W) :=
  {t | ∃ x y z : W, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    t = (s(x,y),s(x,z),s(y,z))}

/-- Edge variables of an all-zero homogeneous-set exclusion. -/
def zeroClauses (D : Set (Set W)) : Set (Set (Sym2 W)) :=
  {S | ∃ A ∈ D, S = {e | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ e = s(x,y)}}

/-- The negative finite-carrier version of the exact pair partition
predicate: excluded zero sets are supplied explicitly. With finite W this is
the finite case of the #1168 color semantics, not its infinitary conclusion. -/
def RamseyAvoids (D : Set (Set W)) (c : Sym2 W → ℕ) : Prop :=
  ¬ ((∃ A ∈ D, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c s(x,y) = 0) ∨
    (∃ (n : ℕ) (x y z : W), x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      c s(x,y) = n+1 ∧ c s(x,z) = n+1 ∧ c s(y,z) = n+1))

/-- Clause representation is exactly the positive-triangle and zero-target
semantics, using the native unordered pair carrier. -/
theorem pointedSafe_iff_ramseyAvoids (D : Set (Set W)) (c : Sym2 W → ℕ) :
    PointedSafe 0 triangleClauses (zeroClauses D) c ↔ RamseyAvoids D c := by
  classical
  constructor
  · intro h
    rintro (⟨A,hA,hmono⟩ | ⟨n,x,y,z,hxy,hxz,hyz,h1,h2,h3⟩)
    · let S : Set (Sym2 W) := {e | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ e = s(x,y)}
      obtain ⟨e,he,hne⟩ := h.2 S ⟨A,hA,rfl⟩
      obtain ⟨x,hx,y,hy,hxy,rfl⟩ := he
      exact hne (hmono x hx y hy hxy)
    · have h0 := h.1 (s(x,y),s(x,z),s(y,z)) ⟨x,y,z,hxy,hxz,hyz,rfl⟩
        (h1.trans h2.symm) (h1.trans h3.symm)
      exact Nat.succ_ne_zero n (h1.symm.trans h0)
  · intro h
    refine ⟨?_,?_⟩
    · intro t ht h1 h2
      obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := ht
      change c s(x,y) = 0
      cases he : c s(x,y) with
      | zero => rfl
      | succ n =>
        exact (h (Or.inr ⟨n,x,y,z,hxy,hxz,hyz,he,h1.symm.trans he,h2.symm.trans he⟩)).elim
    · intro S hS
      obtain ⟨A,hA,rfl⟩ := hS
      by_contra hn
      apply h
      left
      refine ⟨A,hA,?_⟩
      intro x hx y hy hxy
      by_contra hne
      exact hn ⟨s(x,y),⟨x,hx,y,hy,hxy,rfl⟩,hne⟩

/-- Actual #1168 finite clause consumer. Every triangle and all-zero target
must be wholly assigned to a piece, with an exactly pointed finite
separator. No cardinal-scale exhaustion is inferred from this theorem. -/
theorem ramsey_glue_iff (D : Set (Set W)) (A B : Set (Sym2 W))
    [Finite (A ∩ B : Set (Sym2 W))]
    (T U : Set (Sym2 W × Sym2 W × Sym2 W)) (H K : Set (Set (Sym2 W)))
    (hTU : T ∪ U = triangleClauses) (hHK : H ∪ K = zeroClauses D)
    (hT : Supported T A) (hU : Supported U B)
    (hH : SupportedZero H A) (hK : SupportedZero K B) :
    (∃ c : Sym2 W → ℕ, RamseyAvoids D c) ↔
      ∃ f g : Sym2 W → ℕ, PointedSafe 0 T H f ∧ PointedSafe 0 U K g ∧
        PointedAgree 0 A B f g := by
  simp only [← pointedSafe_iff_ramseyAvoids, ← hTU, ← hHK]
  exact pointed_colorable_union_iff 0 A B T U H K hT hU hH hK

/-- At an actual three-vertex triangle, all-zero satisfies the positive
triangle clause, but swapping zero and one destroys it. -/
theorem zero_triangle_falsifier :
    PositiveTripleSafe 0 (triangleClauses : Set (Sym2 (Fin 3) × Sym2 (Fin 3) × Sym2 (Fin 3)))
      (fun _ => (0 : ℕ)) ∧
    ¬ PositiveTripleSafe 0 (triangleClauses : Set (Sym2 (Fin 3) × Sym2 (Fin 3) × Sym2 (Fin 3)))
      (fun _ => (1 : ℕ)) := by
  refine ⟨fun _ _ _ _ => rfl, ?_⟩
  intro h
  have he := h (s((0:Fin 3),1),s(0,2),s(1,2))
    ⟨0,1,2,by decide,by decide,by decide,rfl⟩ rfl rfl
  exact Nat.one_ne_zero he

end RamseyCarrier

#print axioms pointedSignature_iff_anchor
#print axioms pointedSignature_iff_exists_perm
#print axioms pointed_colorable_union_iff
#print axioms singleton_zero_falsifier
#print axioms pointedSafe_iff_ramseyAvoids
#print axioms ramsey_glue_iff
#print axioms zero_triangle_falsifier

end Svyable.BoundarySignature
