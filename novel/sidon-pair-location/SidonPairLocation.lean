/-
  Sidon pair-location ownership (core-only Lean 4.36, no Mathlib).

  Mechanism, and only the mechanism:
  every unordered pair of a Sidon list *owns* its sum location exclusively,
  and every strict (two distinct positions) pair owns its signed-difference
  location exclusively.  The two ownership ledgers are therefore duplicate-free
  lists of exact sizes k(k+1)/2 and k(k-1)/2, totalling exactly k^2 owned
  locations.  Ownership is also complete: duplicate-free sum locations
  (for a duplicate-free list) are equivalent to being Sidon, which gives a
  decidable checker.  Translating the set shifts every sum location by twice
  the shift and leaves every difference location fixed.

  No epsilon, no coefficient, and no bound improvement is claimed anywhere
  in this file.  The underlying Sidon facts are classical; the contribution
  here is the ownership-ledger formulation and its exact formalization.
-/

namespace SidonPairLocation

/-- A list of naturals is Sidon when equal pair sums come only from the
    same unordered pair. -/
def IsSidon (A : List Nat) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Unordered pairs by position, diagonal included: head paired with
    everything from itself onward, then recurse on the tail. -/
def pairsWithRep : List Nat → List (Nat × Nat)
  | [] => []
  | a :: xs => (a :: xs).map (fun b => (a, b)) ++ pairsWithRep xs

/-- Strict pairs by position (two distinct positions), in list order. -/
def strictPairs : List Nat → List (Nat × Nat)
  | [] => []
  | a :: xs => xs.map (fun b => (a, b)) ++ strictPairs xs

/-- The sum-location ledger: one location per unordered pair. -/
def sumLocs (A : List Nat) : List Nat :=
  (pairsWithRep A).map (fun p => p.1 + p.2)

/-- The difference-location ledger: one signed location per strict pair. -/
def diffLocs (A : List Nat) : List Int :=
  (strictPairs A).map (fun p => (p.2 : Int) - (p.1 : Int))

/-! ### Generic list helpers (core only) -/

theorem nodup_append {α : Type} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hd : ∀ x ∈ l₁, x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a l₁ ih =>
    rw [List.nodup_cons] at h₁
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih h₁.2 (fun x hx => hd x (List.mem_cons_of_mem a hx))⟩
    simp only [List.mem_append, not_or]
    exact ⟨h₁.1, hd a (List.mem_cons_self)⟩

theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (hl : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨y, hy, hfy⟩ := hmem
      have : a = y :=
        hinj a (List.mem_cons_self) y (List.mem_cons_of_mem a hy) hfy.symm
      exact hl.1 (this ▸ hy)
    · exact ih (fun x hx y hy h => hinj x (List.mem_cons_of_mem a hx)
        y (List.mem_cons_of_mem a hy) h) hl.2

theorem nodup_map_inj_on {α β : Type} {f : α → β} {l : List α}
    (hl : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l)
    (h : f x = f y) : x = y := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    cases List.mem_cons.mp hx with
    | inl hxa =>
      cases List.mem_cons.mp hy with
      | inl hyb => rw [hxa, hyb]
      | inr hyb =>
        exfalso
        apply hl.1
        rw [List.mem_map]
        exact ⟨y, hyb, by rw [← h, hxa]⟩
    | inr hxa =>
      cases List.mem_cons.mp hy with
      | inl hyb =>
        exfalso
        apply hl.1
        rw [List.mem_map]
        exact ⟨x, hxa, by rw [h, hyb]⟩
      | inr hyb => exact ih hl.2 hxa hyb

/-! ### Membership in the pair ledgers -/

theorem mem_pairsWithRep {A : List Nat} {p : Nat × Nat}
    (hp : p ∈ pairsWithRep A) : p.1 ∈ A ∧ p.2 ∈ A := by
  induction A with
  | nil => cases hp
  | cons a xs ih =>
    simp only [pairsWithRep, List.mem_append, List.mem_map] at hp
    cases hp with
    | inl hp =>
      obtain ⟨b, hb, rfl⟩ := hp
      exact ⟨List.mem_cons_self, hb⟩
    | inr hp =>
      obtain ⟨h1, h2⟩ := ih hp
      exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩

theorem mem_strictPairs {A : List Nat} {p : Nat × Nat}
    (hp : p ∈ strictPairs A) : p.1 ∈ A ∧ p.2 ∈ A := by
  induction A with
  | nil => cases hp
  | cons a xs ih =>
    simp only [strictPairs, List.mem_append, List.mem_map] at hp
    cases hp with
    | inl hp =>
      obtain ⟨b, hb, rfl⟩ := hp
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem a hb⟩
    | inr hp =>
      obtain ⟨h1, h2⟩ := ih hp
      exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩

/-- Every value pair occurs in the ledger in one of its two orientations. -/
theorem pair_mem_or_swap {A : List Nat} {a b : Nat}
    (ha : a ∈ A) (hb : b ∈ A) :
    (a, b) ∈ pairsWithRep A ∨ (b, a) ∈ pairsWithRep A := by
  induction A with
  | nil => cases ha
  | cons x xs ih =>
    cases List.mem_cons.mp ha with
    | inl hax =>
      left
      simp only [pairsWithRep, List.mem_append, List.mem_map]
      exact Or.inl ⟨b, hb, by rw [hax]⟩
    | inr hax =>
      cases List.mem_cons.mp hb with
      | inl hbx =>
        right
        simp only [pairsWithRep, List.mem_append, List.mem_map]
        exact Or.inl ⟨a, List.mem_cons_of_mem x hax, by rw [hbx]⟩
      | inr hbx =>
        cases ih hax hbx with
        | inl h =>
          left
          simp only [pairsWithRep, List.mem_append]
          exact Or.inr h
        | inr h =>
          right
          simp only [pairsWithRep, List.mem_append]
          exact Or.inr h

/-! ### Exact ledger sizes -/

theorem two_mul_pairsWithRep_length (A : List Nat) :
    2 * (pairsWithRep A).length = A.length * (A.length + 1) := by
  induction A with
  | nil => rfl
  | cons a xs ih =>
    simp only [pairsWithRep, List.length_append, List.length_map,
      List.length_cons]
    grind

theorem pairsWithRep_length_eq_strict_add (A : List Nat) :
    (pairsWithRep A).length = (strictPairs A).length + A.length := by
  induction A with
  | nil => rfl
  | cons a xs ih =>
    simp only [pairsWithRep, strictPairs, List.length_append,
      List.length_map, List.length_cons]
    omega

/-- The two ledgers together own exactly `k^2` locations. -/
theorem ledger_total (A : List Nat) :
    (sumLocs A).length + (diffLocs A).length = A.length * A.length := by
  have h1 := two_mul_pairsWithRep_length A
  have h2 := pairsWithRep_length_eq_strict_add A
  have hk : A.length * (A.length + 1) = A.length * A.length + A.length := by
    grind
  simp only [sumLocs, diffLocs, List.length_map]
  omega

/-! ### Ownership: a location has at most one owner -/

/-- Sum-location ownership, ordered form: two ordered pairs
    (`a ≤ b`, `c ≤ d`) at the same sum location are the same pair. -/
theorem sum_owner_unique {A : List Nat} (hA : IsSidon A)
    {a b c d : Nat} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≤ b) (hcd : c ≤ d) (h : a + b = c + d) :
    a = c ∧ b = d := by
  cases hA a ha b hb c hc d hd h with
  | inl h => exact h
  | inr h => omega

/-- Difference-location ownership: two strict ordered pairs (`a < b`,
    `c < d`) at the same signed-difference location are the same pair.
    Derived from sum ownership applied to the cross pairs. -/
theorem diff_owner_unique {A : List Nat} (hA : IsSidon A)
    {a b c d : Nat} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a < b) (_hcd : c < d)
    (h : (b : Int) - (a : Int) = (d : Int) - (c : Int)) :
    a = c ∧ b = d := by
  have hsum : b + c = d + a := by omega
  cases hA b hb c hc d hd a ha hsum with
  | inl h => exact ⟨h.2.symm, h.1⟩
  | inr h => omega

/-- A pair is located by its two coordinates: sum location plus
    difference location determine an ordered pair outright,
    with no Sidon hypothesis needed. -/
theorem pair_located_by_sum_and_diff {a b c d : Nat}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hsum : a + b = c + d) (hdiff : b - a = d - c) :
    a = c ∧ b = d := by
  omega

/-! ### The ledgers are duplicate-free for a Sidon list -/

theorem isSidon_of_subset {A B : List Nat}
    (hsub : ∀ x ∈ B, x ∈ A) (hA : IsSidon A) : IsSidon B :=
  fun a ha b hb c hc d hd h =>
    hA a (hsub a ha) b (hsub b hb) c (hsub c hc) d (hsub d hd) h

/-- Sum ledger ownership: no sum location is owned twice. -/
theorem sumLocs_nodup {A : List Nat} (hnd : A.Nodup) (hA : IsSidon A) :
    (sumLocs A).Nodup := by
  induction A with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    have hxs : IsSidon xs :=
      isSidon_of_subset (fun x hx => List.mem_cons_of_mem a hx) hA
    have hsplit : sumLocs (a :: xs)
        = (a :: xs).map (fun b => a + b) ++ sumLocs xs := by
      simp [sumLocs, pairsWithRep, List.map_append, List.map_map,
        Function.comp_def]
    rw [hsplit]
    apply nodup_append
    · exact nodup_map_inj (fun x _ y _ h => by omega)
        (List.nodup_cons.mpr hnd)
    · exact ih hnd.2 hxs
    · intro s hs htail
      rw [List.mem_map] at hs
      obtain ⟨x, hx, rfl⟩ := hs
      simp only [sumLocs, List.mem_map] at htail
      obtain ⟨p, hp, hpsum⟩ := htail
      obtain ⟨hp1, hp2⟩ := mem_pairsWithRep hp
      have hsum : a + x = p.1 + p.2 := hpsum.symm
      cases hA a (List.mem_cons_self) x hx p.1
          (List.mem_cons_of_mem a hp1) p.2 (List.mem_cons_of_mem a hp2)
          hsum with
      | inl h => exact hnd.1 (h.1 ▸ hp1)
      | inr h => exact hnd.1 (h.1 ▸ hp2)

/-- Difference ledger ownership: no signed-difference location is
    owned twice.  The head's locations cannot collide with the tail's:
    either collision orientation would put the head inside the tail. -/
theorem diffLocs_nodup {A : List Nat} (hnd : A.Nodup) (hA : IsSidon A) :
    (diffLocs A).Nodup := by
  induction A with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    have hxs : IsSidon xs :=
      isSidon_of_subset (fun x hx => List.mem_cons_of_mem a hx) hA
    have hsplit : diffLocs (a :: xs)
        = xs.map (fun b : Nat => (b : Int) - (a : Int)) ++ diffLocs xs := by
      simp [diffLocs, strictPairs, List.map_append, List.map_map,
        Function.comp_def]
    rw [hsplit]
    apply nodup_append
    · exact nodup_map_inj (fun x _ y _ h => by omega) hnd.2
    · exact ih hnd.2 hxs
    · intro s hs htail
      rw [List.mem_map] at hs
      obtain ⟨x, hx, rfl⟩ := hs
      simp only [diffLocs, List.mem_map] at htail
      obtain ⟨p, hp, hpdiff⟩ := htail
      obtain ⟨hp1, hp2⟩ := mem_strictPairs hp
      have hsum : x + p.1 = p.2 + a := by omega
      cases hA x (List.mem_cons_of_mem a hx) p.1 (List.mem_cons_of_mem a hp1)
          p.2 (List.mem_cons_of_mem a hp2) a (List.mem_cons_self)
          hsum with
      | inl h => exact hnd.1 (h.2 ▸ hp1)
      | inr h => exact hnd.1 (h.1 ▸ hx)

/-! ### Ownership is complete: the checker equivalence -/

/-- For a duplicate-free list, being Sidon is exactly owning every
    sum location at most once. -/
theorem isSidon_iff_sumLocs_nodup {A : List Nat} (hnd : A.Nodup) :
    IsSidon A ↔ (sumLocs A).Nodup := by
  constructor
  · exact sumLocs_nodup hnd
  · intro hloc a ha b hb c hc d hd hsum
    obtain hp := pair_mem_or_swap ha hb
    obtain hq := pair_mem_or_swap hc hd
    have key : ∀ p q : Nat × Nat, p ∈ pairsWithRep A →
        q ∈ pairsWithRep A → p.1 + p.2 = q.1 + q.2 → p = q :=
      fun p q hp hq h => nodup_map_inj_on hloc hp hq h
    cases hp with
    | inl hp =>
      cases hq with
      | inl hq =>
        have h := key (a, b) (c, d) hp hq hsum
        exact Or.inl (Prod.mk.inj h)
      | inr hq =>
        have h := key (a, b) (d, c) hp hq (by omega)
        exact Or.inr (Prod.mk.inj h)
    | inr hp =>
      cases hq with
      | inl hq =>
        have h := key (b, a) (c, d) hp hq (by omega)
        exact Or.inr ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩
      | inr hq =>
        have h := key (b, a) (d, c) hp hq (by omega)
        exact Or.inl ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩

/-- Decidable Sidon checker via sum-location ownership. -/
def checkSidon (A : List Nat) : Bool :=
  decide (A.Nodup ∧ (sumLocs A).Nodup)

theorem checkSidon_iff {A : List Nat} :
    checkSidon A = true ↔ A.Nodup ∧ IsSidon A := by
  constructor
  · intro h
    have h' : A.Nodup ∧ (sumLocs A).Nodup := of_decide_eq_true h
    exact ⟨h'.1, (isSidon_iff_sumLocs_nodup h'.1).mpr h'.2⟩
  · intro h
    exact decide_eq_true ⟨h.1, (isSidon_iff_sumLocs_nodup h.1).mp h.2⟩

/-! ### Translation moves sum locations, fixes difference locations -/

theorem pairsWithRep_map_add (A : List Nat) (t : Nat) :
    pairsWithRep (A.map (· + t))
      = (pairsWithRep A).map (fun p => (p.1 + t, p.2 + t)) := by
  induction A with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, pairsWithRep, List.map_append, List.map_map,
      Function.comp_def]
    rw [ih]

theorem strictPairs_map_add (A : List Nat) (t : Nat) :
    strictPairs (A.map (· + t))
      = (strictPairs A).map (fun p => (p.1 + t, p.2 + t)) := by
  induction A with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, strictPairs, List.map_append, List.map_map,
      Function.comp_def]
    rw [ih]

/-- Translating the set by `t` shifts every owned sum location by `2t`. -/
theorem sumLocs_map_add (A : List Nat) (t : Nat) :
    sumLocs (A.map (· + t)) = (sumLocs A).map (· + 2 * t) := by
  simp only [sumLocs, pairsWithRep_map_add, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro p _
  omega

/-- Translating the set by `t` leaves every owned difference
    location exactly where it was. -/
theorem diffLocs_map_add (A : List Nat) (t : Nat) :
    diffLocs (A.map (· + t)) = diffLocs A := by
  simp only [diffLocs, strictPairs_map_add, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro p _
  push_cast
  omega

/-- Translation preserves the Sidon property (ownership is
    translation-invariant). -/
theorem isSidon_map_add_iff (A : List Nat) (t : Nat) :
    IsSidon (A.map (· + t)) ↔ IsSidon A := by
  constructor
  · intro h a ha b hb c hc d hd hsum
    have key := h (a + t) (List.mem_map_of_mem ha) (b + t)
      (List.mem_map_of_mem hb) (c + t) (List.mem_map_of_mem hc)
      (d + t) (List.mem_map_of_mem hd) (by omega)
    cases key with
    | inl h => exact Or.inl ⟨by omega, by omega⟩
    | inr h => exact Or.inr ⟨by omega, by omega⟩
  · intro h a ha b hb c hc d hd hsum
    rw [List.mem_map] at ha hb hc hd
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    obtain ⟨c', hc', rfl⟩ := hc
    obtain ⟨d', hd', rfl⟩ := hd
    have key := h a' ha' b' hb' c' hc' d' hd' (by omega)
    cases key with
    | inl h => exact Or.inl ⟨by omega, by omega⟩
    | inr h => exact Or.inr ⟨by omega, by omega⟩

/-! ### Valuable tests: positive, falsifier, boundary controls -/

-- Positive control: [0,1,4,6] is Sidon; ledgers own 10 + 6 = 16 = 4^2.
example : checkSidon [0, 1, 4, 6] = true := by decide
example : IsSidon [0, 1, 4, 6] :=
  (checkSidon_iff.mp (by decide)).2
example : (sumLocs [0, 1, 4, 6]).length = 10 := by decide
example : (diffLocs [0, 1, 4, 6]).length = 6 := by decide
example : (sumLocs [0, 1, 4, 6]).length + (diffLocs [0, 1, 4, 6]).length
    = 4 * 4 := ledger_total [0, 1, 4, 6]

-- Falsifier control: [0,1,2] collides at sum location 2 (0+2 = 1+1),
-- so the checker must reject it and it is not Sidon.
example : checkSidon [0, 1, 2] = false := by decide
example : ¬ IsSidon [0, 1, 2] := by
  intro h
  have hcheck := checkSidon_iff.mpr ⟨by decide, h⟩
  rw [show checkSidon [0, 1, 2] = false from by decide] at hcheck
  cases hcheck

-- Boundary controls: empty and singleton own their (trivial) ledgers;
-- a repeated element is rejected, so duplicate-freeness is load-bearing.
example : checkSidon [] = true := by decide
example : checkSidon [7] = true := by decide
example : checkSidon [7, 7] = false := by decide
example : (sumLocs ([] : List Nat)).length + (diffLocs []).length = 0 := by
  decide

-- Translation control: shifting the positive example by 10 shifts
-- sum locations by 20 and leaves difference locations untouched.
example : sumLocs ([0, 1, 4, 6].map (· + 10))
    = (sumLocs [0, 1, 4, 6]).map (· + 20) := sumLocs_map_add [0, 1, 4, 6] 10
example : diffLocs ([0, 1, 4, 6].map (· + 10)) = diffLocs [0, 1, 4, 6] :=
  diffLocs_map_add [0, 1, 4, 6] 10

end SidonPairLocation
