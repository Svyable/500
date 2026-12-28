module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Filter
import Mathlib.Tactic

/-!
# Exact-content repair algebra

A snapshot maps paths to optional content identities; none means deletion/absence.
The identities are arbitrary exact-content tokens, not a cryptographic theorem.
A finite footprint records which positions an edit deliberately writes.
The algebra is extensional: it says nothing about compilation, semantic proof
preservation under changed dependencies, or actual remote transaction protocols.
-/

@[expose] public section

namespace RepairAlgebra

abbrev Tree (P C : Type*) := P → Option C

structure Edit (P C : Type*) where
  footprint : Finset P
  target : Tree P C

variable {P C : Type*} [DecidableEq P]

/-- Write the declared intended values; every other path is untouched. -/
def write (e : Edit P C) (t : Tree P C) : Tree P C :=
  fun p => if p ∈ e.footprint then e.target p else t p

/-- All intended path values hold. -/
def Respects (e : Edit P C) (t : Tree P C) : Prop :=
  ∀ p ∈ e.footprint, t p = e.target p

/-- Two edits agree on every common written path. -/
def Compatible (e f : Edit P C) : Prop :=
  ∀ p ∈ e.footprint, p ∈ f.footprint → e.target p = f.target p

theorem write_respects (e : Edit P C) (t : Tree P C) : Respects e (write e t) := by
  intro p hp
  simp [write, hp]

theorem write_untouched (e : Edit P C) (t : Tree P C) {p : P}
    (hp : p ∉ e.footprint) : write e t p = t p := by simp [write, hp]

omit [DecidableEq P] in
theorem compatible_symm {e f : Edit P C} (h : Compatible e f) : Compatible f e :=
  fun p hp hq => (h p hq hp).symm

/-- A compatible write cannot invalidate an already satisfied edit. -/
theorem preserves {e f : Edit P C} {t : Tree P C} (h : Compatible e f)
    (ht : Respects f t) : Respects f (write e t) := by
  intro p hp
  by_cases he : p ∈ e.footprint
  · simpa [write, he] using h p he hp
  · simpa [write, he] using ht p hp

/-- The precise compatibility condition is existence of a jointly respecting tree. -/
theorem compatible_iff (e f : Edit P C) (t : Tree P C) :
    Compatible e f ↔ ∃ u : Tree P C, Respects e u ∧ Respects f u := by
  constructor
  · intro h
    exact ⟨write e (write f t), write_respects e _, preserves h (write_respects f t)⟩
  · rintro ⟨u, he, hf⟩ p hp hq
    exact (he p hp).symm.trans (hf p hq)

/-- A conflict witness exists exactly when no tree can respect both edits. -/
theorem obstruction_iff (e f : Edit P C) (t : Tree P C) :
    (∃ p ∈ e.footprint, p ∈ f.footprint ∧ e.target p ≠ f.target p) ↔
      ¬ ∃ u : Tree P C, Respects e u ∧ Respects f u := by
  classical
  rw [← compatible_iff e f t]
  unfold Compatible
  push Not
  rfl

/-- Compatible writes commute, and commutation at any tree implies compatibility. -/
theorem commute_iff (e f : Edit P C) (t : Tree P C) :
    Compatible e f ↔ write e (write f t) = write f (write e t) := by
  constructor
  · intro h
    funext p
    by_cases he : p ∈ e.footprint <;> by_cases hf : p ∈ f.footprint
    · simpa [write, he, hf] using h p he hf
    all_goals simp [write, he, hf]
  · intro h p hp hq
    have he := congrFun h p
    simpa [write, hp, hq] using he

theorem write_idempotent (e : Edit P C) (t : Tree P C) :
    write e (write e t) = write e t := by
  funext p
  by_cases h : p ∈ e.footprint <;> simp [write, h]

/-- Apply a finite batch, in its supplied order. -/
def batch : List (Edit P C) → Tree P C → Tree P C
  | [], t => t
  | e :: es, t => batch es (write e t)

def BatchCompatible (es : List (Edit P C)) : Prop :=
  ∀ e ∈ es, ∀ f ∈ es, Compatible e f

theorem batch_untouched (es : List (Edit P C)) (t : Tree P C) {p : P}
    (h : ∀ e ∈ es, p ∉ e.footprint) : batch es t p = t p := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    rw [batch, ih _ (fun f hf => h f (List.mem_cons_of_mem _ hf))]
    exact write_untouched e t (h e (by simp))

/-- A batch preserves every previously satisfied compatible edit. -/
theorem batch_preserves (es : List (Edit P C)) (t : Tree P C) (f : Edit P C)
    (h : ∀ e ∈ es, Compatible e f) (ht : Respects f t) : Respects f (batch es t) := by
  induction es generalizing t with
  | nil => exact ht
  | cons e es ih =>
    exact ih _ (fun g hg => h g (List.mem_cons_of_mem _ hg))
      (preserves (h e (by simp)) ht)

/-- Every mutually compatible batch respects all its members. -/
theorem batch_respects (es : List (Edit P C)) (t : Tree P C)
    (h : BatchCompatible es) : ∀ e ∈ es, Respects e (batch es t) := by
  induction es generalizing t with
  | nil => simp
  | cons f fs ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · change Respects e (batch fs (write e t))
      apply batch_preserves
      · intro g hg
        exact h g (List.mem_cons_of_mem _ hg) e (by simp)
      · exact write_respects e t
    · exact ih _ (fun g hg j hj => h g (List.mem_cons_of_mem _ hg)
        j (List.mem_cons_of_mem _ hj)) e he

/-- Compatible batches are insensitive to order and repetitions: the same
set of written edits produces the same tree. -/
theorem batch_order_independent (es fs : List (Edit P C)) (t : Tree P C)
    (h : BatchCompatible es) (hm : ∀ e, e ∈ es ↔ e ∈ fs) :
    batch es t = batch fs t := by
  classical
  have hf : BatchCompatible fs := fun e he f h' => h e ((hm e).mpr he) f ((hm f).mpr h')
  funext p
  by_cases hw : ∃ e ∈ es, p ∈ e.footprint
  · obtain ⟨e, he, hp⟩ := hw
    exact (batch_respects es t h e he p hp).trans
      (batch_respects fs t hf e ((hm e).mp he) p hp).symm
  · have hu : ∀ e ∈ es, p ∉ e.footprint := fun e he hp => hw ⟨e, he, hp⟩
    exact (batch_untouched es t hu).trans
      (batch_untouched fs t (fun e he => hu e ((hm e).mpr he))).symm

/-- The permutation form of batch order independence. -/
theorem batch_perm (es fs : List (Edit P C)) (t : Tree P C)
    (h : BatchCompatible es) (hp : es.Perm fs) : batch es t = batch fs t :=
  batch_order_independent es fs t h fun _ => hp.mem_iff

section Diff

variable [Fintype P] [DecidableEq C]

/-- Extensional write footprint relative to a shared finite base. -/
def diff (base head : Tree P C) : Edit P C :=
  ⟨Finset.univ.filter (fun p => base p ≠ head p), head⟩

omit [DecidableEq P] in
@[simp] theorem mem_diff (base head : Tree P C) (p : P) :
    p ∈ (diff base head).footprint ↔ base p ≠ head p := by simp [diff]

/-- A reviewed head is obtained by applying its exact edit to its old base. -/
theorem write_diff (base head : Tree P C) : write (diff base head) base = head := by
  funext p
  by_cases h : base p = head p <;> simp [write, diff, h]

/-- Integrate current main on untouched paths, retain the exact reviewed
intended content on touched paths. This policy deliberately overwrites conflicts;
a caller must use the following compatibility gate before publication. -/
def repair (base head main : Tree P C) : Tree P C := write (diff base head) main

theorem repair_reviewed (base head main : Tree P C) {p : P} (hp : base p ≠ head p) :
    repair base head main p = head p := by simp [repair, write, diff, hp]

theorem repair_current (base head main : Tree P C) {p : P} (hp : base p = head p) :
    repair base head main p = main p := by simp [repair, write, diff, hp]

/-- If main did not independently change a protected path, the repaired
identity is the reviewed identity, whether or not the branch changed it. -/
theorem repair_protected (base head main : Tree P C) {p : P}
    (hp : main p = base p ∨ base p ≠ head p) : repair base head main p = head p := by
  by_cases h : base p = head p
  · rw [repair_current base head main h]
    exact (hp.resolve_right (fun hn => hn h)).trans h
  · exact repair_reviewed base head main h

/-- The exact conflict set for competing edits relative to the same base. -/
def conflicts (base head main : Tree P C) : Finset P :=
  Finset.univ.filter fun p => base p ≠ head p ∧ base p ≠ main p ∧ head p ≠ main p

omit [DecidableEq P] in
/-- Empty conflict set is exactly compatibility. -/
theorem conflicts_empty_iff (base head main : Tree P C) :
    conflicts base head main = ∅ ↔ Compatible (diff base head) (diff base main) := by
  constructor
  · intro h p hp hm
    by_contra hn
    have hc : p ∈ conflicts base head main := by
      simp [conflicts, (mem_diff _ _ _).mp hp, (mem_diff _ _ _).mp hm]
      exact hn
    rw [h] at hc
    exact Finset.notMem_empty p hc
  · intro h
    ext p
    simp only [conflicts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨hp, hm, hn⟩
    exact hn (h p ((mem_diff _ _ _).mpr hp) ((mem_diff _ _ _).mpr hm))

/-- The checked repair is defined only for conflict-free snapshots. -/
def safeRepair (base head main : Tree P C) : Option (Tree P C) :=
  if conflicts base head main = ∅ then some (repair base head main) else none

theorem safeRepair_some_iff (base head main : Tree P C) :
    safeRepair base head main = some (repair base head main) ↔
      Compatible (diff base head) (diff base main) := by
  rw [← conflicts_empty_iff]
  unfold safeRepair
  split <;> simp_all

/-- The conflict-free repaired tree satisfies both original change sets,
and inherits every untouched main path. -/
theorem safeRepair_respects {base head main t : Tree P C}
    (h : safeRepair base head main = some t) :
    Respects (diff base head) t ∧ Respects (diff base main) t ∧
      (∀ p, base p = head p → t p = main p) := by
  unfold safeRepair at h
  split at h
  · rename_i hc
    have ht : repair base head main = t := Option.some.inj h
    subst t
    refine ⟨write_respects _ _, preserves ((conflicts_empty_iff _ _ _).mp hc) ?_, ?_⟩
    · intro p _
      rfl
    · exact fun p hp => repair_current _ _ _ hp
  · contradiction

end Diff

section Imports

variable {M : Type*} [LinearOrder M]

/-- Canonical generated import list: the sorted set of names, not textual
predecessor insertion. This models the import name collection only. -/
def canonical (xs : List M) : List M := xs.toFinset.sort (· ≤ ·)

@[simp] theorem canonical_set (xs : List M) : (canonical xs).toFinset = xs.toFinset := by
  simp [canonical]

theorem canonical_sorted (xs : List M) : (canonical xs).Pairwise (· < ·) :=
  (Finset.sortedLT_sort xs.toFinset).pairwise

theorem canonical_nodup (xs : List M) : (canonical xs).Nodup :=
  Finset.sort_nodup _ _

theorem canonical_idempotent (xs : List M) : canonical (canonical xs) = canonical xs := by
  unfold canonical
  rw [Finset.sort_toFinset]

/-- A list is already canonical exactly when sorted and duplicate-free. -/
theorem canonical_fixed_iff (xs : List M) :
    canonical xs = xs ↔ xs.Nodup ∧ xs.Pairwise (· ≤ ·) := by
  constructor
  · intro h
    rw [← h]
    exact ⟨canonical_nodup xs, Finset.pairwise_sort _ _⟩
  · rintro ⟨hn, hs⟩
    exact (List.toFinset_sort (r := (· ≤ ·)) hn).mpr hs

/-- Add names as a union, then display in canonical order. -/
def addImports (old added : List M) : List M := canonical (old ++ added)

theorem addImports_set (old added : List M) :
    (addImports old added).toFinset = old.toFinset ∪ added.toFinset := by
  simp [addImports]

theorem addImports_commute (old x y : List M) :
    addImports (addImports old x) y = addImports (addImports old y) x := by
  unfold addImports canonical
  simp only [List.toFinset_append, Finset.sort_toFinset]
  rw [Finset.union_right_comm]

/-- Adding the same name collection again is idempotent. -/
theorem addImports_idempotent (old x : List M) :
    addImports (addImports old x) x = addImports old x := by
  unfold addImports canonical
  simp only [List.toFinset_append, Finset.sort_toFinset, Finset.union_assoc, Finset.union_idempotent]

end Imports

section CAS

variable {H T : Type*} [DecidableEq H]

/-- A pure compare-and-swap transition. Rejection preserves the original pair.
No GitHub API or distributed transaction property is asserted. -/
def cas (expected : H) (next : H × T) (current : H × T) : Option (H × T) :=
  if current.1 = expected then some next else none

theorem cas_success_iff (expected : H) (next current : H × T) :
    cas expected next current = some next ↔ current.1 = expected := by
  simp [cas]

theorem cas_stale (expected : H) (next current : H × T) (h : current.1 ≠ expected) :
    cas expected next current = none := by simp [cas, h]

/-- The state used after a rejected proposal is exactly the previous state. -/
def commitCAS (expected : H) (next current : H × T) : H × T :=
  (cas expected next current).getD current

theorem cas_rejection_keeps (expected : H) (next current : H × T)
    (h : current.1 ≠ expected) : commitCAS expected next current = current := by
  simp [commitCAS, cas, h]

end CAS

/-! ## Falsifiers -/

/-- A prior predecessor remains present, but inserting after it can put a newly
added lower name after a higher name. Rebuilding the whole collection fixes it. -/
theorem predecessor_insertion_fails :
    ¬ ([1, 3, 2, 4] : List Nat).Pairwise (· ≤ ·) ∧
      canonical ([1, 3, 2, 4] : List Nat) = [1, 2, 3, 4] := by
  constructor
  · decide
  · have he : ([1, 3, 2, 4] : List Nat).toFinset = ([1, 2, 3, 4] : List Nat).toFinset := by
      decide
    have hc : canonical ([1, 2, 3, 4] : List Nat) = [1, 2, 3, 4] :=
      (canonical_fixed_iff _).mpr (by decide)
    unfold canonical at hc ⊢
    rw [he, hc]

def firstEdit : Edit Bool Nat := ⟨{false}, fun _ => some 1⟩
def secondEdit : Edit Bool Nat := ⟨{false}, fun _ => some 2⟩

/-- Different values of a common key cannot both be respected. -/
theorem same_key_fails : ¬ ∃ t : Tree Bool Nat, Respects firstEdit t ∧ Respects secondEdit t := by
  rintro ⟨t, h₁, h₂⟩
  have h := (h₁ false (by simp [firstEdit])).symm.trans (h₂ false (by simp [secondEdit]))
  exact (by decide : some 1 ≠ (some 2 : Option Nat)) h

/-- A stale revision cannot publish even a syntactically valid planned edit. -/
theorem stale_fails : commitCAS (1 : Nat) (3, "proposal") (2, "current") = (2, "current") := by
  decide

end RepairAlgebra
