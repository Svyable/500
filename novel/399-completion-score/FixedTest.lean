module

@[expose] public section
/-!
A finite dichotomy for any ordered pair relation. A common multiplicity
model may be used for the projected pair measures and the triple measure.
This lemma handles the last union bound, independently of the wiring model.
-/
namespace Trifference.FixedTest
variable {α : Type}

def hits (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + hits p xs

def anyHit (tests : List (α → Bool)) (x : α) : Bool := tests.any fun p => p x

def survives (tests : List (α → Bool)) (x : α) : Bool := !(anyHit tests x)

theorem split (ts : List (α → Bool)) (xs : List α) :
    hits (survives ts) xs + hits (anyHit ts) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [hits, hits, List.length_cons]
    have h : (if survives ts x then 1 else 0) + (if anyHit ts x then 1 else 0) = 1 := by
      unfold survives
      cases anyHit ts x <;> rfl
    omega

theorem union_step (p : α → Bool) (ts : List (α → Bool)) (xs : List α) :
    hits (anyHit (p :: ts)) xs ≤ hits p xs + hits (anyHit ts) xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [hits, hits, hits]
    have h : (if anyHit (p :: ts) x then 1 else 0) ≤
        (if p x then 1 else 0) + (if anyHit ts x then 1 else 0) := by
      have e : anyHit (p :: ts) x = (p x || anyHit ts x) := by
        simp [anyHit]
      rw [e]
      cases p x <;> cases anyHit ts x <;> decide
    omega

theorem cover (ts : List (α → Bool)) (xs : List α)
    (rare : ∀ p ∈ ts, 7 * hits p xs ≤ xs.length) :
    7 * hits (anyHit ts) xs ≤ ts.length * xs.length := by
  induction ts with
  | nil =>
    have empty : hits (anyHit []) xs = 0 := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [hits, anyHit] at ih ⊢; exact ih
    rw [empty, Nat.mul_zero]
    exact Nat.zero_le _
  | cons p ts ih =>
    have a := rare p (by simp)
    have b := ih fun q hq => rare q (List.mem_cons_of_mem _ hq)
    have c := union_step p ts xs
    rw [List.length_cons, Nat.succ_mul ts.length xs.length]
    omega

/-- It suffices that each triple marginal be dominated by L times its pair law.
The tests may inspect sampled blocks, subject to this domination hypothesis. -/
theorem dominated {β : Type} (L : Nat) (xs : List α) (ts : List (α → Bool)) (six : ts.length = 6)
    (pairs : (α → Bool) → List β) (flag : β → Bool)
    (pos : ∀ p ∈ ts, 0 < (pairs p).length)
    (proj : ∀ p ∈ ts, hits p xs * (pairs p).length ≤ L * hits flag (pairs p) * xs.length) :
    xs.length ≤ 7 * hits (survives ts) xs ∨
      ∃ p ∈ ts, (pairs p).length ≤ 7 * (L * hits flag (pairs p)) := by
  by_cases large : ∃ p ∈ ts, (pairs p).length ≤ 7 * (L * hits flag (pairs p))
  · exact Or.inr large
  left
  have rare : ∀ p ∈ ts, 7 * hits p xs ≤ xs.length := by
    intro p hp
    have h : 7 * (L * hits flag (pairs p)) ≤ (pairs p).length := by
      exact Nat.le_of_not_ge (fun hg => large ⟨p,hp,hg⟩)
    apply Nat.le_of_mul_le_mul_right _ (pos p hp)
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left 7 (proj p hp))
    rw [← Nat.mul_assoc, Nat.mul_comm xs.length]
    exact Nat.mul_le_mul_right _ h
  have a := cover ts xs rare
  rw [six] at a
  have b := split ts xs
  omega

/-- Each projected pair list can have its own denominator. The hypothesis
equates its flagged proportion to that in the triple population. -/
theorem matched {β : Type} (xs : List α) (ts : List (α → Bool)) (six : ts.length = 6)
    (pairs : (α → Bool) → List β) (flag : β → Bool)
    (pos : ∀ p ∈ ts, 0 < (pairs p).length)
    (proj : ∀ p ∈ ts, hits p xs * (pairs p).length = hits flag (pairs p) * xs.length) :
    xs.length ≤ 7 * hits (survives ts) xs ∨
      ∃ p ∈ ts, (pairs p).length ≤ 7 * hits flag (pairs p) := by
  simpa only [Nat.one_mul] using
    (dominated 1 xs ts six pairs flag pos (fun p hp => by
      rw [Nat.one_mul, proj p hp]
      exact Nat.le_refl _))

/-- A bound on the comparison factor for one exposed block. -/
theorem probe_factor :
    10^6 * (43589145600 : Nat)^2 * (20 * 8)^14 < 2^200 := by decide

#print axioms matched
end Trifference.FixedTest
