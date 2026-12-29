/-
Copyright 2026 Frontier contributors. Apache-2.0.
Based on Christopher D. Long, Frankl's conjecture and the equality case for
union-closed families, Proposition 4 and Lemma 5 (2612.06645v1).
This version counts ordered pairs with replacement and arbitrary extensions.
-/
import Frontier
import Capacity
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

open Finset
namespace UnionClosed.Frontier
variable {n : Type*} [DecidableEq n] {A : Family n}

def crossRows (A : Family n) (i j : n) :=
  onRows (off A i) j ∪ onRows (off A j) i

def possible (A : Family n) (i j : n) :=
  (off A i ×ˢ off A i) ∪ (off A j ×ˢ off A j)

theorem overlap (A : Family n) (i j : n) :
    #(possible A i j) + #(off (off A i) j)^2 = #(off A i)^2 + #(off A j)^2 := by
  have e : (off A i ×ˢ off A i) ∩ (off A j ×ˢ off A j) =
      off (off A i) j ×ˢ off (off A i) j := by
    ext p
    simp only [mem_inter, mem_product, off, mem_filter]
    tauto
  have h := card_union_add_card_inter (off A i ×ˢ off A i) (off A j ×ˢ off A j)
  rw [e, card_product, card_product, card_product] at h
  simpa only [possible, pow_two] using h

/-- Even a completion chosen after seeing the two inputs must obey the bound. -/
theorem extension_bound (A : Family n) (i j : n)
    (f : Finset n × Finset n → Finset n)
    (hf : ∀ p ∈ A ×ˢ A, p.1 ∪ p.2 ⊆ f p) :
    #((A ×ˢ A).filter fun p => i ∉ f p ∨ j ∉ f p) ≤ #(possible A i j) := by
  apply card_le_card
  intro p hp
  obtain ⟨h, hij⟩ := mem_filter.mp hp
  have sub := hf p h
  obtain ⟨hx, hy⟩ := mem_product.mp h
  simp only [possible, mem_union, mem_product, off, mem_filter]
  rcases hij with hi|hj
  · exact Or.inl ⟨⟨hx, fun a => hi (sub (mem_union.mpr (.inl a)))⟩,
      hy, fun a => hi (sub (mem_union.mpr (.inr a)))⟩
  · exact Or.inr ⟨⟨hx, fun a => hj (sub (mem_union.mpr (.inl a)))⟩,
      hy, fun a => hj (sub (mem_union.mpr (.inr a)))⟩

lemma reverse_empty (A : Family n) (i j : n) : off (off A i) j = off (off A j) i := by
  ext
  simp [off, and_comm, and_left_comm]

lemma cross_card (A : Family n) (i j : n) :
    #(crossRows A i j) = #(onRows (off A i) j) + #(onRows (off A j) i) := by
  apply card_union_of_disjoint
  rw [disjoint_left]
  intro x hx hy
  exact (mem_filter.mp (mem_filter.mp hx).1).2 (mem_filter.mp hy).2

theorem balanced_gap {i j : n} (hi : 2 * #(onRows A i) = #A)
    (hj : 2 * #(onRows A j) = #A) (gap : #A < 4 * #(onRows (off A i) j)) :
    #(off (off A i) j) < #(onRows (off A i) j) ∧
    #(possible A i j) + #(off (off A i) j)^2 < #(crossRows A i j) * #A := by
  have si := split A i
  have sj := split A j
  have a := split (off A i) j
  have b := split (off A j) i
  rw [← reverse_empty] at b
  refine ⟨by omega, ?_⟩
  rw [overlap, cross_card, show #(off A j) = #(off A i) by omega,
    show #A = 2 * #(off A i) by omega]
  have e := Nat.mul_lt_mul_of_pos_right
    (show #(off A i) < #(onRows (off A i) j) + #(onRows (off A j) i) by omega)
    (show 0 < #(off A i) by omega)
  nlinarith

theorem rare_gap {i : n} (pos : 0 < #(onRows A i)) (small : 2 * #(onRows A i) < #A) :
    #(onRows A i) < #(off A i) ∧ #(possible A i i) < #(off A i) * #A := by
  have s := split A i
  refine ⟨by omega, ?_⟩
  rw [possible, union_idempotent, card_product]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

/-- A single point or two-point trace with a more numerous class of larger fibres. -/
def TraceGap (A : Family n) : Prop :=
  (∃ i, 0 < #(onRows A i) ∧ #(onRows A i) < #(off A i) ∧
    #(possible A i i) < #(off A i) * #A) ∨
  ∃ i j, 2 * #(onRows A i) = #A ∧ 2 * #(onRows A j) = #A ∧
    0 < #(off (off A i) j) ∧ #(off (off A i) j) < #(onRows (off A i) j) ∧
    #(possible A i j) + #(off (off A i) j)^2 < #(crossRows A i j) * #A

theorem blocked_trace (c : IsUnionClosed A) (l : Low A) (b : Blocked A)
    (size : 1 < #A) : TraceGap A := by
  by_cases rare : ∃ i, 0 < #(onRows A i) ∧ 2 * #(onRows A i) < #A
  · obtain ⟨i, hp, hlt⟩ := rare
    exact Or.inl ⟨i, hp, rare_gap hp hlt⟩
  have bal : ∀ i, 0 < #(onRows A i) → 2 * #(onRows A i) = #A := by
    intro i hi
    exact le_antisymm (l i) (le_of_not_gt fun h => rare ⟨i, hi, h⟩)
  have used : ∃ i, 0 < #(onRows A i) := by
    by_contra! h
    have empty : ∀ x ∈ A, x = ∅ := by
      intro x hx
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hp : 0 < #(onRows A i) := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hi⟩⟩
      exact (not_le.mpr hp) (h i)
    exact (not_le.mpr size) (card_le_one.mpr fun x hx y hy => (empty x hx).trans (empty y hy).symm)
  obtain ⟨i, pi⟩ := used
  obtain ⟨j, gap⟩ := b i (bal i pi)
  obtain ⟨x, hx⟩ := card_pos.mp pi
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < #(onRows (off A i) j) by omega)
  obtain ⟨ax, ix⟩ := mem_filter.mp hx
  obtain ⟨oy, jy⟩ := mem_filter.mp hy
  have ay := (mem_filter.mp oy).1
  have pj : 0 < #(onRows A j) := card_pos.mpr ⟨y, mem_filter.mpr ⟨ay, jy⟩⟩
  have z : 0 < #(onRows (onRows A i) j) := card_pos.mpr
    ⟨x ∪ y, mem_filter.mpr ⟨mem_filter.mpr ⟨c x ax y ay, mem_union.mpr (.inl ix)⟩,
      mem_union.mpr (.inr jy)⟩⟩
  have hi := bal i pi
  have hj := bal j pj
  refine Or.inr ⟨i, j, hi, hj, ?_, balanced_gap hi hj gap⟩
  have e : off (onRows A i) j = onRows (off A j) i := by
    ext
    simp [off, onRows, and_comm, and_left_comm]
  have s := split (onRows A i) j
  rw [e] at s
  have t := split (off A j) i
  rw [← reverse_empty] at t
  have u := split A j
  omega

/-- If i=j we test absence. Otherwise we test disagreement. -/
def heavy (A : Family n) (i j : n) :=
  if i = j then off A i else crossRows A i j

def smallSize (A : Family n) (i j : n) :=
  if i = j then #(onRows A i) else #(off (off A i) j)

def largeSize (A : Family n) (i j : n) :=
  if i = j then #(off A i) else #(onRows (off A i) j)

theorem trace_parameters (tg : TraceGap A) :
    ∃ i j, 0 < smallSize A i j ∧ smallSize A i j < largeSize A i j ∧
      #(possible A i j) < #(heavy A i j) * #A ∧ #(heavy A i j) ≤ #A ∧
      (i ≠ j → #(onRows (onRows A i) j) = smallSize A i j ∧
        #(onRows (off A j) i) = largeSize A i j) := by
  rcases tg with ⟨i, p, e, g⟩ | ⟨i, j, hi, hj, p, e, g⟩
  · exact ⟨i, i, by simpa [smallSize, largeSize, heavy, p, e, g] using
      (show #(off A i) ≤ #A from card_filter_le _ _)⟩
  have ne : i ≠ j := by
    intro eq
    subst j
    have eq0 : onRows (off A i) i = ∅ := by ext; simp [onRows, off]
    rw [eq0, card_empty] at e
    omega
  simp only [cross_card] at g
  have s := split A i
  have t := split A j
  have a := split (off A i) j
  have b := split (off A j) i
  rw [← reverse_empty] at b
  have f := split (onRows A i) j
  have eq : off (onRows A i) j = onRows (off A j) i := by
    ext; simp [off, onRows, and_comm, and_left_comm]
  rw [eq] at f
  refine ⟨i, j, ?_⟩
  simp only [smallSize, largeSize, heavy, ite_eq_right ne, cross_card]
  exact ⟨p, e, by omega, by omega, fun _ => ⟨by omega, by omega⟩⟩

def SlotDrop (l h m u c : ℕ) : Prop :=
  let r := m*(l*l+2)
  let z := m*r
  let t := z*(z+1)
  let k := u*r*r+2*z
  let g := c*r*z
  h^k * l^(t-k) < h^g * l^(t-g-z)

/-- Every hypothetical failure of the FC equality conclusion supplies a
non-dyadic face with a strict, finite two-slot capacity gap. -/
theorem tight_slot_drop (h : IsUnionClosed A) (ne : A ≠ ∅)
    (tight : IsGreatest (Set.range fun i : n => (#{x ∈ A | i ∈ x} : ℚ)) ((1 / 2 : ℚ) * #A))
    (bad : ¬ ∃ k : ℕ, #A = 2 ^ k) :
    ∃ B, Face A B ∧ IsUnionClosed B ∧ Low B ∧ (¬ ∃ k : ℕ, #B = 2 ^ k) ∧
      ∃ i j, 0 < smallSize B i j ∧ smallSize B i j < largeSize B i j ∧
        #(possible B i j) < #(heavy B i j) * #B ∧
        SlotDrop (smallSize B i j) (largeSize B i j) #B #(possible B i j) #(heavy B i j) := by
  obtain ⟨B, f, c, l, b, nb, t, et⟩ := (tight_dichotomy h ne tight).resolve_left bad
  have p : 0 < #B := by
    by_contra! e
    have z := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
    rw [et, show #B = 0 by omega, Nat.mul_zero] at z
    omega
  have sz : 1 < #B := by
    have e : #B ≠ 1 := fun eq => nb ⟨0, by simpa using eq⟩
    omega
  obtain ⟨i, j, pl, lt, gap, u, _⟩ := trace_parameters (blocked_trace c l b sz)
  exact ⟨B, f, c, l, nb, i, j, pl, lt, gap, repeated_slots pl lt p u gap⟩

/-- Counting only the disagreement of the first two rows fails if a later
row can change 00 to 01. -/
theorem completion_boundary :
    (∅ : Finset Bool) ∈ square ∧ ({true} : Finset Bool) ∈ square ∧
    (∅ : Finset Bool) ∉ crossRows square true false ∧
    ({true} : Finset Bool) ∈ crossRows square true false ∧
    #(possible square true false) = 7 ∧
    #(crossRows square true false) * #square = 8 := by decide
end UnionClosed.Frontier

namespace UnionClosed.Frontier
/-- Balanced negative pair with unequal fibres. The two extra points exceed
half, so this is a test of the trace calculation alone. -/
def six : Family ℕ := {∅, {0,3}, {0,2,3}, {1,2}, {1,2,3}, {0,1,2,3}}

theorem six_test : IsUnionClosed six ∧
    #(onRows six 0) = 3 ∧ #(onRows six 1) = 3 ∧ #(onRows six 2) = 4 ∧
    smallSize six 0 1 = 1 ∧ largeSize six 0 1 = 2 ∧
    #(possible six 0 1) = 17 ∧ #(heavy six 0 1) * #six = 24 ∧
    SlotDrop 1 2 6 17 4 := by
  refine ⟨?_, ?_⟩
  · unfold IsUnionClosed
    intro x hx y hy
    simp only [six, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
    exact repeated_slots (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 0 < 6)
      (by decide : 4 ≤ 6) (by decide : 17 < 4 * 6)
end UnionClosed.Frontier
