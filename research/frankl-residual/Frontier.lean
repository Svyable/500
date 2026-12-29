/-
Copyright 2026 Frontier contributors. Apache-2.0.
Independent refinement inspired by constantterm/gln ForMathlib/Combinatorics/SymmDiffClosed
and Christopher D. Long, Frankl's conjecture and the equality case, Lemma 5 and Theorem 1.
IsUnionClosed follows the Formal Conjectures Authors (2025), Apache-2.0.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Lemmas

open Finset
namespace UnionClosed
variable {n : Type*} [DecidableEq n]
abbrev IsUnionClosed (A : Finset (Finset n)) : Prop :=
  ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A

namespace Frontier
abbrev Family (n : Type*) := Finset (Finset n)
variable {A : Family n}
def off (A : Family n) (i : n) := A.filter fun x => i ∉ x
def onRows (A : Family n) (i : n) := A.filter fun x => i ∈ x
def Low (A : Family n) := ∀ i, 2 * #(onRows A i) ≤ #A
def Face (A B : Family n) := ∃ S : Finset n, B = A.filter fun x => ∀ i ∈ S, i ∉ x
def Blocked (A : Family n) :=
  ∀ i, 2 * #(onRows A i) = #A → ∃ j, #A < 4 * #(onRows (off A i) j)

lemma split (A : Family n) (i : n) : #(onRows A i) + #(off A i) = #A :=
  card_filter_add_card_filter_not (fun x => i ∈ x)

lemma descend (h : IsUnionClosed A) (i : n) : IsUnionClosed (off A i) := by
  unfold IsUnionClosed off
  simp only [mem_filter, mem_union, not_or]
  exact fun x hx y hy => ⟨h x hx.1 y hy.1, hx.2, hy.2⟩

theorem extract (h : IsUnionClosed A) (lo : Low A) (pos : 0 < #A) :
    ∃ B, Face A B ∧ IsUnionClosed B ∧ Low B ∧ 0 < #B ∧ Blocked B ∧
      ∃ k : ℕ, #A = 2 ^ k * #B := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hb : Blocked A
    · exact ⟨A, ⟨∅, by simp⟩, h, lo, pos, hb, 0, by simp⟩
    unfold Blocked at hb
    push Not at hb
    obtain ⟨i, hi, good⟩ := hb
    have hs := split A i
    have lt : off A i ⊂ A :=
      ⟨filter_subset _ _, fun sub => by have := card_le_card sub; omega⟩
    have low : Low (off A i) := by
      intro j
      specialize good j
      omega
    obtain ⟨B, ⟨S, eq⟩, hc, hl, hp, bad, k, hk⟩ :=
      ih _ lt (descend h i) low (by omega)
    refine ⟨B, ⟨insert i S, ?_⟩, hc, hl, hp, bad, k+1, ?_⟩
    · rw [eq]
      ext x
      simp [off, and_assoc]
    · rw [pow_succ, Nat.mul_comm (2^k), Nat.mul_assoc, ← hk]
      omega

theorem collision (h : IsUnionClosed A) (lo : Low A) {i j : n}
    (gap : #A < 4 * #(onRows (off A i) j)) {d : Finset n} (hd : d ∈ A) (hi : i ∈ d) :
    ∃ x ∈ onRows (off A i) j, ∃ y ∈ onRows (off A i) j, x ≠ y ∧ x ∪ d = y ∪ d := by
  by_contra! hn
  have le : #(onRows (off A i) j) ≤ #(onRows (onRows A i) j) := by
    apply card_le_card_of_injOn (fun x => x ∪ d)
    · intro x hx
      simp only [mem_coe, onRows, off, mem_filter, mem_union] at hx ⊢
      exact ⟨⟨h x hx.1.1 d hd, Or.inr hi⟩, Or.inl hx.2⟩
    · intro x hx y hy e
      exact by_contra fun ne => hn x hx y hy ne e
  have e := split (onRows A j) i
  have comm : onRows (onRows A j) i = onRows (onRows A i) j := by
    ext
    simp [onRows, and_comm, and_left_comm]
  have comm' : off (onRows A j) i = onRows (off A i) j := by
    ext
    simp [off, onRows, and_comm, and_left_comm]
  rw [comm, comm'] at e
  specialize lo j
  omega

theorem tight_dichotomy (h : IsUnionClosed A) (ne : A ≠ ∅)
    (tight : IsGreatest (Set.range fun i : n => (#{x ∈ A | i ∈ x} : ℚ)) ((1 / 2 : ℚ) * #A)) :
    (∃ k : ℕ, #A = 2 ^ k) ∨
    ∃ B, Face A B ∧ IsUnionClosed B ∧ Low B ∧ Blocked B ∧
      (¬ ∃ k : ℕ, #B = 2 ^ k) ∧ ∃ t : ℕ, #A = 2 ^ t * #B := by
  have lo : Low A := by
    intro i
    have hi : (#(onRows A i) : ℚ) ≤ 1 / 2 * #A := tight.2 ⟨i, rfl⟩
    exact_mod_cast (show (2 : ℚ) * #(onRows A i) ≤ #A by linarith)
  obtain ⟨B, f, c, l, _, b, t, e⟩ := extract h lo (card_pos.mpr (nonempty_iff_ne_empty.mpr ne))
  by_cases p : ∃ k : ℕ, #B = 2 ^ k
  · obtain ⟨k, hk⟩ := p
    exact Or.inl ⟨t+k, by rw [e, hk, pow_add]⟩
  exact Or.inr ⟨B, f, c, l, b, p, t, e⟩
end Frontier
end UnionClosed

namespace UnionClosed.Frontier
variable {n : Type*} [DecidableEq n] {A : Family n}

/-- The witness d may depend on j. Only rows containing j need to be separated. -/
theorem dyadic_of_local_separation (h : IsUnionClosed A) (ne : A ≠ ∅)
    (tight : IsGreatest (Set.range fun i : n => (#{x ∈ A | i ∈ x} : ℚ)) ((1 / 2 : ℚ) * #A))
    (sep : ∀ B, Face A B → Low B → (¬ ∃ k : ℕ, #B = 2 ^ k) →
      ∃ i, 2 * #(onRows B i) = #B ∧ ∀ j, ∃ d ∈ B, i ∈ d ∧
        Set.InjOn (fun x => x ∪ d) ↑(onRows (off B i) j)) :
    ∃ k : ℕ, #A = 2 ^ k := by
  rcases tight_dichotomy h ne tight with ok | ⟨B, f, c, l, b, p, _⟩
  · exact ok
  obtain ⟨i, e, inj⟩ := sep B f l p
  obtain ⟨j, gap⟩ := b i e
  obtain ⟨d, hd, hi, hj⟩ := inj j
  obtain ⟨x, hx, y, hy, nxy, eq⟩ := collision c l gap hd hi
  exact (nxy (hj hx hy eq)).elim

def square : Family Bool := {∅, {true}, {false}, {true, false}}

theorem boundary :
    IsUnionClosed square ∧ Low square ∧
    #square = 4 * #(onRows (off square true) false) ∧
    Set.InjOn (fun x => x ∪ ({true} : Finset Bool)) ↑(onRows (off square true) false) := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · unfold IsUnionClosed
    simp only [square, mem_insert, mem_singleton]
    intro x hx y hy
    rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;> decide
  · intro i
    cases i <;> decide
  · intro x hx y hy _
    exact card_le_one.mp (show #(onRows (off square true) false) ≤ 1 by decide) x hx y hy
end UnionClosed.Frontier
