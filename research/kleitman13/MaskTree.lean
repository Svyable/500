import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option warningAsError true

namespace Kleitman13.Mask

def popTab : Array Nat := #[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4]

def popAux : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, m => popTab[(m % 16)]! + popAux k (m / 16)

def bits (n m : Nat) : Finset Nat := (Finset.range (4*n)).filter fun i => m.testBit i

lemma pop_nibble (m : Nat) :
    popTab[(m % 16)]! = ∑ i ∈ Finset.range 4, (if m.testBit i then 1 else 0) := by
  have aux : ∀ s : Fin 16,
      popTab[s.val]! = ∑ i ∈ Finset.range 4, (if s.val.testBit i then 1 else 0) := by decide +kernel
  rw [aux ⟨m%16,Nat.mod_lt _ (by decide)⟩]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  congr 1
  have hh := Nat.testBit_mod_two_pow m 4 i
  simpa [hi'] using hh

lemma popAux_eq_sum (n m : Nat) :
    popAux n m = ∑ i ∈ Finset.range (4*n), (if m.testBit i then 1 else 0) := by
  induction n generalizing m with
  | zero => simp [popAux]
  | succ n ih =>
    rw [popAux, pop_nibble, ih, show 4*(n+1)=4+4*n by omega, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have h := Nat.testBit_shiftRight (i := 4) (j := i) m
    rw [Nat.shiftRight_eq_div_pow] at h
    rw [show m/16 = m/2^4 by rfl, h]

lemma popAux_eq_card (n m : Nat) : popAux n m = (bits n m).card := by
  rw [popAux_eq_sum,bits, ← Finset.sum_filter (fun i : Nat => m.testBit i=true)
    (fun _ => (1 : Nat))]
  simp

lemma bits_or (n x y : Nat) : bits n (x ||| y) = bits n x ∪ bits n y := by
  ext i
  simp only [bits, Finset.mem_filter, Finset.mem_union, Nat.testBit_or, Bool.or_eq_true]
  tauto

inductive Tree where
 | done
 | split (a b c d : Nat) (s t u v : Tree)

def check (n cap : Nat) (isClause : Nat → Nat → Nat → Nat → Bool)
    (force : Nat → Nat) (m : Nat) : Tree → Bool
  | .done => decide (cap < popAux n m)
  | .split a b c d s t u v =>
    isClause a b c d &&
    check n cap isClause force (m ||| force a) s &&
    check n cap isClause force (m ||| force b) t &&
    check n cap isClause force (m ||| force c) u &&
    check n cap isClause force (m ||| force d) v

theorem sound {n cap m : Nat} {D : Finset Nat} {t : Tree}
    {isClause : Nat → Nat → Nat → Nat → Bool} {force : Nat → Nat}
    (h : check n cap isClause force m t = true) (hD : D.card ≤ cap)
    (hm : bits n m ⊆ D)
    (hcl : ∀ a b c d, isClause a b c d = true → a ∈ D ∨ b ∈ D ∨ c ∈ D ∨ d ∈ D)
    (hfo : ∀ a ∈ D, bits n (force a) ⊆ D) : False := by
  induction t generalizing m with
  | done =>
    simp [check,popAux_eq_card] at h
    exact not_lt_of_ge ((Finset.card_le_card hm).trans hD) h
  | split a b c d s t u v iha ihb ihc ihd =>
    simp only [check,Bool.and_eq_true] at h
    rcases hcl a b c d h.1.1.1.1 with ha | hb | hc | hd
    · exact iha h.1.1.1.2 (by rw [bits_or]; exact Finset.union_subset hm (hfo _ ha))
    · exact ihb h.1.1.2 (by rw [bits_or]; exact Finset.union_subset hm (hfo _ hb))
    · exact ihc h.1.2 (by rw [bits_or]; exact Finset.union_subset hm (hfo _ hc))
    · exact ihd h.2 (by rw [bits_or]; exact Finset.union_subset hm (hfo _ hd))

#print axioms popAux_eq_card
#print axioms sound

end Kleitman13.Mask
