import Directions
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- A sign on the downward edge from S to S.erase i records the change
from the reference phase. Off-edge entries are intentionally ignored. -/
namespace CubePhase
open Finset
noncomputable section
variable {I : Type} [DecidableEq I]

abbrev EdgeBits (I : Type) := Finset I → I → Bool

def FlatAt (e : EdgeBits I) (S : Finset I) (i j : I) :=
  (e S i ^^ e (S.erase i) j) = (e S j ^^ e (S.erase j) i)

def Flat (e : EdgeBits I) :=
  ∀ S, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → FlatAt e S i j

def Switch (e : EdgeBits I) :=
  ∃ g : Finset I → Bool, ∀ S, ∀ i ∈ S, g S = (e S i ^^ g (S.erase i))

private theorem grow (e : EdgeBits I) (h : Flat e) (n : ℕ) :
    ∃ g : Finset I → Bool, ∀ S : Finset I, S.card ≤ n →
      ∀ i ∈ S, g S = (e S i ^^ g (S.erase i)) := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => false, ?_⟩
    intro S hs i hi
    have := card_pos.mpr ⟨i,hi⟩
    omega
  | succ n ih =>
    obtain ⟨g,hg⟩ := ih
    let f := fun S : Finset I => if r : S.Nonempty then
      e S r.choose ^^ g (S.erase r.choose) else false
    have key (S : Finset I) (hs : S.card ≤ n+1) (i : I) (hi : i ∈ S) :
        f S = (e S i ^^ g (S.erase i)) := by
      have r : S.Nonempty := ⟨i,hi⟩
      dsimp only [f]
      rw [dite_eq_left r]
      let j := r.choose
      have hj : j ∈ S := r.choose_spec
      change (e S j ^^ g (S.erase j)) = _
      by_cases eq : j = i
      · rw [eq]
      have l := hg (S.erase j) (by rw [card_erase_of_mem hj]; omega) i
        (mem_erase.mpr ⟨Ne.symm eq,hi⟩)
      have u := hg (S.erase i) (by rw [card_erase_of_mem hi]; omega) j
        (mem_erase.mpr ⟨eq,hj⟩)
      have comm : (S.erase j).erase i = (S.erase i).erase j := by
        ext x
        simp only [mem_erase]
        tauto
      rw [l,u,comm,← Bool.xor_assoc,← Bool.xor_assoc,h S j hj i hi eq]
    -- Preserve the previous values on the smaller layers, including the origin.
    let G := fun S : Finset I => if S.card ≤ n then g S else f S
    refine ⟨G,?_⟩
    intro S hs i hi
    have small : (S.erase i).card ≤ n := by rw [card_erase_of_mem hi]; omega
    dsimp only [G]
    rw [ite_eq_left small]
    split
    · exact hg S (by assumption) i hi
    · exact key S hs i hi

theorem flat_iff_switch [Fintype I] (e : EdgeBits I) : Flat e ↔ Switch e := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := grow e h (Fintype.card I)
    exact ⟨g,fun S => hg S (card_le_univ _)⟩
  · rintro ⟨g,hg⟩ S i hi j hj ne
    have a := hg S i hi
    have b := hg S j hj
    have comm : (S.erase i).erase j = (S.erase j).erase i := by
      ext x
      simp only [mem_erase]
      tauto
    rw [hg _ j (mem_erase.mpr ⟨ne.symm,hj⟩),comm,← Bool.xor_assoc] at a
    rw [hg _ i (mem_erase.mpr ⟨ne,hi⟩),← Bool.xor_assoc] at b
    have eq := a.symm.trans b
    unfold FlatAt
    exact Bool.xor_left_inj.mp eq

#print axioms flat_iff_switch
end
end CubePhase
