import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

namespace Contact399
open Finset
open scoped Classical
abbrev W (n : ℕ) := Fin n → Fin 3

def Rainbow (a b c : Fin 3) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

def Trifferent (C : Finset (W n)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
    ∃ i, Rainbow (x i) (y i) (z i)

structure Touch (C : Finset (W n)) (q : W n) (i : Fin n) (x : W n) : Prop where
  mem : x ∈ C
  hit : x i = q i
  miss : ∀ j, j ≠ i → x j ≠ q j

def PairAt (C : Finset (W n)) (q : W n) (i : Fin n) : Prop :=
  ∃ x y, Touch C q i x ∧ Touch C q i y ∧ x ≠ y

noncomputable def dirs (C : Finset (W n)) (q : W n) : Finset (Fin n) := by
  classical
  exact univ.filter (PairAt C q)

def Outside (a b c i : Fin n) : Prop := i ≠ a ∧ i ≠ b ∧ i ≠ c
def Same (a b c : Fin n) (q r : W n) : Prop :=
  ∀ i, Outside a b c i → q i = r i

def Triple (C : Finset (W n)) (q : W n) (a b c : Fin n) : Prop :=
  PairAt C q a ∧ PairAt C q b ∧ PairAt C q c

def Valid (C : Finset (W n)) (q : W n) (a b c : Fin n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Triple C q a b c

def Extendible (C : Finset (W n)) (q : W n) (a b c : Fin n) : Prop :=
  Valid C q a b c ∧ ∃ r, q ≠ r ∧ Same a b c q r ∧ Valid C r a b c ∧ 4 ≤ (dirs C r).card

noncomputable def extensions (C : Finset (W n)) (q : W n) : Finset (Finset (Fin n)) :=
  univ.filter fun S => ∃ a b c, Extendible C q a b c ∧ S = {a,b,c}

variable {n : ℕ} {C : Finset (W n)} {q : W n}

theorem upper (h : Trifferent C) (big : 5 ≤ (dirs C q).card) :
    (extensions C q).card ≤ (dirs C q).card / 3 := by sorry

theorem attained (d : ℕ) (hd : 5 ≤ d) :
    ∃ (n : ℕ) (C : Finset (W n)) (q : W n),
      Trifferent C ∧ (dirs C q).card = d ∧ (extensions C q).card = d/3 := by sorry
end Contact399