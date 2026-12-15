module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases

@[expose] public section

set_option autoImplicit false
namespace Contact399
open Finset

abbrev W (n : ℕ) := Fin n → Fin 3
variable {n : ℕ} {C : Finset (W n)} {x y z q : W n} {i j : Fin n}

def Rainbow (a b c : Fin 3) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

def Trifferent (C : Finset (W n)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
    ∃ i, Rainbow (x i) (y i) (z i)

theorem three (a b c d : Fin 3) (ha : a ≠ d) (hb : b ≠ d) (hc : c ≠ d) :
    ¬ Rainbow a b c := by unfold Rainbow; omega

theorem two (a b c d : Fin 3) (ha : a ≠ d) (hb : b ≠ d) (hc : c ≠ d) :
    a = b ∨ a = c ∨ b = c := by omega

structure Touch (C : Finset (W n)) (q : W n) (i : Fin n) (x : W n) : Prop where
  mem : x ∈ C
  hit : x i = q i
  miss : ∀ j, j ≠ i → x j ≠ q j

theorem Touch.ne (hx : Touch C q i x) (hy : Touch C q j y) (hij : i ≠ j) : x ≠ y :=
  fun h => hy.miss i hij (h ▸ hx.hit)

def PairAt (C : Finset (W n)) (q : W n) (i : Fin n) : Prop :=
  ∃ x y, Touch C q i x ∧ Touch C q i y ∧ x ≠ y

noncomputable def dirs (C : Finset (W n)) (q : W n) : Finset (Fin n) := by
  classical
  exact univ.filter (PairAt C q)

@[simp] theorem mem_dirs : i ∈ dirs C q ↔ PairAt C q i := by
  classical
  simp [dirs]

theorem opposite (h : Trifferent C) (hx : Touch C q i x) (hy : Touch C q i y)
    (hne : x ≠ y) (hj : PairAt C q j) (hij : i ≠ j) : x j ≠ y j := by
  obtain ⟨z, _, hz, _⟩ := hj
  obtain ⟨k, hab⟩ := h x hx.mem y hy.mem z hz.mem hne (hx.ne hz hij) (hy.ne hz hij)
  by_cases hi : k = i
  · subst k; exact False.elim (hab.1 (hx.hit.trans hy.hit.symm))
  by_cases hkj : k = j
  · subst k; exact hab.1
  exact False.elim (three _ _ _ _ (hx.miss k hi) (hy.miss k hi) (hz.miss k hkj) hab)

theorem hole (h : Trifferent C) (hi : PairAt C q i) (hz : z ∈ C) :
    ∃ j, z j = q j := by
  obtain ⟨x, y, hx, hy, hne⟩ := hi
  by_contra! hn
  obtain ⟨j, hr⟩ := h x hx.mem y hy.mem z hz hne
    (fun e => hn i (e ▸ hx.hit)) (fun e => hn i (e ▸ hy.hit))
  by_cases he : j = i
  · subst j; exact hr.1 (hx.hit.trans hy.hit.symm)
  exact three _ _ _ _ (hx.miss j he) (hy.miss j he) (hn j) hr

theorem unique_touch (h : Trifferent C) (hx : Touch C q i x) (hy : Touch C q i y)
    (hz : Touch C q i z) (hne : x ≠ y) : z = x ∨ z = y := by
  by_contra! hn
  obtain ⟨k, hr⟩ := h x hx.mem y hy.mem z hz.mem hne (Ne.symm hn.1) (Ne.symm hn.2)
  by_cases he : k = i
  · subst k; exact hr.1 (hx.hit.trans hy.hit.symm)
  exact three _ _ _ _ (hx.miss k he) (hy.miss k he) (hz.miss k he) hr

end Contact399
