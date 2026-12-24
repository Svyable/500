module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

namespace Trifference.ThreeBlock
open Finset
variable {W A B C : Type*}

def Apart (a : W → A) (x y z : W) : Prop :=
  a x ≠ a y ∧ a x ≠ a z ∧ a y ≠ a z

def Separates (s : Finset W) (a : W → A) (b : W → B) (c : W → C) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z →
    Apart a x y z ∨ Apart b x y z ∨ Apart c x y z

def Faithful (s : Finset W) (a : W → A) (b : W → B) (c : W → C) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, a x = a y → b x = b y → c x = c y → x = y

namespace LayerBook

-- Universe names match the solution's declarations, which Comparator checks verbatim.
section
universe u_3

/-- The `k`-element subsets of the palette. -/
abbrev Layer (C : Type u_3) (k : ℕ) := {s : Finset C // s.card = k}

/-- Row alphabet: `u` copies of the `(d-1)`-layer and `v` copies of the `d`-layer. -/
abbrev MixRows (C : Type u_3) (d u v : ℕ) :=
  (Fin u × Layer C (d-1)) ⊕ (Fin v × Layer C (d+1-1))

/-- Column alphabet: `u` copies of the `(r-1)`-layer and `v` copies of the `(r-2)`-layer. -/
abbrev MixCols (C : Type u_3) (r u v : ℕ) :=
  (Fin u × Layer C (r-1)) ⊕ (Fin v × Layer C (r-1-1))

end

/-- Adjacent-layer maximum. For a palette of size `q`, an adjacent pair
`r + d = q + 1` with `r(r-1) ≥ r+d` and `d(d+1) ≥ r+d`, and any nonzero
mixture `u, v`, the largest number of distinct words in
rows × columns × palette such that every three distinct words have a
coordinate with three distinct symbols is
`u·r·C(q,d-1) + v·(r-1)·C(q,d)`. -/
theorem exact_mixture_closed [Fintype C] (r d u v : ℕ)
    (hr : 2≤r) (hd : 2≤d) (hs : r+d=Fintype.card C+1)
    (wr : r+d≤r*(r-1)) (wd : r+d≤d*(d+1)) (mix : 0<u+v) :
    IsGreatest {N : ℕ | ∃ (a : Fin N → MixRows C d u v)
      (b : Fin N → MixCols C r u v) (c : Fin N → C),
      Separates univ a b c ∧ Faithful univ a b c}
      (u*(r*(Fintype.card C).choose (d-1))+
        v*((r-1)*(Fintype.card C).choose d)) := by
  sorry

end LayerBook
end Trifference.ThreeBlock
