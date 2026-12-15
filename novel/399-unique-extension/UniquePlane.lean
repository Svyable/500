import Boundary

/-! Logical consequences of the finite unique-extension predicate.
The exhaustive check of the predicate is separate from this reduction. -/
namespace TernaryDensity.Extension
open Plane
abbrev Label := Fin 5
abbrev Col := Fin 11

/-- Five disjoint translates, each injectively parametrized by a plane. -/
def Frame (f : Label → Word Col) (v : Point → Word Col) : Prop :=
  (∀ x y i, v (diff x y) i = v x i - v y i) ∧
    ∀ a x b y, word f v a x = word f v b y → a=b ∧ x=y

def pick (t : Bool) (j : Fin 4) : Label :=
  if j = 3 then (if t then 4 else 3) else ⟨j.val,by omega⟩

def full (f : Label → Word Col) (v : Point → Word Col) (t : Bool) : Prop :=
  Good (fun j => f (pick t j)) v (fun _ _ => true)

/-- A triple of disjoint parallel planes has at most one completing
fourth parallel plane. This is the input checked by the finite census. -/
def UniqueFourth : Prop :=
  ∀ f v, Frame f v → full f v false → full f v true → False

variable {f : Label → Word Col} {v : Point → Word Col}
variable {p : Label → Point → Bool}
abbrev n (p : Label → Point → Bool) := size plane p

private theorem lift (aff : Frame f v) (good : Good f v p) (m : Nat)
    (big : 6 < m) (first : ∀ c : Label, c.val < 3 → m ≤ n p c)
    (t : Bool) (extra : 18 < 2*m + n p (pick t 3)) : full f v t := by
  let q := fun j => p (pick t j)
  have selected : Good (fun j => f (pick t j)) v q := fun i x j y k z =>
    good (pick t i) x (pick t j) y (pick t k) z
  apply completion _ _ plane diff aff.1 left right q selected
  · exact (show ∀ x : Fin 4, ∃ y, x ≠ y by decide)
  intro a b ne
  have bound (i : Fin 4) (hi : i ≠ 3) : m ≤ n p (pick t i) := by
    apply first
    simp [pick,hi]
    omega
  change 2 * plane.length < 2 * n p (pick t a) + n p (pick t b) ∨
         2 * plane.length < 2 * n p (pick t b) + n p (pick t a)
  rw [enumeration.1]
  by_cases ha : a = 3
  · subst a
    have := bound b (Ne.symm ne)
    exact Or.inr (by omega)
  have := bound a ha
  by_cases hb : b = 3
  · subst b; exact Or.inl (by omega)
  have := bound b hb
  omega

/-- If three occupancies are at least m ≥ 7, at most one further
occupancy can be above 18 - 2m. -/
theorem two_extra (unique : UniqueFourth) (aff : Frame f v) (good : Good f v p)
    (m : Nat) (big : 6 < m) (first : ∀ c : Label, c.val < 3 → m ≤ n p c) :
    2*m+n p 3 ≤ 18 ∨ 2*m+n p 4 ≤ 18 := by
  apply Classical.byContradiction
  intro h
  exact unique f v aff (lift aff good m big first false
    (Nat.lt_of_not_ge (fun e => h (Or.inl e))))
    (lift aff good m big first true (Nat.lt_of_not_ge (fun e => h (Or.inr e))))

/-- Two occupied additional cosets cannot both occur alongside three
complete parallel planes. Each additional occupancy may be a singleton. -/
theorem three_full (unique : UniqueFourth) (aff : Frame f v) (good : Good f v p)
    (first : ∀ c : Label, c.val < 3 → n p c = 9) :
    n p 3 = 0 ∨ n p 4 = 0 := by
  have := two_extra unique aff good 9 (by decide) (fun c h => Nat.le_of_eq (first c h).symm)
  omega

/-- A 37-word trifferent code cannot be supported on five parallel
planes. Label the three largest selections first, with the third smallest
among these three. -/
theorem five_cap (unique : UniqueFourth) (aff : Frame f v) (good : Good f v p)
    (first : ∀ c : Label, c.val < 3 → n p 2 ≤ n p c)
    (small : n p 3 ≤ n p 2 ∧ n p 4 ≤ n p 2) :
    n p 0 + n p 1 + n p 2 + n p 3 + n p 4 ≤ 36 := by
  have cap (c : Label) : n p c ≤ 9 :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq enumeration.1)
  have h0 := cap 0
  have h1 := cap 1
  by_cases h : 6 < n p 2
  · have := two_extra unique aff good _ h first
    omega
  omega

end TernaryDensity.Extension

#print axioms TernaryDensity.Extension.two_extra
#print axioms TernaryDensity.Extension.three_full
#print axioms TernaryDensity.Extension.five_cap
