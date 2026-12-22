module
public import Profile

@[expose] public section

namespace Trifference.ThreeBlock.Profile
open Finset
set_option maxHeartbeats 800000
variable {W : Type} {m n : ℕ}

private theorem certify (g : W → Tag) (a : W → Fin m) (b : W → Fin n)
    (ok : ∀ x, Legal (left (g x)) (right (g x)) (hue (g x)))
    (ra : ∀ x y, a x = a y → left (g x) = left (g y))
    (rb : ∀ x y, b x = b y → right (g x) = right (g y))
    (ca : ∀ x y, a x = a y → hue (g x) = hue (g y) → x ≠ y → left (g x) (hue (g x)) = 2)
    (cb : ∀ x y, b x = b y → hue (g x) = hue (g y) → x ≠ y → right (g x) (hue (g x)) = 2)
    [Fintype W] : Separates univ a b (hue ∘ g) ∧ Faithful univ a b (hue ∘ g) := by
  have pa (x y z : W) (h : a x = a y) (e : hue (g x) = hue (g y))
      (u : x ≠ y) (v : x ≠ z) : b x ≠ b z := by
    intro f
    obtain ⟨one,only⟩ := (ok x).2.2.2.1 (ca x y h e u)
    have t := only (hue (g z)) (by rw [rb x z f]; exact (ok z).2.1)
    have := cb x z f t.symm v
    omega
  have pb (x y z : W) (h : b x = b y) (e : hue (g x) = hue (g y))
      (u : x ≠ y) (v : x ≠ z) : a x ≠ a z := by
    intro f
    obtain ⟨one,only⟩ := (ok x).2.2.2.2 (cb x y h e u)
    have t := only (hue (g z)) (by rw [ra x z f]; exact (ok z).1)
    have := ca x z f t.symm v
    omega
  have cross (x y z : W) (h : a x = a z) (f : b y = b z)
      (e : hue (g x) = hue (g y)) (v : x ≠ z) (w : y ≠ z) : False := by
    have t := (ok z).2.2.1 (hue (g x)) (by rw [← ra x z h]; exact (ok x).1)
      (by rw [e, ← rb y z f]; exact (ok y).2.1)
    exact pa z x y h.symm t.symm v.symm w.symm f.symm
  have pair (x y z : W) (u : x ≠ y) (v : x ≠ z) (w : y ≠ z)
      (e : hue (g x) = hue (g y)) : Apart a x y z ∨ Apart b x y z := by
    have p := pa x y z
    have q := pa y x z
    have r := pb x y z
    have s := pb y x z
    have t := pa x y y
    have d := cross x y z
    have d' := cross y x z
    unfold Apart
    grind
  constructor
  · intro x _ y _ z _ u v w
    have p := pair x y z u v w
    have q := pair x z y v u w.symm
    have r := pair y z x w u.symm v.symm
    simp only [Apart, Function.comp_apply] at p q r ⊢
    grind
  · intro x _ y _ h f e
    by_contra ne
    exact pa x y y h e ne ne f

/-- Every feasible integer table lifts. No consistency test between different
colors is needed after the two independent assignments. -/
theorem realize (x : Tag → ℕ) (h : Fits m n x) : Code m n (∑ e, x e) := by
  let E := Σ e, Fin (x e)
  have size : Fintype.card E = ∑ e, x e := by simp [E, Fintype.card_sigma]
  let iso := (Fintype.equivFinOfCardEq size).symm
  let g := fun w => (iso w).1
  have counts : count g = x := by
    funext e
    let equiv : {w // g w = e} ≃ {u : E // u.1 = e} :=
      { toFun := fun w => ⟨iso w.val,w.property⟩
        invFun := fun u => ⟨iso.symm u.val, by simp [g,u.property]⟩
        left_inv := fun w => by simp
        right_inv := fun u => by simp }
    let project : {u : E // u.1 = e} ≃ Fin (x e) :=
      { toFun := fun u => Fin.cast (congrArg x u.property) u.val.2
        invFun := fun j => ⟨⟨e,j⟩,rfl⟩
        left_inv := by rintro ⟨⟨a,j⟩,h'⟩; change a = e at h'; subst a; rfl
        right_inv := fun _ => rfl }
    exact (Fintype.card_congr (equiv.trans project)).trans (Fintype.card_fin _)
  obtain ⟨a,ra,ca⟩ := assign g left m (by rw [counts]; exact h.2.1)
  obtain ⟨b,rb,cb⟩ := assign g right n (by rw [counts]; exact h.2.2)
  have ok (w) := h.1 (g w) (Nat.ne_of_gt (Nat.zero_lt_of_lt (iso w).2.isLt))
  exact ⟨a,b,hue ∘ g,certify g a b ok ra rb ca cb⟩

end Trifference.ThreeBlock.Profile
