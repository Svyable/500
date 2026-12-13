import Exchange
import Rules

namespace Paving
open Finset
variable {α : Type*} [DecidableEq α] {G : Finset α → Prop}

private theorem push (f : Flex G) {x y z w : α} (g : G {x,y,z})
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) :
    G {w,y,z} ∨ G {w,x,z} := by
  have p := f g (show x ∈ ({x,y,z} : Finset α) by simp)
    (show y ∈ ({x,y,z} : Finset α) by simp) xy (show w ∉ ({x,y,z} : Finset α) by simp [wx,wy,wz])
  have ex : ({x,y,z} : Finset α).erase x = {y,z} := by
    ext a; simp; grind
  have ey : ({x,y,z} : Finset α).erase y = {x,z} := by
    ext a; simp; grind
  rwa [ex,ey] at p

private theorem join_bad (f : Flex G) {x u y z : α}
    (bad : ¬G {x,y,z}) (other : ¬G {u,y,z})
    (xu : x ≠ u) (xz : x ≠ z) (uz : u ≠ z)
    (yx : y ≠ x) (yu : y ≠ u) (yz : y ≠ z) : ¬G {x,u,z} := by
  intro g
  rcases push f g xu xz uz yx yu yz with h|h
  · rw [insert_comm] at h; exact other h
  · rw [insert_comm] at h; exact bad h

private theorem cover3 (f : Flex G) {x y z a b : α} (g : G {x,y,z})
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ax : a ≠ x) (ay : a ≠ y) (az : a ≠ z)
    (bx : b ≠ x) (by' : b ≠ y) (bz : b ≠ z) (ba : b ≠ a)
    (nx : ¬G {x,a,b}) (ny : ¬G {y,a,b}) (nz : ¬G {z,a,b}) : False := by
  have step (u : α) (uz : u ≠ z) (au : a ≠ u) (bu : b ≠ u)
      (nu : ¬G {u,a,b}) (h : G {a,u,z}) : False := by
    rw [show ({a,u,z} : Finset α) = {u,z,a} by ext; simp; tauto] at h
    rcases push f h uz (Ne.symm au) (Ne.symm az) bu bz ba with hz|hu
    · rw [show ({b,z,a} : Finset α) = {z,a,b} by ext; simp; tauto] at hz
      exact nz hz
    · rw [show ({b,u,a} : Finset α) = {u,a,b} by ext; simp; tauto] at hu
      exact nu hu
  rcases push f g xy xz yz ax ay az with h|h
  · exact step y yz ay by' ny h
  exact step x xz ax bx nx h

def nx (i : I) : I := match i.val with | 0 => 1 | 1 => 2 | _ => 0

theorem cyclic (i : I) : i ≠ nx i ∧ i ≠ nx (nx i) ∧ nx i ≠ nx (nx i) := by
  fin_cases i <;> decide

def tests (g : I → I → α) (H : I → Finset α → Prop) : Table :=
  fun m x y z => H m {g 0 x,g 1 y,g 2 z}

theorem turn_tests (g : I → I → α) (H : I → Finset α → Prop) (m d x y z : I) :
    turn (tests g H) m d x y z ↔ H m {g d x,g (nx d) y,g (nx (nx d)) z} := by
  fin_cases d
  · rfl
  · change H m {g 0 z,g 1 x,g 2 y} ↔ H m {g 1 x,g 2 y,g 0 z}
    rw [show ({g 0 z,g 1 x,g 2 y} : Finset α) = {g 1 x,g 2 y,g 0 z} by ext; simp; tauto]
  · change H m {g 0 y,g 1 z,g 2 x} ↔ H m {g 2 x,g 0 y,g 1 z}
    rw [show ({g 0 y,g 1 z,g 2 x} : Finset α) = {g 2 x,g 0 y,g 1 z} by ext; simp; tauto]

theorem test_rules (g : I → I → α) (H : I → Finset α → Prop)
    (inj : ∀ i, Function.Injective (g i))
    (apart : ∀ {i j}, i ≠ j → ∀ x y, g i x ≠ g j y)
    (f : ∀ i, Flex (H i)) (good : ∀ i, H i {g i 0,g i 1,g i 2}) :
    Rules (tests g H) := by
  constructor
  · intro d y z
    simp only [turn_tests]
    obtain ⟨de,dk,ek⟩ := cyclic d
    apply cover3 (f d) (good d)
    · exact (inj d).ne (by decide)
    · exact (inj d).ne (by decide)
    · exact (inj d).ne (by decide)
    · exact apart de.symm _ _
    · exact apart de.symm _ _
    · exact apart de.symm _ _
    · exact apart dk.symm _ _
    · exact apart dk.symm _ _
    · exact apart dk.symm _ _
    · exact apart ek.symm _ _
  · intro m d x y z u v xu yv
    simp only [turn_tests]
    intro a b c h
    obtain ⟨de,dk,ek⟩ := cyclic d
    have e := join_bad (f m) a b ((inj d).ne xu) (apart dk _ _) (apart dk _ _)
      (apart de.symm _ _) (apart de.symm _ _) (apart ek _ _)
    rw [insert_comm] at e c
    exact join_bad (f m) e c (apart de _ _) (apart dk _ _) (apart ek _ _)
      ((inj d).ne xu) (apart de _ _) (apart dk _ _) h
  · intro m d x u y v z w xu _ _
    simp only [turn_tests]
    intro a b c t h
    obtain ⟨de,dk,ek⟩ := cyclic d
    rw [Finset.pair_comm (g (nx d) y)] at a b
    have e := join_bad (f m) a b ((inj d).ne xu) (apart de _ _) (apart de _ _)
      (apart dk.symm _ _) (apart dk.symm _ _) (apart ek.symm _ _)
    have q := join_bad (f m) c t ((inj d).ne xu) (apart dk _ _) (apart dk _ _)
      (apart de.symm _ _) (apart de.symm _ _) (apart ek _ _)
    rw [show ({g d x,g d u,g (nx d) y} : Finset α) = {g (nx d) y,g d u,g d x}
      by ext; simp; tauto] at e
    rw [show ({g d x,g d u,g (nx (nx d)) w} : Finset α) = {g (nx (nx d)) w,g d u,g d x}
      by ext; simp; tauto] at q
    rw [show ({g d x,g (nx d) y,g (nx (nx d)) w} : Finset α) =
      {g (nx d) y,g (nx (nx d)) w,g d x} by ext; simp; tauto] at h
    exact join_bad (f m) e q (apart ek _ _) (apart de.symm _ _) (apart dk.symm _ _)
      (apart de _ _) (apart dk _ _) ((inj d).ne xu.symm) h

end Paving
