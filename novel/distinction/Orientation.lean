import Five
set_option autoImplicit false
namespace Difference
variable {X : Type} {L : List X} {E : X → X → Prop}

-- An isometry of the table that preserves the inventory, including its
-- multiplicities if present. No assumption that the map respects arrows.
def pull (R : X → X → Prop) (f : X → X) (x y : X) := R (f x) (f y)

theorem relabel_loss (f : X → X) (perm : (L.map f).Perm L) (p q : X → Prop) :
    loss L (fun u => p (f u)) (fun u => q (f u)) = loss L p q := by
  let pred := fun u => p u ∧ ¬ q u
  have a := (perm.map (fun u => @ite Nat (pred u) (Classical.propDecidable _) 1 0)).sum_nat
  simpa only [List.map_map, Function.comp_def, loss,count] using a

theorem relabel_metric (R : X → X → Prop) (f : X → X) (perm : (L.map f).Perm L)
    (x y : X) : dist L (pull R f) x y = dist L R (f x) (f y) := by
  have i := relabel_loss f perm (past R (f x)) (past R (f y))
  have j := relabel_loss f perm (past R (f y)) (past R (f x))
  have u := relabel_loss f perm (R (f x)) (R (f y))
  have v := relabel_loss f perm (R (f y)) (R (f x))
  unfold dist deficit
  rw [← i, ← j, ← u, ← v]
  rfl

theorem global_orientation (all : Covers L) (conn : Connected (Extended (dist L (Path E))))
    (f : X → X) (perm : (L.map f).Perm L)
    (iso : ∀ u v, dist L (Path E) (f u) (f v) = dist L (Path E) u v) :
    (∀ x y, Path E (f x) (f y) ↔ Path E x y) ∨
    (∀ x y, Path E (f x) (f y) ↔ Path E y x) := by
  let F := pull (Path E) f
  have c : Path F = F := closure_eq F (fun _ => .stay) (fun _ _ _ a b => Path.join a b)
  have d : dist L (Path E) = dist L (Path F) := by
    rw [c]
    funext x y
    exact (iso x y).symm.trans (relabel_metric _ f perm x y).symm
  rcases (extended_rigidity all conn).mp d with a|a
  · left
    intro x y
    have e := congrFun (congrFun (a.trans c) x) y
    exact iff_of_eq e.symm
  · right
    intro x y
    rw [c] at a
    exact iff_of_eq (congrFun (congrFun a y) x).symm

-- A single preserved strict comparison rules out the reversing branch.
theorem fixed_sign (all : Covers L) (conn : Connected (Extended (dist L (Path E))))
    (f : X → X) (perm : (L.map f).Perm L)
    (iso : ∀ u v, dist L (Path E) (f u) (f v) = dist L (Path E) u v)
    (x y : X) (pin : Path E (f x) (f y)) (no : ¬ Path E y x) :
    ∀ u v, Path E (f u) (f v) ↔ Path E u v := by
  rcases global_orientation all conn f perm iso with h|h
  · exact h
  · exact False.elim (no ((h x y).mp pin))

end Difference
