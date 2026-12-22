import Lean

namespace ErdosGen.PrefixSeam

variable {α : Type}

def Prefix (a b : List α) : Prop := ∃ tail, b = a ++ tail

def Comparable (a b : List α) : Prop := Prefix a b ∨ Prefix b a

def GoodAt (d : Nat) (a b : List α) : Prop :=
  d ≤ a.length ∧ d ≤ b.length ∧ Comparable a b

inductive Walk {V : Type} (R : V → V → Prop) : V → V → Prop
  | nil (x : V) : Walk R x x
  | step {x y z : V} : R x y → Walk R y z → Walk R x z

theorem prefix_conservation_edge {a b : List α} {d : Nat}
    (h : GoodAt d a b) : a.take d = b.take d := by
  rcases h.2.2 with ⟨t,e⟩ | ⟨t,e⟩
  · rw [e,List.take_append_of_le_length h.1]
  · rw [e,List.take_append_of_le_length h.2.1]

theorem prefix_conservation_walk {V : Type} {R : V → V → Prop}
    (p : V → List α) {d : Nat} {a b : V} (hw : Walk R a b)
    (hg : ∀ x y, R x y → GoodAt d (p x) (p y)) :
    (p a).take d = (p b).take d := by
  induction hw with
  | nil => rfl
  | step he hw hi => exact (prefix_conservation_edge (hg _ _ he)).trans hi

/-- A branch switch forces an actual shallow/comparability obstruction
on the chain, not merely an unlocalized change in endpoint labels. -/
theorem seam_forces_bad_edge {V : Type} {R : V → V → Prop}
    (p : V → List α) {d : Nat} {a b : V} (hw : Walk R a b)
    (hn : (p a).take d ≠ (p b).take d) :
    ∃ x y, R x y ∧ ¬ GoodAt d (p x) (p y) := by
  classical
  induction hw with
  | nil => exact False.elim (hn rfl)
  | @step x y z he hw hi =>
      by_cases h : GoodAt d (p x) (p y)
      · exact hi (fun hy => hn ((prefix_conservation_edge h).trans hy))
      · exact ⟨x,y,he,h⟩

theorem prefix_of_take_eq {a b : List α} (h : b.take a.length = a) : Prefix a b :=
  ⟨b.drop a.length, calc
    b = b.take a.length ++ b.drop a.length := (List.take_append_drop _ _).symm
    _ = a ++ b.drop a.length := congrArg (fun x => x ++ b.drop a.length) h⟩

/-- If a shortest label participates in good walks to every label,
it is a common trunk. This does NOT imply a single active interval covers
the whole domain. -/
theorem shortest_label_is_trunk {V : Type} {R : V → V → Prop}
    (p : V → List α) (a b : V) (hw : Walk R a b)
    (hg : ∀ x y, R x y → GoodAt (p a).length (p x) (p y)) :
    Prefix (p a) (p b) := by
  apply prefix_of_take_eq
  rw [← prefix_conservation_walk p hw hg,List.take_length]

/-- The descendant sets of incomparable paths are disjoint, even when
the paths have unequal depth. -/
theorem comparable_of_common_extension {a b c : List α}
    (ha : Prefix a c) (hb : Prefix b c) : Comparable a b := by
  rcases ha with ⟨u,hu⟩
  rcases hb with ⟨v,hv⟩
  rcases Nat.le_total a.length b.length with h|h
  · left
    apply prefix_of_take_eq
    have hc : c.take a.length = a := by rw [hu,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
    rwa [hv,List.take_append_of_le_length h] at hc
  · right
    apply prefix_of_take_eq
    have hc : c.take b.length = b := by rw [hv,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
    rwa [hu,List.take_append_of_le_length h] at hc

theorem incomparable_descendants_disjoint {a b : List α}
    (h : ¬ Comparable a b) : ¬ ∃ c, Prefix a c ∧ Prefix b c := by
  rintro ⟨c,ha,hb⟩
  exact h (comparable_of_common_extension ha hb)

#print axioms seam_forces_bad_edge
#print axioms shortest_label_is_trunk
#print axioms incomparable_descendants_disjoint
end ErdosGen.PrefixSeam
