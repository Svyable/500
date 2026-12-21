import Init

/- Binary rooted trees with empty child slots. The order of the two slots
is forgotten by Iso. Each nonempty node contributes one vertex. -/
namespace PathTwins
inductive Tree where
  | empty
  | node (left right : Tree)
open Tree

def size : Tree → Nat
  | empty => 0
  | node l r => size l + size r + 1

def Iso : Tree → Tree → Prop
  | empty, empty => True
  | node l r, node u v => (Iso l u ∧ Iso r v) ∨ (Iso l v ∧ Iso r u)
  | _, _ => False

theorem isoSize {s t : Tree} (h : Iso s t) : size s = size t := by
  induction s generalizing t with
  | empty => cases t <;> simp_all [Iso, size]
  | node l r il ir =>
    cases t with
    | empty => exact False.elim h
    | node u v =>
      simp only [size]
      rcases h with ⟨a,b⟩ | ⟨a,b⟩
      · rw [il a, ir b]
      · rw [il a, ir b, Nat.add_comm (size v)]

def centered : Tree → Prop
  | empty => False
  | node l r => 2 * size l < size (node l r) ∧ 2 * size r < size (node l r)

/-- Current order and the two child orders, including zero for absent children. -/
abbrev Label := Nat × Nat × Nat
def label (l r : Tree) : Label :=
  (size (node l r), min (size l) (size r), max (size l) (size r))

/-- Sum any test over the multiset of paths from the root to each vertex.
Taking the indicator of a single word gives its exact multiplicity. -/
def paths : Tree → (List Label → Nat) → Nat
  | empty, _ => 0
  | node l r, f =>
    f [label l r] + paths l (fun w => f (label l r :: w)) +
      paths r (fun w => f (label l r :: w))

def Same (s t : Tree) : Prop := size s = size t ∧ ∀ f, paths s f = paths t f

theorem join {l r u v : Tree} (a : Same l u) (b : Same r v) :
    Same (node l r) (node u v) := by
  have e : label l r = label u v := by simp only [label, size, a.1, b.1]
  constructor
  · simp only [size, a.1, b.1]
  · intro f
    simp only [paths, e, a.2, b.2]

def leaf := node empty empty
def seed : Bool → Tree
  | false => node leaf leaf
  | true => node (node leaf empty) empty

theorem seedSize (i : Bool) : size (seed i) = 3 := by cases i <;> rfl

theorem seedRead (i j : Bool) (h : Iso (seed i) (seed j)) : i = j := by
  cases i <;> cases j <;> simp_all [seed, leaf, Iso]

def pair (i j : Bool) := node (seed i) (seed j)
def gadget : Bool → Tree
  | false => node (pair false false) (pair true true)
  | true => node (pair false true) (pair false true)

theorem gadgetSize (i : Bool) : size (gadget i) = 15 := by cases i <;> rfl

theorem pairRead {a b c d : Bool} (h : Iso (pair a b) (pair c d)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases h with ⟨p,q⟩ | ⟨p,q⟩
  · exact .inl ⟨seedRead _ _ p, seedRead _ _ q⟩
  · exact .inr ⟨seedRead _ _ p, seedRead _ _ q⟩

theorem gadgetRead (i j : Bool) (h : Iso (gadget i) (gadget j)) : i = j := by
  cases i <;> cases j <;> try rfl
  all_goals
    simp only [gadget, Iso] at h
    rcases h with ⟨p,_⟩ | ⟨p,_⟩ <;> have e := pairRead p <;> simp at e

theorem switch (f : List Label → Nat) : paths (gadget false) f = paths (gadget true) f := by
  simp only [gadget, pair, paths, label, size, seedSize]
  ac_rfl

theorem hidden (i j : Bool) : Same (gadget i) (gadget j) := by
  refine ⟨by rw [gadgetSize, gadgetSize], ?_⟩
  intro f
  cases i <;> cases j <;> first | rfl | exact switch f | exact (switch f).symm

/-- The first child encodes the current bit. The second continues the arm. -/
def arm (tag : Bool) : (k : Nat) → (Fin k → Bool) → Tree
  | 0, _ => seed tag
  | k+1, x => node (gadget (x 0)) (arm tag k (fun i => x i.succ))

theorem armSize (tag : Bool) (k : Nat) (x : Fin k → Bool) :
    size (arm tag k x) = 16*k + 3 := by
  induction k with
  | zero => exact seedSize tag
  | succ k ih => rw [arm, size, gadgetSize, ih]; omega

theorem armRead (p q : Bool) (k : Nat) (x y : Fin k → Bool)
    (h : Iso (arm p k x) (arm q k y)) : p = q ∧ x = y := by
  induction k with
  | zero => exact ⟨seedRead p q h, funext fun i => Fin.elim0 i⟩
  | succ k ih =>
    rw [arm, arm, Iso] at h
    rcases h with ⟨a,b⟩ | ⟨a,_⟩
    · obtain ⟨tags,tail⟩ := ih _ _ b
      refine ⟨tags, funext ?_⟩
      intro i
      refine Fin.cases (gadgetRead _ _ a) ?_ i
      intro j
      exact congrFun tail j
    · have e := isoSize a
      rw [gadgetSize, armSize] at e
      omega

theorem armSame (p : Bool) (k : Nat) (x y : Fin k → Bool) :
    Same (arm p k x) (arm p k y) := by
  induction k with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ k ih => exact join (hidden _ _) (ih _ _)

abbrev Code (k : Nat) := Fin k → Bool × Bool

def build (k : Nat) (x : Code k) :=
  node (arm false k (fun i => (x i).1)) (arm true k (fun i => (x i).2))

theorem readCode (k : Nat) (x y : Code k) (h : Iso (build k x) (build k y)) : x = y := by
  unfold build at h
  rw [Iso] at h
  rcases h with ⟨a,b⟩ | ⟨a,_⟩
  · have l := (armRead _ _ _ _ _ a).2
    have r := (armRead _ _ _ _ _ b).2
    funext i
    exact Prod.ext (congrFun l i) (congrFun r i)
  · have e := (armRead _ _ _ _ _ a).1
    contradiction

/-- Four choices per level. No hypothesis on k or the input words. -/
theorem exponential (k : Nat) :
    ∃ T : Code k → Tree,
      (∀ x, size (T x) = 32*k + 7 ∧ centered (T x)) ∧
      (∀ x y f, paths (T x) f = paths (T y) f) ∧
      (∀ x y, Iso (T x) (T y) → x = y) := by
  refine ⟨build k, ?_, ?_, readCode k⟩
  · intro x
    simp only [build, centered, size, armSize]
    omega
  · intro x y
    unfold build
    exact (join (armSame false k _ _) (armSame true k _ _)).2

end PathTwins
#print axioms PathTwins.exponential
