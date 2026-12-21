import PathTwins

namespace PathTwins
open Tree
set_option maxHeartbeats 5000000

def hit (i j : Nat) : Nat := if i = j then 1 else 0

/- At a subtree the incoming edge is eligible. At the whole tree we
remove this fictitious edge again. Orders refer to the original tree. -/
def one (i : Nat) : Tree → Nat
  | empty => 0
  | node l r => hit i (size (node l r)) + one i l + one i r

/-- Ordered choices of inner order i strictly inside outer order j. -/
def inside (i j : Nat) : Tree → Nat
  | empty => 0
  | node l r => inside i j l + inside i j r +
      hit j (size (node l r)) * (one i l + one i r)

/-- Ordered choices of incomparable edges of orders i and j. -/
def apart (i j : Nat) : Tree → Nat
  | empty => 0
  | node l r => apart i j l + apart i j r +
      one i l * one j r + one i r * one j l

structure Counts (u v : Tree) : Prop where
  order : size u = size v
  single : ∀ i, one i u = one i v
  chain : ∀ i j, inside i j u = inside i j v
  disjoint : ∀ i j, apart i j u = apart i j v

theorem countsJoin {l r u v : Tree} (a : Counts l u) (b : Counts r v) :
    Counts (node l r) (node u v) := by
  constructor <;> intros <;>
    simp only [one, inside, apart, size, a.order, b.order, a.single, b.single,
      a.chain, b.chain, a.disjoint, b.disjoint]

theorem swapCounts : Counts (gadget false) (gadget true) := by
  constructor
  · rfl
  · intro i
    simp only [gadget, pair, one, size, seedSize]
    ac_rfl
  · intro i j
    simp only [gadget, pair, inside, one, size, seedSize, Nat.mul_add]
    ac_rfl
  · intro i j
    simp only [gadget, pair, apart, one, size, seedSize, Nat.mul_add, Nat.add_mul]
    ac_rfl

theorem countsGadget (x y : Bool) : Counts (gadget x) (gadget y) := by
  cases x <;> cases y
  · exact ⟨rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  · exact swapCounts
  · exact ⟨swapCounts.order.symm,fun i => (swapCounts.single i).symm,
      fun i j => (swapCounts.chain i j).symm,fun i j => (swapCounts.disjoint i j).symm⟩
  · exact ⟨rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem countsArm (p : Bool) (k : Nat) (x y : Fin k → Bool) :
    Counts (arm p k x) (arm p k y) := by
  induction k with
  | zero => exact ⟨rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ k ih => exact countsJoin (countsGadget _ _) (ih _ _)

/-- Counts below the root, with the fictitious edge excluded. -/
def deck (t : Tree) (i j : Nat) : Nat × Nat × Nat :=
  (one i t - hit i (size t),
   inside i j t - hit j (size t) * (one i t - hit i (size t)),
   apart i j t)

theorem cutTwins (k : Nat) :
    ∃ T : Code k → Tree,
      (∀ x, size (T x) = 32*k + 7 ∧ centered (T x)) ∧
      (∀ x y f, paths (T x) f = paths (T y) f) ∧
      (∀ x y i j, deck (T x) i j = deck (T y) i j) ∧
      (∀ x y, Iso (T x) (T y) → x = y) := by
  refine ⟨build k, ?_, ?_, ?_, readCode k⟩
  · intro x
    simp only [build, centered, size, armSize]
    omega
  · intro x y
    unfold build
    exact (join (armSame false k _ _) (armSame true k _ _)).2
  · intro x y i j
    have e : Counts (build k x) (build k y) := by
      unfold build
      exact countsJoin (countsArm false k _ _) (countsArm true k _ _)
    simp only [deck, e.order, e.single, e.chain, e.disjoint]

end PathTwins
#print axioms PathTwins.cutTwins
