import Init

namespace SpiderFive

-- Row coordinates run from the hub's neighbour to the leaf.
structure Row where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

def atD (x : Row) (d : Fin 5) :=
  match d.val with
  | 0 => x.a
  | 1 => x.b
  | 2 => x.c
  | 3 => x.d
  | _ => x.e

def gap (x y : Nat) := x - y + (y - x)
def edges (r : Nat) (x : Row) : Row :=
  ⟨gap r x.a, gap x.a x.b, gap x.b x.c, gap x.c x.d, gap x.d x.e⟩

abbrev Rows := Nat → Row

def Unique (k : Nat) (f : Rows) : Prop :=
  ∀ i j, i < k → j < k → ∀ d e, atD (f i) d = atD (f j) e → i = j ∧ d = e

structure Graceful (k r : Nat) (f : Rows) : Prop where
  hub : r ≤ 5*k
  vertex : ∀ i, i < k → ∀ d, atD (f i) d ≤ 5*k ∧ atD (f i) d ≠ r
  weight : ∀ i, i < k → ∀ d, 0 < atD (edges r (f i)) d ∧ atD (edges r (f i)) d ≤ 5*k
  labels : Unique k f
  weights : Unique k (fun i => edges r (f i))

-- Rofa's alternating blocks.
def base (k i : Nat) : Row :=
  ⟨5*k-5*i, 5*i+1, 5*k-5*i-1, 5*i+2, 5*k-5*i-2⟩

set_option maxHeartbeats 4000000

theorem five {p : Fin 5 → Prop} (a : p ⟨0, by decide⟩) (b : p ⟨1, by decide⟩) (c : p ⟨2, by decide⟩)
    (d : p ⟨3, by decide⟩) (e : p ⟨4, by decide⟩) : ∀ x, p x := by
  intro x
  have h : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
  rcases h with h|h|h|h|h <;> subst x <;> assumption

theorem start (k : Nat) : Graceful k 0 (base k) where
  hub := by omega
  vertex := by
    intro i hi
    apply five <;> simp [base, atD] <;> omega
  weight := by
    intro i hi
    apply five <;> simp [base, edges, gap, atD] <;> omega
  labels := by
    intro i j hi hj
    apply five <;> apply five <;> simp [base, atD] <;> omega
  weights := by
    intro i j hi hj
    apply five <;> apply five <;> simp [base, edges, gap, atD] <;> omega
