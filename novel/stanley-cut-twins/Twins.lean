import Init
namespace CutTwins
set_option maxHeartbeats 3000000

inductive Tree where
  | leaf
  | fork (a b : Tree)
open Tree

def size : Tree → Nat
  | leaf => 1
  | fork a b => size a + size b + 1

/-- Rooted isomorphism, allowing either order at every fork. -/
def iso : Tree → Tree → Prop
  | leaf, leaf => True
  | fork a b, fork c d => (iso a c ∧ iso b d) ∨ (iso a d ∧ iso b c)
  | _, _ => False

def total : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | n+1, f => total n f + f (n+1)

theorem mapSum {f g : Nat → Nat} (n : Nat) (h : ∀ i, i ≤ n → f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => exact h 0 (by omega)
  | succ n ih =>
    rw [total, total, ih (fun i hi => h i (by omega)), h (n+1) (by omega)]

theorem balance {f g h : Nat → Nat} (n : Nat)
    (e : ∀ i, i ≤ n → f i + g i = h i + h i) :
    total n f + total n g = total n h + total n h := by
  induction n with
  | zero => exact e 0 (by omega)
  | succ n ih =>
    have := ih (fun i hi => e i (by omega))
    have := e (n+1) (by omega)
    simp only [total]
    omega

abbrev Sig := Nat → Nat → Nat

/-- Keep the child edge, or cut it and independently colour the child. -/
def edge (m : Nat) (x : Sig) (c : Nat) : Nat → Nat
  | 0 => x c 0
  | k+1 => x c (k+1) + total m (fun j => x j k)

def term (x y : Nat → Nat) (i j : Nat) :=
  x i * y j + y i * x j

def join (m : Nat) (w : Nat → Nat) (x y : Sig) : Sig :=
  fun c k => w c * total k (fun i => term (edge m x c) (edge m y c) i (k-i))

/-- Colour each component independently in 0,...,m. Fix root colour c.
A vertex of colour j contributes w j. Count both orders at each fork. -/
def score (m : Nat) (w : Nat → Nat) : Tree → Sig
  | leaf => fun c k => if k = 0 then w c else 0
  | fork a b => join m w (score m w a) (score m w b)

def Near (r : Nat) (x y : Sig) := ∀ c k, k < r → x c k = y c k
def Mid (r : Nat) (x y z : Sig) :=
  ∀ c k, k < r → x c k + y c k = z c k + z c k

variable {r m : Nat} {x y z : Sig} {w : Nat → Nat}

theorem edgeNear (e : Near r x y) (c k : Nat) (hk : k < r) :
    edge m x c k = edge m y c k := by
  cases k with
  | zero => exact e c 0 hk
  | succ k =>
    simp only [edge, e c (k+1) hk]
    exact congrArg (_ + ·) (mapSum m (fun j _ => e j k (by omega)))

theorem edgeMid (e : Mid r x y z) (c k : Nat) (hk : k < r) :
    edge m x c k + edge m y c k = edge m z c k + edge m z c k := by
  cases k with
  | zero => exact e c 0 hk
  | succ k =>
    have a := e c (k+1) hk
    have b := balance (f := fun j => x j k) (g := fun j => y j k)
      (h := fun j => z j k) m (fun j _ => e j k (by omega))
    simp only [edge]
    omega

theorem joinNear {u v : Sig} (e : Near r x y) (f : Near r u v) :
    Near r (join m w x u) (join m w y v) := by
  intro c k hk
  unfold join
  apply congrArg
  apply mapSum
  intro i hi
  simp only [term, edgeNear (m := m) e c i (by omega),
    edgeNear (m := m) e c (k-i) (by omega), edgeNear (m := m) f c i (by omega),
    edgeNear (m := m) f c (k-i) (by omega)]

theorem midpoint (e : Near r x y) :
    Mid (2*r) (join m w x x) (join m w y y) (join m w x y) := by
  intro c k hk
  unfold join
  rw [← Nat.mul_add, ← Nat.mul_add]
  apply congrArg
  apply balance
  intro i hi
  unfold term
  by_cases a : i < r
  · rw [edgeNear (m := m) e c i a]
    omega
  · rw [edgeNear (m := m) e c (k-i) (by omega)]
    omega

theorem liftNear (a : Near r x z) (b : Near r y z) (e : Mid (2*r) x y z) :
    Near (2*r) (join m w x y) (join m w z z) := by
  intro c k hk
  unfold join
  apply congrArg
  apply mapSum
  intro i hi
  unfold term
  by_cases low : i < r
  · rw [edgeNear (m := m) a c i low, edgeNear (m := m) b c i low,
      ← Nat.mul_add, ← Nat.mul_add, edgeMid (m := m) (x := y) (y := x) (z := z)
        (fun d l hl => (Nat.add_comm _ _).trans (e d l hl)) c (k-i) (by omega)]
  · have small : k-i < r := by omega
    rw [edgeNear (m := m) a c (k-i) small, edgeNear (m := m) b c (k-i) small,
      ← Nat.add_mul, ← Nat.add_mul, edgeMid (m := m) e c i (by omega)]

def seedA := fork (fork leaf leaf) (fork leaf leaf)
def seedB := fork leaf (fork leaf (fork leaf leaf))

def twins : Nat → Tree × Tree
  | 0 => (seedA,seedB)
  | n+1 =>
    let (a,b) := twins n
    (fork (fork a a) (fork b b), fork (fork a b) (fork a b))

theorem twinsNear (n : Nat) :
    Near (2^n) (score m w (twins n).1) (score m w (twins n).2) := by
  induction n with
  | zero =>
    intro c k hk
    have : k = 0 := by omega
    subst k
    simp only [twins, seedA, seedB, score, join, total, term, edge, Nat.sub_zero, if_true]
    simp only [← Nat.two_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^n)]
    simp only [twins, score]
    exact liftNear (joinNear (fun _ _ _ => rfl) ih)
      (joinNear (fun c k hk => (ih c k hk).symm) (fun _ _ _ => rfl)) (midpoint ih)

theorem twinsSize (n : Nat) :
    size (twins n).1 + 1 = 8 * 4^n ∧ size (twins n).2 + 1 = 8 * 4^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [twins, size, Nat.pow_succ]
    omega

theorem twinsApart (n : Nat) : ¬ iso (twins n).1 (twins n).2 := by
  induction n with
  | zero => simp [twins, seedA, seedB, iso]
  | succ n ih => simp [twins, iso, ih]

theorem isoSize {a b : Tree} (e : iso a b) : size a = size b := by
  induction a generalizing b with
  | leaf => cases b <;> simp_all [iso, size]
  | fork l r il ir =>
    cases b with
    | leaf => exact False.elim e
    | fork u v =>
      simp only [size]
      rcases e with ⟨h,g⟩ | ⟨h,g⟩
      · rw [il h,ir g]
      · rw [il h,ir g,Nat.add_comm (size v)]

def bit (n : Nat) (b : Bool) := if b then (twins n).1 else (twins n).2

def chain (n : Nat) : List Bool → Tree
  | [] => fork (bit n true) (bit n true)
  | b::bs => fork (bit n b) (chain n bs)

def encode (n : Nat) (bs : List Bool) := fork (chain n bs) (chain n bs)

theorem bitSize (n : Nat) (b : Bool) : size (bit n b) + 1 = 8 * 4^n := by
  cases b
  · exact (twinsSize n).2
  · exact (twinsSize n).1

theorem chainSize (n : Nat) (bs : List Bool) :
    size (chain n bs) + 1 = (bs.length + 2) * (8 * 4^n) := by
  induction bs with
  | nil =>
    simp only [chain, size, List.length_nil, Nat.zero_add]
    have := bitSize n true
    omega
  | cons b bs ih =>
    simp only [chain, size, List.length_cons]
    rw [show bs.length+1+2 = bs.length+2+1 by omega, Nat.succ_mul]
    have := bitSize n b
    omega

theorem chainLong (n : Nat) (b : Bool) (bs : List Bool) :
    size (bit n b) < size (chain n bs) := by
  have h := bitSize n b
  cases bs with
  | nil =>
    simp only [chain, size]
    have := bitSize n true
    omega
  | cons a as' =>
    simp only [chain, size]
    have := bitSize n a
    omega

theorem bitApart {n : Nat} {a b : Bool} (e : iso (bit n a) (bit n b)) : a = b := by
  cases a <;> cases b
  · rfl
  · cases n with
    | zero => simp [bit, twins, seedA, seedB, iso] at e
    | succ n =>
      have h : ¬ iso (twins n).2 (twins n).1 := by
        clear e
        induction n with
        | zero => simp [twins, seedA, seedB, iso]
        | succ n ih => simp [twins, iso, ih]
      simp [bit, twins, iso, h] at e
  · exact False.elim (twinsApart n e)
  · rfl

theorem decode {n : Nat} {a b : List Bool} (len : a.length = b.length)
    (e : iso (chain n a) (chain n b)) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [chain, iso] at e
      rcases e with ⟨h,g⟩ | ⟨h,_⟩
      · rw [bitApart h, ih len g]
      · have := isoSize h
        have := chainLong n x ys
        omega

theorem chainNear (n : Nat) {a b : List Bool} (len : a.length = b.length) :
    Near (2^n) (score m w (chain n a)) (score m w (chain n b)) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact fun _ _ _ => rfl
    | cons => simp at len
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [chain, score]
      apply joinNear _ (ih len)
      cases x <;> cases y
      · exact fun _ _ _ => rfl
      · exact fun c k hk => (twinsNear (m := m) (w := w) n c k hk).symm
      · exact twinsNear n
      · exact fun _ _ _ => rfl

/-- Every binary word of the same length yields a different tree of
the same size and with identical weighted cut counts below 2^n. -/
theorem exponential (n : Nat) (a b : List Bool) (len : a.length = b.length) :
    size (encode n a) + 1 = 2 * ((a.length + 2) * (8 * 4^n)) ∧
    (iso (encode n a) (encode n b) → a = b) ∧
    ∀ (m : Nat) (w : Nat → Nat), Near (2^n) (score m w (encode n a))
      (score m w (encode n b)) := by
  refine ⟨?_,?_,?_⟩
  · simp only [encode, size]
    have := chainSize n a
    omega
  · intro e
    simp only [encode, iso] at e
    rcases e with h | h <;> exact decode len h.1
  · intro m w
    simp only [encode, score]
    exact joinNear (chainNear n len) (chainNear n len)


def deck (t : Tree) (m : Nat) (w : Nat → Nat) (k : Nat) : Nat :=
  total m (fun c => score m w t c k)

def balanced : Tree → Prop
  | leaf => False
  | fork a b => size a = size b

theorem balancedTwins (n : Nat) :
    balanced (twins (n+1)).1 ∧ balanced (twins (n+1)).2 := by
  have eq : size (twins n).1 = size (twins n).2 :=
    Nat.add_right_cancel ((twinsSize n).1.trans (twinsSize n).2.symm)
  change (size (twins n).1 + size (twins n).1 + 1 =
    size (twins n).2 + size (twins n).2 + 1) ∧ _
  exact ⟨by rw [eq], rfl⟩

/-- Conjecture 15, even case at m = 30, in weighted cut coordinates. -/
theorem witness30 :
    ∃ a b : Tree, balanced a ∧ balanced b ∧ ¬ iso a b ∧
      size a = 8191 ∧ size b = 8191 ∧ 8191 < 6 * 2^(30/2) - 2 ∧
      ∀ (m : Nat) (w : Nat → Nat) (k : Nat), k ≤ 30 → deck a m w k = deck b m w k := by
  refine ⟨(twins 5).1, (twins 5).2, (balancedTwins 4).1, (balancedTwins 4).2,
    twinsApart 5, ?_, ?_, by decide, ?_⟩
  · have := (twinsSize 5).1
    omega
  · have := (twinsSize 5).2
    omega
  · intro m w k hk
    apply mapSum
    intro c _
    exact twinsNear 5 c k (by omega)

end CutTwins
#print axioms CutTwins.twinsNear
#print axioms CutTwins.twinsSize
#print axioms CutTwins.twinsApart
#print axioms CutTwins.witness30
#print axioms CutTwins.exponential
