import Init
namespace TwoCuts

/-- Entries are indexed by non-leaf fringe orders. -/
abbrev Table := Nat → Nat → Nat

structure Census (n : Nat) where
  count : Nat → Nat
  nested : Table
  small : ∀ i, count i ≠ 0 → 2 ≤ i ∧ 2*i < n
  support : ∀ i j, nested i j ≠ 0 → i < j ∧ count i ≠ 0 ∧ count j ≠ 0

variable {n : Nat}

def Census.pair (T : Census n) (a b : Nat) :=
  T.nested a b + T.nested b a

/-- Nested gains, with slots distinguished even for repeated part sizes. -/
def Census.gain (T : Census n) (a b c : Nat) :=
  T.nested a (a+b) + T.nested b (a+b) +
  T.nested a (a+c) + T.nested c (a+c) +
  T.nested b (b+c) + T.nested c (b+c)

def Census.loss (T : Census n) (a b c : Nat) :=
  T.pair a b + T.pair a c + T.pair b c

def Census.signal (T : Census n) (a b c : Nat) : Int :=
  Int.ofNat (T.gain a b c) - Int.ofNat (T.loss a b c)

def Separated (n : Nat) (m : Nat → Nat) : Prop :=
  ∀ a b c, m a ≠ 0 → m b ≠ 0 → m c ≠ 0 → a+b+c = n →
    a = b ∨ a = c ∨ b = c

theorem Census.large (T : Census n) (i j : Nat) (h : n ≤ 2*j) :
    T.nested i j = 0 := by
  apply Classical.byContradiction; intro hx
  have := (T.small j (T.support i j hx).2.2).2
  omega

theorem Census.absent (T : Census n) (i j : Nat) (h : T.count j = 0) :
    T.pair i j = 0 := by
  unfold Census.pair
  have e : T.nested i j = 0 := by
    apply Classical.byContradiction; intro hx
    exact (T.support i j hx).2.2 h
  have f : T.nested j i = 0 := by
    apply Classical.byContradiction; intro hx
    exact (T.support j i hx).2.1 h
  rw [e,f]

theorem Census.back (T : Census n) (a b : Nat) (h : a ≤ b) :
    T.nested b a = 0 := by
  apply Classical.byContradiction; intro hx
  have := (T.support b a hx).1
  omega

theorem Census.diag (T : Census n) (a : Nat) : T.pair a a = 0 := by
  unfold Census.pair
  rw [T.back a a (Nat.le_refl a)]

theorem recover (T U : Census n) (hm : T.count = U.count)
    (hs : Separated n T.count)
    (he : ∀ a b c, 2 ≤ a → a < b → 2 ≤ c → a+b+c = n →
      T.signal a b c = U.signal a b c) :
    T.nested = U.nested := by
  suffices step : ∀ k a b, n ≤ b+k → T.nested a b = U.nested a b by
    funext a b
    exact step n a b (by omega)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a b hk
    by_cases eq : T.nested a b = U.nested a b
    · exact eq
    have supp : a < b ∧ T.count a ≠ 0 ∧ T.count b ≠ 0 := by
      by_cases e : T.nested a b = 0
      · rw [hm]
        exact U.support a b (by omega)
      exact T.support a b e
    obtain ⟨ab,ha,hb⟩ := supp
    have aa := T.small a ha
    have bb := T.small b hb
    let c := n-a-b
    have sum : a+b+c = n := by unfold c; omega
    have ac : 2 ≤ c := by omega
    have nextEq (i j : Nat) (hj : b < j) : T.nested i j = U.nested i j :=
      ih (k-1) (by omega) i j (by omega)
    have g : T.gain a b c = U.gain a b c := by
      unfold Census.gain
      rw [nextEq a (a+b) (by omega), nextEq b (a+b) (by omega),
          nextEq a (a+c) (by omega), nextEq c (a+c) (by omega),
          nextEq b (b+c) (by omega), nextEq c (b+c) (by omega)]
    have s := he a b c aa.1 ab ac sum
    unfold Census.signal at s
    rw [g] at s
    simp only [Int.sub_right_inj, Int.ofNat_inj] at s
    have l : T.loss a b c = U.loss a b c := Int.ofNat.inj s
    unfold Census.loss at l
    have p : T.pair a b = U.pair a b := by
      by_cases hc : T.count c = 0
      · have uc : U.count c = 0 := hm ▸ hc
        rw [T.absent a c hc,T.absent b c hc,U.absent a c uc,U.absent b c uc] at l
        omega
      rcases hs a b c ha hb hc sum with e | e | e
      · omega
      · rw [← e] at l
        rw [T.diag,U.diag] at l
        unfold Census.pair at l ⊢
        omega
      · rw [← e] at l
        rw [T.diag,U.diag] at l
        omega
    unfold Census.pair at p
    rw [T.back a b (by omega),U.back a b (by omega)] at p
    omega

end TwoCuts
#print axioms TwoCuts.recover

namespace TwoCuts

/-- Presence of a branch below a non-root order requires a unique occurrence
of that outer order. Repetitions of pendant stars are unrestricted. -/
def Rigid {n : Nat} (T : Census n) : Prop :=
  ∀ i j, T.nested i j ≠ 0 → T.count j = 1

/-- Include the centroid as an additional outer component. -/
def contents {n : Nat} (T : Census n) (a b : Nat) :=
  if b = n then T.count a else T.nested a b

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k+1, f => total k f + f k

theorem total_eq {k : Nat} {f g : Nat → Nat} (h : ∀ i, i < k → f i = g i) :
    total k f = total k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [total, ih (fun i hi => h i (by omega)), h k (by omega)]

/-- For rigid trees, group proper descendants by the first child on
their path. Non-leaf orders only. The root has order n. -/
def Decomposes {n : Nat} (T : Census n) (child : Table) : Prop :=
  ∀ a b, contents T a b = child a b +
    total n (fun t => if a < t then T.nested a t * child t b else 0)

theorem unique_children {n : Nat} (T : Census n) (C D : Table)
    (h : Decomposes T C) (j : Decomposes T D) : C = D := by
  suffices step : ∀ k a b, n ≤ a+k → C a b = D a b by
    funext a b
    exact step n a b (by omega)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a b hk
    have e := (h a b).symm.trans (j a b)
    have r : total n (fun t => if a < t then T.nested a t * C t b else 0) =
        total n (fun t => if a < t then T.nested a t * D t b else 0) := by
      apply total_eq
      intro t ht
      by_cases at' : a < t
      · rw [ih (k-1) (by omega) t b (by omega)]
      · simp [at']
    rw [r] at e
    exact Nat.add_right_cancel e

theorem reconstruct {n : Nat} (T U : Census n) (C D : Table)
    (hm : T.count = U.count) (hs : Separated n T.count)
    (he : ∀ a b c, 2 ≤ a → a < b → 2 ≤ c → a+b+c = n →
      T.signal a b c = U.signal a b c)
    (ht : Rigid T) (hc : Rigid T → Decomposes T C) (hd : Rigid U → Decomposes U D) :
    Rigid U ∧ C = D := by
  have e := recover T U hm hs he
  have tu : T = U := by
    cases T
    cases U
    simp_all only [Census.mk.injEq, true_and, and_true]
  subst U
  exact ⟨ht, unique_children T C D (hc ht) (hd ht)⟩

end TwoCuts
#print axioms TwoCuts.reconstruct

theorem TwoCuts.small_order {n : Nat} (T : TwoCuts.Census n) (h : n < 9) :
    TwoCuts.Separated n T.count := by
  intro a b c ha hb hc s
  have := (T.small a ha).1
  have := (T.small b hb).1
  have := (T.small c hc).1
  omega
#print axioms TwoCuts.small_order
