module

public import Init

public section

/-! Integer tiles chosen before the compatibility rule. The same positive
multiple Q works across all rules. Within one rule P is fixed across all
nonempty selections. Each selection can choose its own complement. -/
namespace Fixed

/-- A natural number greater than one having only one and itself as positive divisors. -/
def Prime (p : Nat) := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p
/-- A positive power of a prime, with exponent at least one. -/
def PrimePower (N : Nat) := ∃ p k : Nat, Prime p ∧ 0 < k ∧ N = p^k
/-- An enumeration by Fin N that is injective and has image exactly T. -/
def Cardinality (N : Nat) (T : Int → Prop) :=
  ∃ f : Fin N → Int, (∀ i j, f i = f j → i=j) ∧ ∀ w, T w ↔ ∃ i, w=f i

/-- Unique tile summand for each target integer. -/
def Tiles (T C : Int → Prop) := ∀ t, ∃ a, (T a ∧ C (t-a)) ∧ ∀ b, T b ∧ C (t-b) → b=a
/-- A signed translation preserving membership in C in both directions. -/
def Period (C : Int → Prop) (s : Int) := ∀ t, C (t+s) ↔ C t
/-- All signed periods are exactly the multiples of P. Selector requires P positive. -/
def Least (C : Int → Prop) (P : Int) := ∀ s, Period C s ↔ P ∣ s

/-- Passing a rule K is preserved under taking subsets. -/
def Down {I : Type} (K : (I → Prop) → Prop) :=
  ∀ S T, (∀ i, S i → T i) → K T → K S
/-- One complement of least period P tiles the integers with every selected tile. -/
def Spectrum {I : Type} (T : I → Int → Prop) (P : Int) (S : I → Prop) :=
  ∃ C, Least C P ∧ ∀ i, S i → Tiles (T i) C

/-- One family of v distinct tiles of size N tiles with the lattice of multiples of N.
Each downward rule is realized on all nonempty selections at some positive divisor
of a single Q chosen with the family. -/
def Selector (N v : Nat) :=
  ∃ (Q : Int) (T : Fin v → Int → Prop), 0 < Q ∧
    (∀ i, Cardinality N (T i)) ∧ (∀ i j, T i = T j → i = j) ∧
    (∀ i, Tiles (T i) (fun x => (N:Int) ∣ x)) ∧
    ∀ K : (Fin v → Prop) → Prop, Down K →
      ∃ P : Int, 0 < P ∧ P ∣ Q ∧ ∀ S, (∃ i, S i) → (K S ↔ Spectrum T P S)

theorem period_selector {N : Nat} (h : 1 < N) (bad : ¬PrimePower N) (v : Nat) :
    Selector N v := by sorry

theorem six_selector (v : Nat) : Selector 6 v := by sorry

/-- The selector family is distinct even after translating its tiles. -/
theorem period_selector_translates {N : Nat} (h : 1 < N) (bad : ¬PrimePower N) (v : Nat) :
    ∃ (Q : Int) (T : Fin v → Int → Prop), 0 < Q ∧ (∀ i, Cardinality N (T i)) ∧
      (∀ i j (x : Int), (∀ w, T i w ↔ T j (w + x)) → i = j) ∧
      (∀ i, Tiles (T i) (fun x => (N:Int) ∣ x)) ∧
      ∀ K : (Fin v → Prop) → Prop, Down K →
        ∃ P : Int, 0 < P ∧ P ∣ Q ∧ ∀ S, (∃ i, S i) → (K S ↔ Spectrum T P S) := by sorry

end Fixed
