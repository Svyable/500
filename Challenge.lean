module

public import Init

public section

/-! Integer tiles chosen before the compatibility rule. The same positive
multiple Q works across all rules. Within one rule P is fixed across all
nonempty selections. Each selection can choose its own complement. -/
namespace Fixed

def Prime (p : Nat) := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p
def PrimePower (N : Nat) := ∃ p k : Nat, Prime p ∧ 0 < k ∧ N = p^k
def Cardinality (N : Nat) (T : Int → Prop) :=
  ∃ f : Fin N → Int, (∀ i j, f i = f j → i=j) ∧ ∀ w, T w ↔ ∃ i, w=f i

/-- Unique tile summand for each target integer. -/
def Tiles (T C : Int → Prop) := ∀ t, ∃ a, (T a ∧ C (t-a)) ∧ ∀ b, T b ∧ C (t-b) → b=a
def Period (C : Int → Prop) (s : Int) := ∀ t, C (t+s) ↔ C t
def Least (C : Int → Prop) (P : Int) := ∀ s, Period C s ↔ P ∣ s

def Down {I : Type} (K : (I → Prop) → Prop) :=
  ∀ S T, (∀ i, S i → T i) → K T → K S
def Spectrum {I : Type} (T : I → Int → Prop) (P : Int) (S : I → Prop) :=
  ∃ C, Least C P ∧ ∀ i, S i → Tiles (T i) C

def Selector (N v : Nat) :=
  ∃ (Q : Int) (T : Fin v → Int → Prop), 0 < Q ∧
    (∀ i, Cardinality N (T i)) ∧ (∀ i j, T i = T j → i = j) ∧
    (∀ i, Tiles (T i) (fun x => (N:Int) ∣ x)) ∧
    ∀ K : (Fin v → Prop) → Prop, Down K →
      ∃ P : Int, 0 < P ∧ P ∣ Q ∧ ∀ S, (∃ i, S i) → (K S ↔ Spectrum T P S)

theorem period_selector {N : Nat} (h : 1 < N) (bad : ¬PrimePower N) (v : Nat) :
    Selector N v := by sorry

theorem six_selector (v : Nat) : Selector 6 v := by sorry

end Fixed
