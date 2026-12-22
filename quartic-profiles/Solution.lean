module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]


/-- A real multilinear polynomial of degree at most d evaluated on the cube.
The squarefree monomial indexed by s is 1 exactly when s ⊆ x. -/
def Degree (d : ℕ) (f : Finset ι → Bool) : Prop :=
  ∃ p : Finset ι → ℝ, (∀ s, d < s.card → p s = 0) ∧
    ∀ x, (if f x then (1 : ℝ) else 0) = ∑ s ∈ x.powerset, p s

def Full (f : Finset ι → Bool) := f ∅ = false ∧ ∀ i, f {i} = true

def mass (f : Finset ι → Bool) : ℤ := ∑ x, if f x then 1 else 0

/-- Minus the fourth mixed difference at zero on s, for s of size four. -/
def top (f : Finset ι → Bool) (s : Finset ι) : ℤ :=
  -∑ x ∈ s.powerset, (-1 : ℤ)^x.card * (if f x then 1 else 0)

def count (f : Finset ι → Bool) : ℤ :=
  ∑ s, if s.card = 4 ∧ top f s ≠ 0 then 1 else 0
end FourBias


/-!
# Four inequivalent 27-term examples at sensitivity nine

Bit j in a table represents the value on the support whose binary mask is j.
Each positive or negative coefficient is also encoded by one bit. The kernel
checks every input of the resulting real polynomial via its integral lift.
-/

namespace FourBias
open Finset

abbrev Input9 := Finset (Fin 9)

def code9 (x : Input9) : ℕ := ∑ i ∈ x, 2 ^ (i : ℕ)

def tableFn (n : ℕ) (x : Input9) : Bool := n.testBit (code9 x)

def polyEntry (a b : ℕ) (x : Input9) : ℤ :=
  (if tableFn a x then 1 else 0) - (if tableFn b x then 1 else 0)

def sens9 (f : Input9 → Bool) (x : Input9) : ℕ :=
  (univ.filter fun i : Fin 9 => f (symmDiff x {i}) ≠ f x).card

def ones9 (f : Input9 → Bool) : ℕ :=
  (univ.filter fun x : Input9 => sens9 f x = 1).card

set_option maxHeartbeats 16000000
set_option maxRecDepth 32768

theorem tableDegree {n a b : ℕ}
    (hz : ∀ s, 4 < s.card → polyEntry a b s = 0)
    (he : ∀ x, (if tableFn n x then (1 : ℤ) else 0) =
      ∑ s ∈ x.powerset, polyEntry a b s) : Degree 4 (tableFn n) := by
  refine ⟨fun s => (polyEntry a b s : ℝ), fun s hs => ?_, fun x => ?_⟩
  · simp [hz s hs]
  · have h := congrArg (fun t : ℤ => (t : ℝ)) (he x)
    push_cast at h
    simpa using h
def table0 : ℕ := 0x75e0ffaae0e0c000f5c0808aa000801f31a133af01a103afb181b38fb1b1b3bfad018d11a1018111a5038513a50f851fa8010055010103ffa003f757f5fff7fe
def plus0 : ℕ := 0x16000000010001010600010106011012290000000100010110000101120106240900010014010002690002164114696196
def minus0 : ℕ := 0x29000100040100020900020601100121160001001001000001000212010409011600000041000121960001411641961668
def table1 : ℕ := 0x75e0ffaae0e0c000ffc08a8aaa008a1f31a133af01a103af1181138f11b113bfad018d11a1018111af038f13af0f8f1fa8010055010103ff0003575755ff57fe
def plus1 : ℕ := 0x16000000010001010600010106011012290000000100010110000101120106260900010014010002690002164114694196
def minus1 : ℕ := 0x29000100040100020900020601100121160001001001000201000212010409011600000041000101960001411641961668
def table2 : ℕ := 0x5dcd888850c08080cdcd8111cccc8515fda1a0a000a3a7a7cd01a333ccffa737a8a1881100a380b3a1a1811105af85bfa8a1005500a3f7f70101035f55fff7fe
def plus2 : ℕ := 0x100000114000000000001010600010112001606210000000100010012000101100106042900010014000216610120024914696196
def minus2 : ℕ := 0x11000000421000000000006060100120201002101160001001000020021010000010409011600000041000161160001019661961668
def table3 : ℕ := 0x7effffffff818181ff818181ff818181ffffff7e818181ff818181ff818181ffff818181ff818181ff8181817effffff818181ff818181ff818181ffffffff7e
def plus3 : ℕ := 0x10000000100010100000000000001011600010116010000690000000100010100000101000016166900010116010000690100006916696916
def minus3 : ℕ := 0x101000001010000000001000000000100006901000069000101160001010000000001000000010069691601000069000101160001011669161668


/-- An input bijection matching single-coordinate changes preserves this statistic.
This also allows output complementation and translations of the cube. -/
theorem ones9_invariant {f g : Input9 → Bool}
    (e : Input9 ≃ Input9) (d : Fin 9 ≃ Fin 9)
    (h : ∀ x i, f (symmDiff x {i}) ≠ f x ↔ g (symmDiff (e x) {d i}) ≠ g (e x)) :
    ones9 f = ones9 g := by
  have r (x : Input9) : sens9 f x = sens9 g (e x) := by
    unfold sens9
    rw [card_filter,card_filter]
    conv_rhs => rw [← d.sum_comp]
    exact sum_congr rfl (fun i _ => if_congr (h x i) rfl rfl)
  unfold ones9
  rw [card_filter,card_filter]
  conv_rhs => rw [← e.sum_comp]
  exact sum_congr rfl (fun x _ => by rw [r])


def Profile27 (f : Input9 → Bool) (m : ℤ) (s : ℕ) : Prop :=
  Full f ∧ Degree 4 f ∧ count f = 27 ∧ mass f = m ∧ ones9 f = s

theorem profile0 : Profile27 (tableFn table0) 224 33 := by
  refine ⟨?_, tableDegree (a := plus0) (b := minus0) ?_ ?_, ?_, ?_, ?_⟩
  · unfold Full
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold count
    decide +kernel
  · unfold mass
    decide +kernel
  · unfold ones9
    decide +kernel

theorem profile1 : Profile27 (tableFn table1) 224 29 := by
  refine ⟨?_, tableDegree (a := plus1) (b := minus1) ?_ ?_, ?_, ?_, ?_⟩
  · unfold Full
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold count
    decide +kernel
  · unfold mass
    decide +kernel
  · unfold ones9
    decide +kernel

theorem profile2 : Profile27 (tableFn table2) 224 30 := by
  refine ⟨?_, tableDegree (a := plus2) (b := minus2) ?_ ?_, ?_, ?_, ?_⟩
  · unfold Full
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold count
    decide +kernel
  · unfold mass
    decide +kernel
  · unfold ones9
    decide +kernel

theorem profile3 : Profile27 (tableFn table3) 288 72 := by
  refine ⟨?_, tableDegree (a := plus3) (b := minus3) ?_ ?_, ?_, ?_, ?_⟩
  · unfold Full
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold count
    decide +kernel
  · unfold mass
    decide +kernel
  · unfold ones9
    decide +kernel

/-- Distinct sensitivity counts separate all four examples under any
coordinate permutation, bit flips and output complementation. -/
theorem fourProfiles :
    ∃ f g h k : Input9 → Bool, Profile27 f 224 33 ∧ Profile27 g 224 29 ∧
      Profile27 h 224 30 ∧ Profile27 k 288 72 :=
  ⟨_, _, _, _, profile0, profile1, profile2, profile3⟩

#print axioms fourProfiles
#print axioms ones9_invariant
end FourBias
