module
public import Mathlib

@[expose] public section
namespace SignedFarkas110

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- A sparse signed affine inequality, with repeated variables allowed. -/
structure Inequality where
  pos : List Nat
  neg : List Nat
  rhs : Int
  deriving Inhabited

structure Weighted where
  row : Inequality
  weight : Nat
  deriving Inhabited

noncomputable def value (x : Nat → ℝ) (l : List Nat) : ℝ := (l.map x).sum

def repeatVars : Nat → List Nat → List Nat
  | 0, _ => []
  | n+1, l => l ++ repeatVars n l

def positiveTotal : List Weighted → List Nat
  | [] => []
  | t::ts => repeatVars t.weight t.row.pos ++ positiveTotal ts

def negativeTotal : List Weighted → List Nat
  | [] => []
  | t::ts => repeatVars t.weight t.row.neg ++ negativeTotal ts

def rhsTotal : List Weighted → Int
  | [] => 0
  | t::ts => (t.weight : Int) * t.row.rhs + rhsTotal ts

/-- Structural radix partition, with no opaque sorting implementation in the checker.
    Every pass preserves the multiset, regardless of the chosen number of bits. -/
def radix : Nat → List Nat → List Nat
  | 0, l => l
  | n+1, l =>
    radix n (l.filter (fun v => v.testBit n)) ++
    radix n (l.filter (fun v => !v.testBit n))

theorem radix_perm (n : Nat) (l : List Nat) : (radix n l).Perm l := by
  induction n generalizing l with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    change (radix n (l.filter (fun v => v.testBit n)) ++
      radix n (l.filter (fun v => !v.testBit n))).Perm l
    exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

def sorted (l : List Nat) : List Nat := radix 11 l

/-- Only exact coefficient cancellation and strict negativity are trusted inputs. -/
def Check (cert : List Weighted) : Prop :=
  sorted (positiveTotal cert) = sorted (negativeTotal cert) ∧ rhsTotal cert < 0

instance (cert : List Weighted) : Decidable (Check cert) := by
  unfold Check; infer_instance

theorem value_append (x : Nat → ℝ) (a b : List Nat) :
    value x (a ++ b) = value x a + value x b := by
  simp [value,List.sum_append]

theorem value_repeat (x : Nat → ℝ) (n : Nat) (l : List Nat) :
    value x (repeatVars n l) = (n : ℝ) * value x l := by
  induction n with
  | zero => simp [repeatVars,value]
  | succ n ih =>
    rw [repeatVars,value_append,ih]
    push_cast
    ring

theorem combination_bound (x : Nat → ℝ) (cert : List Weighted)
    (h : ∀ t ∈ cert, value x t.row.pos - value x t.row.neg ≤ (t.row.rhs : ℝ)) :
    value x (positiveTotal cert) - value x (negativeTotal cert) ≤ (rhsTotal cert : ℝ) := by
  induction cert with
  | nil => simp [positiveTotal,negativeTotal,rhsTotal,value]
  | cons t ts ih =>
    have ht := mul_le_mul_of_nonneg_left (h t (by simp))
      (show (0 : ℝ) ≤ t.weight by positivity)
    have hs := ih (fun u hu => h u (by simp [hu]))
    simp only [positiveTotal,negativeTotal,value_append,value_repeat,rhsTotal,
      Int.cast_add,Int.cast_mul,Int.cast_natCast]
    linarith

/-- Kernel-checkable sparse Farkas certificate, independent of any solver or geometry. -/
theorem sound (x : Nat → ℝ) (cert : List Weighted) (hc : Check cert)
    (h : ∀ t ∈ cert, value x t.row.pos - value x t.row.neg ≤ (t.row.rhs : ℝ)) : False := by
  have hp : (sorted (positiveTotal cert)).Perm (positiveTotal cert) :=
    radix_perm _ _
  have hn : (sorted (negativeTotal cert)).Perm (negativeTotal cert) :=
    radix_perm _ _
  have heq : (positiveTotal cert).Perm (negativeTotal cert) := by
    have hmid : (sorted (positiveTotal cert)).Perm (negativeTotal cert) := by
      rw [hc.1]
      exact hn
    exact hp.symm.trans hmid
  have hv : value x (positiveTotal cert) = value x (negativeTotal cert) :=
    (heq.map x).sum_eq
  have hneg : (rhsTotal cert : ℝ) < 0 := by exact_mod_cast hc.2
  have hb := combination_bound x cert h
  linarith

#print axioms sound
end SignedFarkas110
