/-
Carry-state transfer for arithmetic Hamming statistics.
Inspired by the exact borrow arithmetic in Logvinovich–Perez IT3
(commit 10abd0ed6b90dba6eaf038d373315c0a1bf9d0c7), MIT-licensed.
No assertion about physical decay or Collatz eventual convergence.
-/
import PeriodicArithmetic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace CarryState
open PeriodicAudit

def score (c x : ℕ) : ℕ := weight (x ^^^ (3*x+c))

theorem score_00 (x : ℕ) : score 0 (2*x) = score 0 x := by
  unfold score
  have h₀ : 2*x = Nat.bit false x := rfl
  have h₁ : 3*(2*x)+0 = Nat.bit false (3*x+0) := by
    change 3*(2*x)+0 = 2*(3*x+0); omega
  calc
    weight ((2*x) ^^^ (3*(2*x)+0)) =
        weight (Nat.bit false x ^^^ Nat.bit false (3*x+0)) :=
      congrArg weight (congrArg₂ Nat.xor h₀ h₁)
    _ = weight (x ^^^ (3*x+0)) := by rw [Nat.xor_bit, weight_bit]; simp

theorem score_01 (x : ℕ) : score 0 (2*x+1) = score 1 x := by
  unfold score
  have h₀ : 2*x+1 = Nat.bit true x := rfl
  have h₁ : 3*(2*x+1)+0 = Nat.bit true (3*x+1) := by
    change 3*(2*x+1)+0 = 2*(3*x+1)+1; omega
  calc
    weight ((2*x+1) ^^^ (3*(2*x+1)+0)) =
        weight (Nat.bit true x ^^^ Nat.bit true (3*x+1)) :=
      congrArg weight (congrArg₂ Nat.xor h₀ h₁)
    _ = weight (x ^^^ (3*x+1)) := by rw [Nat.xor_bit, weight_bit]; simp

theorem score_10 (x : ℕ) : score 1 (2*x) = 1 + score 0 x := by
  unfold score
  have h₀ : 2*x = Nat.bit false x := rfl
  have h₁ : 3*(2*x)+1 = Nat.bit true (3*x+0) := by
    change 3*(2*x)+1 = 2*(3*x+0)+1; omega
  calc
    weight ((2*x) ^^^ (3*(2*x)+1)) =
        weight (Nat.bit false x ^^^ Nat.bit true (3*x+0)) :=
      congrArg weight (congrArg₂ Nat.xor h₀ h₁)
    _ = 1 + weight (x ^^^ (3*x+0)) := by rw [Nat.xor_bit, weight_bit]; rfl

theorem score_11 (x : ℕ) : score 1 (2*x+1) = 1 + score 2 x := by
  unfold score
  have h₀ : 2*x+1 = Nat.bit true x := rfl
  have h₁ : 3*(2*x+1)+1 = Nat.bit false (3*x+2) := by
    change 3*(2*x+1)+1 = 2*(3*x+2); omega
  calc
    weight ((2*x+1) ^^^ (3*(2*x+1)+1)) =
        weight (Nat.bit true x ^^^ Nat.bit false (3*x+2)) :=
      congrArg weight (congrArg₂ Nat.xor h₀ h₁)
    _ = 1 + weight (x ^^^ (3*x+2)) := by rw [Nat.xor_bit, weight_bit]; rfl

theorem score_20 (x : ℕ) : score 2 (2*x) = score 1 x := by
  unfold score
  have h₀ : 2*x = Nat.bit false x := rfl
  have h₁ : 3*(2*x)+2 = Nat.bit false (3*x+1) := by
    change 3*(2*x)+2 = 2*(3*x+1); omega
  calc
    weight ((2*x) ^^^ (3*(2*x)+2)) =
        weight (Nat.bit false x ^^^ Nat.bit false (3*x+1)) :=
      congrArg weight (congrArg₂ Nat.xor h₀ h₁)
    _ = weight (x ^^^ (3*x+1)) := by rw [Nat.xor_bit, weight_bit]; simp

theorem score_21 (x : ℕ) : score 2 (2*x+1) = score 2 x := by
  unfold score
  have h₀ : 2*x+1 = Nat.bit true x := rfl
  have h₁ : 3*(2*x+1)+2 = Nat.bit true (3*x+2) := by
    change 3*(2*x+1)+2 = 2*(3*x+2)+1; omega
  calc
    weight ((2*x+1) ^^^ (3*(2*x+1)+2)) =
        weight (Nat.bit true x ^^^ Nat.bit true (3*x+2)) :=
      congrArg weight (congrArg₂ Nat.xor h₀ h₁)
    _ = weight (x ^^^ (3*x+2)) := by rw [Nat.xor_bit, weight_bit]; simp

theorem sum_range_pair (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range (2*n), f i) =
      ∑ i ∈ Finset.range n, (f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

theorem mul_range_sum (f : ℕ → ℕ) (n t : ℕ) :
    (∑ i ∈ Finset.range n, t * f i) = t * (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

/-- Exact evaluated generating polynomial over all l-bit inputs, including high output bits. -/
def F (l c t : ℕ) : ℕ :=
  ∑ x ∈ Finset.range (2^l), t ^ score c x

theorem F_split (l c t : ℕ) :
    F (l+1) c t = ∑ x ∈ Finset.range (2^l),
      (t ^ score c (2*x) + t ^ score c (2*x+1)) := by
  unfold F
  rw [pow_succ', sum_range_pair]

theorem F_zero_step (l t : ℕ) :
    F (l+1) 0 t = F l 0 t + F l 1 t := by
  rw [F_split]
  simp_rw [score_00, score_01, Finset.sum_add_distrib, F]

theorem F_one_step (l t : ℕ) :
    F (l+1) 1 t = t * (F l 0 t + F l 2 t) := by
  rw [F_split]
  simp_rw [score_10, score_11, pow_add, pow_one]
  rw [Finset.sum_add_distrib, mul_range_sum, mul_range_sum, ← mul_add]
  rfl

theorem F_two_step (l t : ℕ) :
    F (l+1) 2 t = F l 1 t + F l 2 t := by
  rw [F_split]
  simp_rw [score_20, score_21, Finset.sum_add_distrib, F]

/-- The exact two-state recurrence for the Hamming distance between x and 3x+1.
This is an all-width identity; it does not imply orbit convergence. -/
theorem recurrence (l t : ℕ) :
    F (l+2) 1 t = F (l+1) 1 t + 2*t*F l 1 t := by
  rw [show l+2=(l+1)+1 by omega, F_one_step, F_zero_step, F_two_step, F_one_step]
  ring

theorem base_zero (t : ℕ) : F 0 1 t = t := by
  have h : score 1 0 = 1 := by decide +kernel
  simp [F, h]

theorem base_one (t : ℕ) : F 1 1 t = t+t^2 := by
  have ha : score 0 0 = 0 := by decide +kernel
  have hb : score 2 0 = 1 := by decide +kernel
  rw [show (1:ℕ)=0+1 by rfl, F_one_step]
  simp [F, ha, hb]
  ring

/-- Sum of Hamming changes over the complete l-bit input interval. -/
def G (l c : ℕ) : ℕ := ∑ x ∈ Finset.range (2^l), score c x

theorem G_split (l c : ℕ) :
    G (l+1) c = ∑ x ∈ Finset.range (2^l),
      (score c (2*x) + score c (2*x+1)) := by
  unfold G
  rw [pow_succ', sum_range_pair]

theorem G_zero_step (l : ℕ) : G (l+1) 0 = G l 0 + G l 1 := by
  rw [G_split]
  simp_rw [score_00, score_01, Finset.sum_add_distrib, G]

theorem G_one_step (l : ℕ) : G (l+1) 1 = G l 0 + G l 2 + 2^l*2 := by
  rw [G_split]
  simp_rw [score_10, score_11]
  have h (x : ℕ) : 1 + score 0 x + (1+score 2 x) = score 0 x+score 2 x+2 := by ring
  simp_rw [h, Finset.sum_add_distrib]
  simp [G]

theorem G_two_step (l : ℕ) : G (l+1) 2 = G l 1 + G l 2 := by
  rw [G_split]
  simp_rw [score_20, score_21, Finset.sum_add_distrib, G]

theorem G_recurrence (l : ℕ) :
    G (l+2) 1 = G (l+1) 1 + 2*G l 1 + 2^(l+1) := by
  rw [show l+2=(l+1)+1 by omega, G_one_step, G_zero_step, G_two_step, G_one_step, pow_succ]
  ring

/-- Exact mean after division by the number of inputs and by nine.
The signed correction retains the even/odd distinction at every bit width. -/
theorem mean_numerator (l : ℕ) :
    (9 : ℤ) * (G l 1 : ℤ) + (-1 : ℤ)^l = (3*(l:ℤ)+10)*(2:ℤ)^l := by
  induction l using Nat.twoStepInduction with
  | zero => decide +kernel
  | one => decide +kernel
  | more l h0 h1 =>
    have hg : (G (l+2) 1 : ℤ) =
        (G (l+1) 1 : ℤ) + 2*(G l 1 : ℤ) + (2:ℤ)^(l+1) := by
      exact_mod_cast G_recurrence l
    calc
      (9:ℤ) * (G (l+2) 1 : ℤ) + (-1:ℤ)^(l+2) =
          (9*(G (l+1) 1 : ℤ)+(-1:ℤ)^(l+1)) +
            2*(9*(G l 1 : ℤ)+(-1:ℤ)^l) + 9*(2:ℤ)^(l+1) := by
        rw [hg]; simp only [pow_succ]; ring
      _ = _ := by
        rw [h0, h1]
        push_cast
        simp only [pow_succ]
        ring

/-- A shared low bit contributes nothing to Hamming distance. -/
theorem same_bit (b : Bool) (x y : ℕ) :
    weight (Nat.bit b x ^^^ Nat.bit b y) = weight (x ^^^ y) := by
  cases b <;> rw [Nat.xor_bit, weight_bit] <;> simp

/-- Borrow weight for subtracting any power of two, provided the subtraction does not underflow. -/
theorem dyadic_borrow (j n : ℕ) (hn : 2^j ≤ n) :
    weight (n ^^^ (n-2^j)) = PeriodicAudit.flip (n/2^j) := by
  induction j generalizing n with
  | zero => simp [PeriodicAudit.flip]
  | succ j ih =>
    have he : 2^(j+1) = 2 * 2^j := by rw [pow_succ']
    have hk : 2^j ≤ n/2 := by rw [he] at hn; omega
    have hd : n / 2 / 2^j = n / 2^(j+1) := by
      rw [Nat.div_div_eq_div_mul, he]
    have hr : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hr with hr | hr
    · have h₀ : n = Nat.bit false (n/2) := by change n = 2*(n/2); omega
      have h₁ : n-2^(j+1) = Nat.bit false (n/2-2^j) := by
        change n-2^(j+1) = 2*(n/2-2^j)
        rw [he]; omega
      calc
        weight (n ^^^ (n-2^(j+1))) =
            weight (Nat.bit false (n/2) ^^^ Nat.bit false (n/2-2^j)) :=
          congrArg weight (congrArg₂ Nat.xor h₀ h₁)
        _ = weight (n/2 ^^^ (n/2-2^j)) := same_bit false _ _
        _ = PeriodicAudit.flip (n/2/2^j) := ih (n/2) hk
        _ = PeriodicAudit.flip (n/2^(j+1)) := congrArg PeriodicAudit.flip hd
    · have h₀ : n = Nat.bit true (n/2) := by change n = 2*(n/2)+1; omega
      have h₁ : n-2^(j+1) = Nat.bit true (n/2-2^j) := by
        change n-2^(j+1) = 2*(n/2-2^j)+1
        rw [he]; omega
      calc
        weight (n ^^^ (n-2^(j+1))) =
            weight (Nat.bit true (n/2) ^^^ Nat.bit true (n/2-2^j)) :=
          congrArg weight (congrArg₂ Nat.xor h₀ h₁)
        _ = weight (n/2 ^^^ (n/2-2^j)) := same_bit true _ _
        _ = PeriodicAudit.flip (n/2/2^j) := ih (n/2) hk
        _ = PeriodicAudit.flip (n/2^(j+1)) := congrArg PeriodicAudit.flip hd

/-- Exact lift from symmetric-difference support to multiplicative square classes.
It keeps the repeated factors, so the projection does not erase the square correction. -/
theorem squareclass_product {ι M : Type*} [DecidableEq ι] [CommMonoid M]
    (f : ι → M) (A B : Finset ι) :
    (∏ i ∈ A, f i) * (∏ i ∈ B, f i) =
      (∏ i ∈ ((A \ B) ∪ (B \ A)), f i) * (∏ i ∈ A ∩ B, f i)^2 := by
  have hA : (∏ i ∈ A \ B, f i) * (∏ i ∈ A ∩ B, f i) = ∏ i ∈ A, f i := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : (∏ i ∈ B \ A, f i) * (∏ i ∈ A ∩ B, f i) = ∏ i ∈ B, f i := by
    rw [Finset.inter_comm A B, ← Finset.prod_union (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  have hdis : Disjoint (A \ B) (B \ A) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  rw [← hA, ← hB, Finset.prod_union hdis, pow_two]
  ac_rfl

#print axioms mean_numerator
#print axioms squareclass_product
#print axioms dyadic_borrow
#print axioms recurrence
#print axioms base_zero
#print axioms base_one
end CarryState

