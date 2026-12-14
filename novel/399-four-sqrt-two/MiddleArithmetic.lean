module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace ProjectionBridge
open Finset
open scoped BigOperators

def fastChoose (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => fastChoose n k * (n-k) / (k+1)

theorem fastChoose_eq (n k : Nat) : fastChoose n k = n.choose k := by
  induction k with
  | zero => simp [fastChoose]
  | succ k ih =>
    rw [fastChoose, ih, ← Nat.choose_succ_right_eq]
    simp

def cutoff (n : Nat) := n/3+1

def A (n : Nat) : Int :=
  ((List.range (cutoff n+1)).map fun (j : Nat) =>
    ((j:Int)-4) * (fastChoose n j : Int) *
      (if j < 4 then 3^(cutoff n) else 3^(cutoff n-j))).sum

def B (n : Nat) : Int :=
  8 * 2^n * 3^(cutoff n) - 3^(cutoff n) *
    ((List.range (cutoff n+1)).map fun (j : Nat) => ((j:Int)-4) * (fastChoose n j : Int)).sum

def C (n : Nat) : Int := -8 * 3^n * 3^(cutoff n)

def Q (n : Nat) (m : Int) : Int := A n*m^2 + B n*m + C n

def lo : Nat → Int
  | 25 => 28569
  | 26 => 42021
  | 27 => 61853
  | 28 => 91107
  | 29 => 134284
  | 30 => 198040
  | 31 => 292229
  | 32 => 431440
  | 33 => 637279
  | 34 => 941756
  | 35 => 1392308
  | 36 => 2059250
  | 37 => 3046848
  | 38 => 4509736
  | _ => 0

def hi : Nat → Int
  | 25 => 50502
  | 26 => 75753
  | 27 => 113630
  | 28 => 170445
  | 29 => 255668
  | 30 => 383502
  | 31 => 575253
  | 32 => 862879
  | 33 => 1294319
  | 34 => 1941479
  | 35 => 2912219
  | 36 => 4368328
  | 37 => 6552493
  | 38 => 9828739
  | _ => 0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem finite_guards (n : Nat) (hn : 25 ≤ n) (hn' : n ≤ 38) :
    0 < lo n ∧ (n:Int)*4^n*(lo n-1)^2 < 32*9^n ∧
    2^n*(hi n+1) > 2*3^n ∧
    0 < Q n (lo n) ∧ 0 < Q n (hi n) ∧
    (A n ≤ 0 ∨ (0 ≤ A n ∧ 0 ≤ 2*A n*lo n + B n)) := by
  interval_cases n <;> decide +kernel

theorem quadratic_positive (a b c l u x : Int)
    (hl : l ≤ x) (hu : x ≤ u)
    (h0 : 0 < a*l^2+b*l+c) (h1 : 0 < a*u^2+b*u+c)
    (hshape : a ≤ 0 ∨ (0 ≤ a ∧ 0 ≤ 2*a*l+b)) :
    0 < a*x^2+b*x+c := by
  rcases hshape with hc | ⟨ha,hb⟩
  · by_cases he : l = u
    · have ex : x = l := by linarith
      simpa [ex] using h0
    · have hgap : 0 < u-l := by
        rcases lt_or_gt_of_ne he with h | h <;> linarith
      have hp := mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr hc)
        (sub_nonneg.mpr hl)) (sub_nonneg.mpr hu)) (le_of_lt hgap)
      have hpos : 0 < (u-x)*(a*l^2+b*l+c)+(x-l)*(a*u^2+b*u+c) := by
        by_cases e : x = l
        · rw [e,sub_self,zero_mul,add_zero]
          exact mul_pos hgap h0
        · have xp : 0 < x-l := by
            rcases lt_or_gt_of_ne e with h | h <;> linarith
          exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) h0.le) (mul_pos xp h1)
      have eq : (u-l)*(a*x^2+b*x+c) =
        (u-x)*(a*l^2+b*l+c)+(x-l)*(a*u^2+b*u+c)+(-a)*(x-l)*(u-x)*(u-l) := by ring
      have ht : 0 < (u-l)*(a*x^2+b*x+c) := by rw [eq]; exact add_pos_of_pos_of_nonneg hpos hp
      exact pos_of_mul_pos_right ht hgap.le
  · have h := mul_nonneg (sub_nonneg.mpr hl) hb
    have h' := mul_nonneg ha (sq_nonneg (x-l))
    have eq : a*x^2+b*x+c = (a*l^2+b*l+c)+(x-l)*(2*a*l+b)+a*(x-l)^2 := by ring
    rw [eq]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h0 h) h'

/-- Finite exact arithmetic implication of the scaled projection quadratic.
No real-valued approximation or external solver is used. -/
theorem strict_middle (n : Nat) (m : Int) (hn : 25 ≤ n) (hn' : n ≤ 38)
    (hm : 0 ≤ m) (hcap : m*2^n ≤ 2*3^n) (hq : Q n m ≤ 0) :
    (n:Int)*4^n*m^2 < 32*9^n := by
  obtain ⟨hlp, hlo, hhi, hql, hqu, hshape⟩ := finite_guards n hn hn'
  by_contra! bad
  have hl : lo n ≤ m := by
    by_contra! e
    have hm' : m ≤ lo n-1 := by omega
    have hsq := pow_le_pow_left₀ hm hm' 2
    have hh := mul_le_mul_of_nonneg_left hsq (mul_nonneg (Int.natCast_nonneg n) (pow_nonneg (by norm_num : (0:Int)≤4) n))
    linarith only [hh,hlo,bad]
  have hu : m ≤ hi n := by
    by_contra! e
    have hm' : hi n+1 ≤ m := by omega
    have hh := mul_le_mul_of_nonneg_left hm' (pow_nonneg (by norm_num : (0:Int)≤2) n)
    linarith only [hh,hhi,hcap]
  exact (not_lt_of_ge hq) (quadratic_positive (A n) (B n) (C n) (lo n) (hi n) m hl hu hql hqu hshape)

end ProjectionBridge
#print axioms ProjectionBridge.fastChoose_eq
#print axioms ProjectionBridge.finite_guards
#print axioms ProjectionBridge.strict_middle
