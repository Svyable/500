module
public import Lift709
public import Mathlib.Data.Int.Interval
@[expose] public section
namespace Vertical
open Finset

theorem eleven : SD {0,3,5,6,7,8,9,10} 14 24 := by
  have h : SD {0,1,2,4} 4 7 :=
    liftSD base (by decide) (by decide) (A := -3) (B := -1) (C := -2) (d := 4)
      (by unfold Pattern; decide)
  have hh : SD {0,3,5,6,7,8,9,10} 14 24 := liftSD (T := {0,3,5,6,7,8,9,10}) h (by decide) (by decide) (A := 6) (B := 4) (C := 3) (d := 0)
    (by unfold Pattern; decide)
  exact @hh

theorem long : SD {0,30,40,43,45,46,47,48,49,50,54,60,75,120} 48 82 :=
  liftSD eleven (by decide) (by decide) (A := -14) (B := -10) (C := 6) (d := 54)
    (by unfold Pattern; decide)

def Family (r q : ℕ) : Prop :=
  ∃ (L : ℕ) (S : Finset ℤ), (∀ t ∈ S, 0 ≤ t ∧ t < (L : ℤ)) ∧ SD S (q-r) q

theorem advance {r q : ℕ} (h : Family r q) (hr : r ≤ q) (hq : 0 < q) :
    Family (r+q) (r+3*q) := by
  obtain ⟨L,S,hs,old⟩ := h
  let C := L.factorial
  have hc : 0 < C := Nat.factorial_pos L
  let T := Finset.Icc (0 : ℤ) (L + 2 + 2*(C : ℤ))
  have pat : Pattern S T 2 1 C 0 := by
    refine ⟨by decide, by omega, mem_Icc.mpr (by omega), mem_Icc.mpr (by omega), ?_⟩
    intro t ht
    obtain ⟨lo,up⟩ := hs t ht
    obtain ⟨k,hk⟩ := Nat.dvd_factorial (show 0 < t.toNat + 1 by omega)
      (show t.toNat+1 ≤ L by omega)
    have le : k ≤ C := by
      change k ≤ L.factorial
      rw [hk]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have eq : (C : ℤ) = (t+1)*k := by
      unfold C
      rw [hk]
      push_cast
      rw [Int.toNat_of_nonneg lo]
    refine ⟨by omega, mem_Icc.mpr (by omega), (C : ℤ)+k,mem_Icc.mpr (by omega),?_⟩
    rw [eq]
    ring
  refine ⟨L+3+2*C,T,?_,?_⟩
  · intro t ht
    have := mem_Icc.mp ht
    omega
  · rw [show r+3*q-(r+q) = 2*q by omega,show r+3*q = 4*q-(q-r) by omega]
    exact liftSD old (by omega) hq pat

/-- The Pell defect doubles while the denominator grows at least threefold. -/
theorem family (t : ℕ) :
    ∃ r q : ℕ, 0 < r ∧ r < q ∧ 2^t ≤ q ∧
      r^2 + 2*r*q = q^2 + 2^t ∧ Family r q := by
  induction t with
  | zero =>
    refine ⟨1,2,by decide,by decide,by decide,by decide,2,{0,1},?_,base⟩
    simp
  | succ t ih =>
    obtain ⟨r,q,hr,hq,le,eq,old⟩ := ih
    refine ⟨r+q,r+3*q,by omega,by omega,?_,?_, advance old hq.le (by omega)⟩
    · rw [pow_succ]; omega
    · rw [pow_succ 2 t]; nlinarith only [eq]

theorem approximate (a b : ℕ) (cut : b^2 < a^2 + 2*a*b) :
    ∃ r q : ℕ, 0 < r ∧ r < q ∧ r*b ≤ a*q ∧ Family r q := by
  let t := 2*b^2
  obtain ⟨r,q,hr,hq,le,eq,h⟩ := family t
  refine ⟨r,q,hr,hq,?_,h⟩
  have big : 2*b^2 ≤ 2^t := (Nat.lt_two_pow_self (n := t)).le
  have err : 2^t*b^2 ≤ q^2 := by
    calc
      _ ≤ 2^t * (2*b^2) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ q*q := Nat.mul_le_mul le (big.trans le)
      _ = _ := by ring
  have bound : (r*b)^2 + 2*(r*b)*(q*b) ≤ (a*q)^2 + 2*(a*q)*(q*b) := by
    have u := Nat.mul_le_mul_right (b^2) eq.le
    have v := Nat.mul_le_mul_right (q^2) (show b^2+1 ≤ a^2+2*a*b from cut)
    nlinarith only [u,v,err]
  by_contra! bad
  exact (not_lt_of_ge bound) (Nat.add_lt_add_of_lt_of_le
    (Nat.pow_lt_pow_left bad (by decide : 2 ≠ 0))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bad.le)))
end Vertical
