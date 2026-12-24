module
public import Bracket
public import Half
public import Scale
public import Collective
@[expose] public section
open Finset
namespace Piles.Slice

theorem cubic_short {k : ℕ} {B A : ℤ} (hk : 0 < k)
    (big : 1073741824*(k:ℤ)^3 ≤ B)
    (ha : 0 ≤ A) (ha' : A ≤ tri k+k)
    (w : Idx k → ℤ) (hw : ∀ i, 0 ≤ w i) (mass : (k:ℤ)*k*B ≤ ∑ i, w i)
    (cap : Cap w (k*B+A)) : ¬ LongWord w := by
  intro hl
  let S : ℤ := k*B+A
  let T := fine k B (energy w B)
  let U := B/8
  have kp : (1:ℤ) ≤ k := by omega
  have h1 : 1 ≤ (k:ℤ)^2 := by nlinarith
  have h2 : (k:ℤ)^2 ≤ (k:ℤ)^3 := by linarith only [mul_le_mul_of_nonneg_right kp (sq_nonneg (k:ℤ))]
  have ha2 : A ≤ (k:ℤ)^2 := by nlinarith [twice hk]
  have bp : 0 < B := by omega
  have hs : 0 ≤ S := by unfold S; positivity
  have total := total_budget hk (by omega) ha ha' (show S = k*B+A from rfl) mass
  have hH : 0 ≤ holes w S := nonnegative hw hs cap
  have hE : 0 ≤ energy w B := sum_nonneg fun _ _ => sq_nonneg _
  have both : holes w S + energy w B ≤ 3*B*(k:ℤ)^3 := by
    linarith only [total,mul_le_mul_of_nonneg_left h2 bp.le]
  have ub : holes w S ≤ 3*B*(k:ℤ)^3 := by omega
  have small : 4*energy w B < B^2 := by
    linarith only [both,hH,mul_le_mul_of_nonneg_left big bp.le,show 0 < B*(k:ℤ)^3 by positivity]
  have sz := all_close w bp small
  have pos (i) : 0 < w i := by have := sz i; omega
  obtain ⟨X,Y,L,M⟩ := packing w pos cap
  obtain ⟨tlo,ht,tu,tl⟩ := fine_bounds kp big hE (by omega)
  have tp : 2*(k:ℤ)^2 ≤ T := tlo
  have hU : k*B ≤ S ∧ S ≤ k*B+U := by unfold S U; omega
  have hT : k*B ≤ S ∧ S ≤ k*B+T := by unfold S; omega
  have h6 : 6*U < B := by unfold U; omega
  have step (P Q : Idx k → ℤ) (l : Sweep P Q w S) (m : Sweep Q P w S) :
      Refines Q w S B U T := by
    intro y good gy
    have c := collective l m hs sz (show S = k*B+A from rfl) ha (by omega) bp hk h6
      (by unfold U; omega) good
    exact ⟨by omega,refine_estimate kp bp rfl ha ha2 gy ub hE tl c⟩
  have cost := half_loss hk L M hs sz hT ht (by omega) hU h6
    (by unfold U; omega) (by unfold U; omega) (step X Y L M) (step Y X M L)
  have long := long_energy (S := S) hk (by omega : 2*A ≤ B) bp.le rfl cap hl
  exact cubic_absorb kp big bp hE ub total tu cost long

end Piles.Slice
namespace Piles

theorem cubic_uniform (k : ℕ) (hk : 2 ≤ k) : Uniform k (1073741824*(k:ℤ)^3) := by
  have kp : (1:ℤ) ≤ k := by omega
  have h2 : (k:ℤ) ≤ (k:ℤ)^3 := by
    have hh : 1 ≤ (k:ℤ)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg k)]
  have base : (k:ℤ) ≤ 1073741824*(k:ℤ)^3 := by omega
  rw [uniform_iff k (by omega) _ base]
  intro B big r hr _ w hw hwN long cap
  have hs : rootCeil r ≤ k := by
    unfold rootCeil; split
    · omega
    · exact Nat.sqrt_lt.mpr (by omega)
  have htri : 1 ≤ tri k := by
    rw [tri_eq]
    have := Nat.mul_le_mul_left k (show 1 ≤ k-1 by omega)
    omega
  let A : ℤ := tri k+rootCeil r-1
  have hcap : Cap w (k*B+A) := by
    simpa [A,sub_eq_add_neg,add_assoc] using cap
  exact Slice.cubic_short (by omega) big (by unfold A; omega) (by unfold A; omega)
    w hw (by rw [hwN]; omega) hcap long

/-- The least uniform block threshold has cubic order in the side length. -/
theorem cubic_order (k : ℕ) (hk : 131 ≤ k) :
    ∃ b : ℤ, IsLeast {a : ℤ | Uniform k a} b ∧
      (k:ℤ)^3 < 1728*b ∧ b ≤ 1073741824*(k:ℤ)^3 := by
  obtain ⟨b,hb,low,_⟩ := threshold_bracket k hk
  have le : (k:ℤ) ≤ 3*↑((k-3)/2) := by omega
  have h := pow_le_pow_left₀ (Int.natCast_nonneg k) le 3
  exact ⟨b,hb,by linarith only [h,low],hb.2 (cubic_uniform k (by omega))⟩

/-- The signed comparison also settles the intermediate 10/3 target. -/
theorem ten_thirds (k : ℕ) (hk : 131 ≤ k) :
    ∃ b : ℤ, IsLeast {a : ℤ | Uniform k a} b ∧ b^3 ≤ 2^90*(k:ℤ)^10 := by
  obtain ⟨b,hb,lo,hi⟩ := cubic_order k hk
  have bp : 0 ≤ b := by have := uniform_lower k (by omega) hb.1; omega
  have kp : (1:ℤ) ≤ k := by omega
  refine ⟨b,hb,(pow_le_pow_left₀ bp hi 3).trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_right kp (show 0 ≤ (k:ℤ)^9 by positivity)]

#print axioms cubic_uniform
#print axioms cubic_order
#print axioms ten_thirds
end Piles
