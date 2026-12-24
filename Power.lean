module
public import Balance
public import Loss
@[expose] public section
open Finset
namespace Piles.Slice

theorem short {k : ℕ} {m B A : ℤ} (hk : 0 < k) (hm : 8 ≤ m)
    (root : (k:ℤ) ≤ m^3) (big : 4096*(k:ℤ)^3*m^2 ≤ B)
    (ha : 0 ≤ A) (ha' : A ≤ tri k+k)
    (w : Idx k → ℤ) (hw : ∀ i, 0 ≤ w i) (mass : (k:ℤ)*k*B ≤ ∑ i, w i)
    (cap : Cap w (k*B+A)) : ¬ LongWord w := by
  intro hl
  let T := B/m
  let S := k*B+A
  have kp : (1:ℤ) ≤ k := by omega
  obtain ⟨bp,bscale,kT,ht,tlow,tm,thigh⟩ := scales kp hm big
  have h1 : 1 ≤ (k:ℤ)^2 := by nlinarith
  have h2 : (k:ℤ)^2 ≤ (k:ℤ)^3 := by linarith only [mul_le_mul_of_nonneg_right kp (sq_nonneg (k:ℤ))]
  have ha2 : A ≤ (k:ℤ)^2 := by linarith only [ha',twice hk,h1,kp,
    show (k:ℤ) ≤ (k:ℤ)^2 by nlinarith]
  have hs : 0 ≤ S := by unfold S; positivity
  have hS : k*B ≤ S ∧ S ≤ k*B+T := by unfold S T; omega
  have total := total_budget hk (by omega) ha ha' (show S = k*B+A from rfl) mass
  have hH := nonnegative hw hs cap
  have hE : 0 ≤ energy w B := sum_nonneg fun _ _ => sq_nonneg _
  have small : 4*energy w B < B^2 := by
    linarith only [total,hH,mul_le_mul_of_nonneg_left h2 bp.le,
      mul_lt_mul_of_pos_left bscale bp,show 0 < B*(k:ℤ)^3 by positivity]
  have sz := all_close w bp small
  have pos (i) : 0 < w i := by have := sz i; omega
  obtain ⟨X,Y,L,M⟩ := packing w pos cap
  have cost := two_axis hk L M hs sz hS ht (by dsimp [T]; omega) tm
  have long := long_energy hk (by omega : 2*A ≤ B) bp.le rfl cap hl
  exact absorb kp hm root big bp (show 0 < T by dsimp [T]; omega)
    tlow thigh hE total cost long

end Piles.Slice

namespace Piles
theorem slice_uniform (k : ℕ) (hk : 2 ≤ k) (m : ℤ) (hm : 8 ≤ m)
    (root : (k:ℤ) ≤ m^3) : Uniform k (4096*(k:ℤ)^3*m^2) := by
  have kp : (1:ℤ) ≤ k := by omega
  have h2 : (k:ℤ) ≤ (k:ℤ)^3 := by
    have hh : 1 ≤ (k:ℤ)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg k)]
  have base : (k:ℤ) ≤ 4096*(k:ℤ)^3*m^2 := by
    have hh : 1 ≤ m^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (k:ℤ)^3 by positivity),h2,kp]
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
  exact Slice.short (by omega) hm root big (by unfold A; omega) (by unfold A; omega)
    w hw (by rw [hwN]; omega) hcap long

#print axioms slice_uniform
end Piles
