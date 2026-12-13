module

public import Conflict

@[expose] public section

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks Function
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)

variable {K : Type*} [Field K] [CharP K p]

theorem available (h : 5 ≤ p) (a b : D) (ab : a ≠ b)
    (B : Matrix D D K) (nb : B.det ≠ 0) :
    ∃ r, placed (couple a b 1 B r) ≠ 0 := by
  by_contra! fail
  have odd : 2 < p := by omega
  obtain ⟨flat,sign,_⟩ := rigidity odd a b ab B nb fail
  have by' := mul_nonsing_inv B (isUnit_iff_ne_zero.mpr nb)
  have size : (Fintype.card D : K) = 1 := by simp [ZMod.card]
  let l : D := none
  let m : D := some 0
  let n : D := some 1
  have lm : l ≠ m := by simp [l,m]
  have ln : l ≠ n := by simp [l,n]
  have mn : m ≠ n := by simp [m,n]
  have ne : (1:K) ≠ -1 := by have := odd_ne K odd; grind
  obtain ⟨j,q,r⟩ := occurs B B⁻¹ flat sign by' size l m n l lm ln mn 1 (-1)
    (.inl rfl) (.inr rfl)
  obtain ⟨k,s,t⟩ := occurs B B⁻¹ flat sign by' size l m n l lm ln mn (-1) 1
    (.inr rfl) (.inl rfl)
  have lj : l ≠ j := fun e => ne ((unit_ratio _ _ flat l n l).symm.trans (by rwa [← e] at r))
  have lk : l ≠ k := fun e => ne ((unit_ratio _ _ flat l m l).symm.trans (by rwa [← e] at s))
  have jk : j ≠ k := fun e => ne (q.symm.trans (by rwa [← e] at s))
  obtain ⟨x,y,z,x0,y0,z0,xy,xz,yz⟩ := fresh3 h l j k lj lk jk
  exact conflict odd ab lj lk jk x0 B B⁻¹ nb by' flat fail l m lm
    (forced h ab lj lk jk x0 y0 z0 xy xz yz B B⁻¹ nb by' flat sign fail l m n lm ln mn q r s t)

end PrimeRota.Two
