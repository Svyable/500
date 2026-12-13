import Conflict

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

/-- Choose the second row after seeing that basis alone, with the first row fixed. -/
theorem start_pair (h : 5 ≤ p) (a b : D) (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    ∃ r, placed (couple a b A B r) ≠ 0 := by
  have ne : (B * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
    rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
    exact one_ne_zero
  by_contra! bad
  obtain ⟨r,n⟩ := available h _ _ ab _ ne
  exact transport _ _ ab _ _ _ ha n (bad r)

open Function in
/-- No initial batch. The first permutation can be the identity. -/
theorem online_five (K : Type*) [Field K] [CharP K p] (h : 5 ≤ p) :
    Wins (p+1) ∅ (fun _ => (1 : Matrix D D K)) (fun _ => 1) := by
  have k : p = (p-1)+1 := by omega
  rw [Wins]
  intro a _ A ha
  refine ⟨1,?_⟩
  have step (n : ℕ) (e : n + 1 = p) :
      Wins (n+1) (insert a ∅) (update (fun _ => 1) a A) (update (fun _ => 1) a 1) := by
    rw [Wins]
    intro b fresh B hb
    have ab : a ≠ b := by simpa [eq_comm] using fresh
    obtain ⟨r,q⟩ := start_pair h a b ab A B ha hb
    refine ⟨r,play n ?_ ?_⟩
    · simp [ab.symm,ZMod.card]
      omega
    · unfold ready
      convert q using 2
      funext i j
      by_cases ia : i = a
      · subst i; simp [couple,ab]
      by_cases ib : i = b
      · subst i; simp [couple,ab.symm]
      simp [couple,ia,ib]
  simpa only [← k] using step (p-1) k.symm

end PrimeRota.Two
#print axioms PrimeRota.Two.online_five
