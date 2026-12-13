module

public import TwoMoment

@[expose] public section

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)

variable [CharP K p]

omit hp in
/-- A sign vector summing to zero has exactly half of either sign.
The interval bound rules out nonzero multiples of the characteristic. -/
lemma half (h : 2 < p) (f : I → K) (sign : ∀ i, f i = 1 ∨ f i = -1)
    (zero : ∑ i, f i = 0) (card : Fintype.card I = p+1) :
    ∃ m : ℕ, 2*m = p+1 ∧ ∏ i, f i = (-1:K)^m := by
  let S := univ.filter (fun i => f i = -1)
  have e (i : I) : f i = if i ∈ S then -1 else 1 := by
    rcases sign i with g|g
    · simp [S,g]
    · simp [S,g]
  have q : (2:K) * (S.card:K) = 1 := by
    have g (i : I) : f i = 1 - (if i ∈ S then 2 else 0) := by
      rw [e]; split <;> ring
    conv_lhs at zero => arg 2; ext i; rw [g]
    simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← sum_filter,
      show (univ.filter fun i => i ∈ S) = S by ext; simp,card,Nat.cast_add,Nat.cast_one,
      CharP.cast_eq_zero K p] at zero
    grind
  have pos : 1 ≤ 2*S.card := by
    by_contra! t
    rw [show S.card = 0 by omega,Nat.cast_zero,mul_zero] at q
    exact zero_ne_one q
  have d : p ∣ 2*S.card - 1 := by
    rw [← CharP.cast_eq_zero_iff K p,Nat.cast_sub pos,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_one,q,sub_self]
  have bound := S.card_le_univ
  obtain ⟨k,hk⟩ := d
  have lim : k < 3 := by
    by_contra! a
    have t := Nat.mul_le_mul_left p a
    omega
  have eq : 2*S.card = p+1 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl <;> omega
  refine ⟨S.card,eq,?_⟩
  conv_lhs => arg 2; ext i; rw [e]
  rw [← prod_filter,show (univ.filter fun i => i ∈ S) = S by ext; simp,prod_const]

def ratio (B Y : Matrix I I K) (x y i j : I) : K :=
  (B x i * Y i y) * (B y j * Y j x)

omit [Fintype I] [DecidableEq I] [CharP K p] in
lemma ratio_mul (B Y : Matrix I I K) (flat : Flat B Y) (x y z i j : I) :
    ratio B Y x y i j * ratio B Y y z i j = ratio B Y x z i j := by
  unfold ratio
  calc
    _ = (B y i * Y i y) * (B y j * Y j y) * ((B x i * Y i z) * (B z j * Y j x)) := by ring
    _ = _ := by rw [flat,flat,one_mul,one_mul]

omit [Fintype I] [DecidableEq I] [CharP K p] in
lemma ratio_sign (B Y : Matrix I I K) (flat : Flat B Y) (x y i j : I)
    (e : g B Y x y i j = g B Y x y j i) :
    ratio B Y x y i j = 1 ∨ ratio B Y x y i j = -1 := by
  have eq (r t : I) : g B Y x y r t = 1 - ratio B Y x y r t := by
    simp only [g,wedge,proj,of_apply,ratio]
    rw [show Y r x * B x r = 1 by rw [mul_comm,flat],
        show Y t y * B y t = 1 by rw [mul_comm,flat]]
    ring
  rw [eq,eq] at e
  have z : ratio B Y x y i j = ratio B Y y x i j := by
    rw [sub_right_inj] at e
    rw [e]
    unfold ratio
    ring
  have unit : ratio B Y x y i j ^ 2 = 1 := by
    rw [sq,show ratio B Y x y i j * ratio B Y x y i j =
      ratio B Y x y i j * ratio B Y y x i j by rw [z],ratio_mul B Y flat]
    rw [ratio,flat,flat,one_mul]
  exact sq_eq_one_iff.mp unit

theorem divisible (h : 2 < p) (B Y : Matrix D D K) (by' : B * Y = 1) (flat : Flat B Y)
    (e : ∀ x y i j, x ≠ y → i ≠ j → g B Y x y i j = g B Y x y j i) :
    4 ∣ p+1 := by
  let j : D := none
  have pr (x y : D) (xy : x ≠ y) :
      ∏ i, ratio B Y x y i j = (-1:K)^((p+1)/2) := by
    have z : ∑ i, ratio B Y x y i j = 0 := by
      simp only [ratio,← sum_mul,← Matrix.mul_apply,by',one_apply_ne xy,zero_mul]
    have sign (i : D) : ratio B Y x y i j = 1 ∨ ratio B Y x y i j = -1 := by
      apply ratio_sign B Y flat
      by_cases ij : i = j
      · rw [ij]
      · exact e x y i j xy ij
    obtain ⟨m,hm,v⟩ := half h _ sign z (by simp [ZMod.card])
    rw [v,show (p+1)/2 = m by omega]
  let x : D := some 0
  let y : D := some 1
  have xy : x ≠ y := by simp [x,y]
  have jx : j ≠ x := by simp [j,x]
  have jy : j ≠ y := by simp [j,y]
  have q : (∏ i, ratio B Y j x i j) * (∏ i, ratio B Y x y i j) =
      ∏ i, ratio B Y j y i j := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => ratio_mul _ _ flat _ _ _ _ _
  rw [pr j x jx,pr x y xy,pr j y jy] at q
  have odd := hp.out.odd_of_ne_two (by omega)
  by_contra ne
  have o : Odd ((p+1)/2) := by
    obtain ⟨k,hk⟩ := odd
    exact ⟨(p+1)/4,by omega⟩
  rw [o.neg_one_pow] at q
  exact odd_ne K h (by grind)

end PrimeRota.Two
