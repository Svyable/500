module

public import Reduction

@[expose] public section

/-! Invert the binary box transform on a block. A one-sided bound on all
box counts gives a two-sided bound on every pattern frequency. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n k : ℕ}

def signAt (z q : Fin 3) : ℤ := if z = q then -1 else 1
def parity (z q : W k) : ℤ := ∏ i, signAt (z i) (q i)

theorem signs (z q : W k) : parity z q = 1 ∨ parity z q = -1 := by
  have h : parity z q * parity z q = 1 := by
    rw [parity,← prod_mul_distrib]
    apply prod_eq_one
    intro i _
    unfold signAt
    split <;> norm_num
  exact mul_self_eq_one_iff.mp h

theorem signed_sum (z : W k) : ∑ q, parity z q = 1 := by
  have e : ∀ a : Fin 3, ∑ b, signAt a b = 1 := by decide +kernel
  unfold parity
  rw [← Fintype.prod_sum (fun i (b : Fin 3) => signAt (z i) b)]
  simp [e]

theorem invert_box (z x : W k) :
    (∑ q, if Avoids q x then parity z q else 0) = if x = z then (2:ℤ)^k else 0 := by
  have e : ∀ a c : Fin 3, (∑ b, if c ≠ b then signAt a b else 0) =
      if c = a then 2 else 0 := by decide +kernel
  have t := Fintype.prod_sum (fun i (b : Fin 3) => if x i ≠ b then signAt (z i) b else 0)
  simp only [e,prod_ite_zero,mem_univ,forall_const,prod_const,card_univ,Fintype.card_fin] at t
  simp only [← funext_iff] at t
  refine Eq.trans ?_ t.symm
  refine sum_congr rfl fun q _ => ?_
  unfold Avoids parity
  split <;> simp

noncomputable def blockBox (C : Finset (W n)) (f : Fin 4 → Fin n) (q : W 4) :=
  C.filter fun x => Avoids q (x ∘ f)

def countAt (C : Finset (W n)) (f : Fin 4 → Fin n) (z : W 4) :=
  (C.filter fun x => x ∘ f = z).card

theorem transform (C : Finset (W n)) (f : Fin 4 → Fin n) (z : W 4) :
    (∑ q, parity z q * ((blockBox C f q).card:ℤ)) = 16 * (countAt C f z:ℤ) := by
  have e (q : W 4) : parity z q * ((blockBox C f q).card:ℤ) =
      ∑ x ∈ C, if Avoids q (x ∘ f) then parity z q else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]; rfl
  simp_rw [e]
  rw [sum_comm]
  simp_rw [invert_box]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem unsigned (C : Finset (W n)) (f : Fin 4 → Fin n) :
    (∑ q, ((blockBox C f q).card:ℤ)) = 16 * (C.card:ℤ) := by
  have e (q : W 4) : ((blockBox C f q).card:ℤ) =
      ∑ x ∈ C, if Avoids q (x ∘ f) then 1 else 0 := by rw [sum_boole]; rfl
  simp_rw [e]
  rw [sum_comm]
  have h (x : W 4) : (∑ q, if Avoids q x then (1:ℤ) else 0) = 16 := by
    have p : ∀ c : Fin 3, (∑ b, if c ≠ b then (1:ℤ) else 0) = 2 := by decide +kernel
    have t := Fintype.prod_sum (fun i (b : Fin 3) => if x i ≠ b then (1:ℤ) else 0)
    simp only [p,prod_boole,mem_univ,forall_const,prod_const,card_univ,Fintype.card_fin] at t
    refine Eq.trans ?_ t.symm
    refine sum_congr rfl fun q _ => ?_
    unfold Avoids
    split <;> simp
  simp_rw [h]
  rw [sum_const,nsmul_eq_mul,mul_comm]

/-- Every four distinct coordinates realize every ternary pattern,
with frequency between 1/82 and 1/80. -/
def Balanced (C : Finset (W n)) : Prop :=
  ∀ f : Fin 4 → Fin n, Function.Injective f → ∀ z : W 4,
    C.card ≤ 82 * countAt C f z ∧ 80 * countAt C f z ≤ C.card

theorem balance (C : Finset (W n))
    (cap : ∀ f : Fin 4 → Fin n, Function.Injective f → ∀ q : W 4,
      100000 * (blockBox C f q).card ≤ 19755 * C.card) : Balanced C := by
  intro f hf z
  have ub (q : W 4) : 100000 * ((blockBox C f q).card:ℤ) ≤ 19755 * (C.card:ℤ) := by
    exact_mod_cast cap f hf q
  have low := sum_le_sum (s := univ) fun q _ => mul_le_mul_of_nonneg_left (ub q)
    (show 0 ≤ 1 - parity z q by rcases signs z q with h|h <;> omega)
  have high := sum_le_sum (s := univ) fun q _ => mul_le_mul_of_nonneg_left (ub q)
    (show 0 ≤ 1 + parity z q by rcases signs z q with h|h <;> omega)
  have card : Fintype.card (W 4) = 81 := by simp [W]
  simp only [sub_mul,add_mul,one_mul,mul_left_comm (parity z _),
    sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,signed_sum,transform,
    unsigned,sum_const,card_univ,card,nsmul_eq_mul] at low high
  omega

end Contact399
