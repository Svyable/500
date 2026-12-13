module

public import Puncture

@[expose] public section

/-! A strict improvement over base 3/2 is equivalent to one for the
intersection of two restrictions, both imposed on the very same code. -/
set_option autoImplicit false
namespace Contact399
open Finset ProofAtlas500.Trifference

def hard (n : ℕ) (C : Finset (W n)) : Prop :=
  far n C ∧ ∀ x ∈ C, density C * (2:ℚ)^n ≤ 8 * ∑ y ∈ C, edge x y

theorem small_case {n : ℕ} (C : Finset (W n)) (h : density C ≤ 28*rho^n) :
    C.card * 200000^n ≤ 28 * 299997^n := by
  have e := mul_le_mul_of_nonneg_right h (pow_nonneg (by norm_num : (0:ℚ) ≤ 300000) n)
  unfold density at e
  rw [mul_assoc,mul_assoc (28:ℚ),← mul_pow,← mul_pow,
    show (2/3:ℚ) * 300000 = 200000 by norm_num,
    show rho * 300000 = 299997 by unfold rho; norm_num] at e
  exact_mod_cast e

theorem core_or_small {n : ℕ} {C : Finset (W n)}
    (h : Contact399.Trifferent C) (hf : far n C) :
    C.card * 200000^n ≤ 28 * 299997^n ∨
    ∃ B ⊆ C, C.card ≤ 2 * B.card ∧ Contact399.Trifferent B ∧ hard n B := by
  rcases le_total (density C) (28*rho^n) with e|e
  · exact .inl (small_case C e)
  obtain ⟨B,bs,size,good,deg⟩ := middle_core h e
  refine .inr ⟨B,bs,size,good,fun x hx y hy => hf x (bs hx) y (bs hy),?_⟩
  intro x mx
  have d : density B ≤ density C := mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_le_card bs) (pow_nonneg (by norm_num) _)
  exact (mul_le_mul_of_nonneg_right d (pow_nonneg (by norm_num) _)).trans (deg x mx)

theorem focus {a b : ℕ} (ab : 299997*b ≤ 200000*a) :
    Bound free a b ↔ Bound hard a b := by
  have old : 5997*b ≤ 4000*a := by omega
  rw [far_iff old]
  constructor
  · rintro ⟨c,N,h⟩
    exact ⟨c,N,fun n hn C hc hh => h n hn C hc hh.1⟩
  rintro ⟨c,N,h⟩
  refine ⟨28+2*c,N,?_⟩
  intro n hn C hc hf
  rcases core_or_small hc hf with low|⟨B,_,size,good,hh⟩
  · apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 200000) (n := n))
    calc
      _ = C.card * 200000^n * b^n := by ring
      _ ≤ 28 * 299997^n * b^n := Nat.mul_le_mul_right _ low
      _ = 28 * (299997*b)^n := by rw [mul_pow,mul_assoc]
      _ ≤ 28 * (200000*a)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ab _)
      _ ≤ _ := by
        rw [mul_pow,mul_comm (200000^n),← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · have u := (Nat.mul_le_mul_right (b^n) size)
    have v := h n hn B good hh
    rw [mul_assoc] at u
    rw [add_mul,mul_assoc 2 c]
    omega

/-- The unrestricted strict rate problem with a minimum distance and
a lower bound on every vertex's middle-distance weighted degree. -/
theorem strict_iff : BeatsElias free ↔ BeatsElias hard := by
  constructor
  · rintro ⟨a,b,hb,hs,c,N,h⟩
    exact ⟨a,b,hb,hs,c,N,fun n hn C hc _ => h n hn C hc trivial⟩
  rintro ⟨a,b,hb,hs,bd⟩
  by_cases e : 299997*b ≤ 200000*a
  · exact ⟨a,b,hb,hs,(focus e).mpr bd⟩
  refine ⟨299997,200000,by decide,by decide,(focus (by decide)).mpr ?_⟩
  obtain ⟨c,N,h⟩ := bd
  refine ⟨c,N,fun n hn C hc hh => ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hb (n := n))
  rw [mul_right_comm,mul_assoc c,← mul_pow]
  apply (Nat.mul_le_mul_right _ (h n hn C hc hh)).trans
  rw [mul_assoc,← mul_pow,mul_comm a 200000]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end Contact399
