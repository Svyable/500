module
/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
public import Rectangular
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Zify

@[expose] public section


/-! Adjacent degree prices: two integer wallets, no factorial denominator. -/
namespace Trifference.ThreeBlock
open Finset
open scoped Classical
set_option maxHeartbeats 2000000

private theorem wallet_degree (p x : ℕ) :
    x * (2*p+1-x) ≤ p*(p+1) := by
  by_cases hx : x ≤ 2*p+1
  · have hz : (x:ℤ) * (2*(p:ℤ)+1-(x:ℤ)) ≤ (p:ℤ)*((p:ℤ)+1) := by
      by_cases h : x ≤ p
      · have u : (x:ℤ) ≤ p := by exact_mod_cast h
        have pos : 0 ≤ ((p:ℤ)-x)*((p:ℤ)-x+1) :=
          mul_nonneg (by omega) (by omega)
        nlinarith only [pos]
      · have u : (p:ℤ)+1 ≤ x := by omega
        have pos : 0 ≤ ((x:ℤ)-p)*((x:ℤ)-p-1) :=
          mul_nonneg (by omega) (by omega)
        nlinarith only [pos]
    zify [hx]
    exact hz
  · rw [Nat.sub_eq_zero_of_le (by omega : 2*p+1≤x), mul_zero]
    exact Nat.zero_le _

/-- Shifting a wallet down by at least two units rebates more than
the shift itself. Zero shift keeps the original capacity. -/
def rebate (i : ℕ) : ℕ := if i=0 then 0 else i+1

theorem shifted_wallet (p i x : ℕ) (hp : 2≤p) (hi : i=0 ∨ 2≤i)
    (hb : 1+rebate i ≤ p*(p+1)) :
    x*(2*p+1-i-x+(if x=1 then 1 else 0)) ≤ p*(p+1)-rebate i := by
  by_cases e : x=1
  · subst x
    simp only [ite_true,one_mul]
    have p3 := Nat.mul_le_mul_left p (show 3≤p+1 by omega)
    rcases hi with rfl|hi
    · simp [rebate]
      omega
    · simp only [rebate,show i≠0 by omega,ite_false] at hb ⊢
      omega
  have z : (if x=1 then 1 else 0)=0 := by simp [e]
  rw [z,add_zero]
  rcases hi with rfl|hi
  · simpa [rebate] using wallet_degree p x
  · by_cases hs : 2*p+1≤i+x
    · have eq : 2*p+1-i-x=0 := by omega
      rw [eq,mul_zero]
      exact Nat.zero_le _
    by_cases hx : x=0
    · simp [hx]
    have hx2 : 2≤x := by omega
    have eq : x*(2*p+1-x)=x*(2*p+1-i-x)+x*i := by
      rw [←Nat.mul_add]
      congr 1
      omega
    have h := wallet_degree p x
    rw [eq] at h
    have h2 := Nat.mul_le_mul_right i hx2
    have h3 : i+1≤x*i := by omega
    simp [rebate,show i≠0 by omega]
    omega

variable {W A B C : Type*} {s : Finset W} {a : W → A} {b : W → B}
variable {c : W → C}

/-- All adjacent supporting lines, for simple projections. -/
theorem adjacent_simple_cap [Fintype A] [Fintype B] [Fintype C]
    (h : Separates s a b c) (f : Faithful s a b c)
    (simple : ∀ x ∈ s, ∀ y ∈ s, a x = a y → b x = b y → x = y)
    (r d : ℕ) (hr : 2≤r) (hd : 2≤d)
    (sum : r+d = Fintype.card C+1)
    (wr : r+d ≤ r*(r-1)) (wd : r+d ≤ d*(d+1)) :
    s.card*(r+d) ≤ Fintype.card A*(r*(r-1))+Fintype.card B*(d*(d+1)) := by
  have row (x : ℕ) : x*(2*(r-1)+1-x) ≤ r*(r-1) := by
    have e : r-1+1=r := by omega
    simpa only [e, Nat.mul_comm] using wallet_degree (r-1) x
  have col (x : ℕ) : x*(2*d+1-x+(if x=1 then 1 else 0)) ≤ d*(d+1) := by
    by_cases e : x=1
    · subst x
      simp only [ite_true, one_mul]
      have h2 := Nat.mul_le_mul_right (d+1) hd
      omega
    · simp only [ite_false, e, add_zero]
      exact wallet_degree d x
  have pay (x y : ℕ) (hx : 0<x) (hy : 0<y)
      (ds : x+y≤Fintype.card C+1) :
      r+d+(if y=1 then 1 else 0) ≤
        (2*(r-1)+1-x)+(2*d+1-y+(if y=1 then 1 else 0)) := by
    omega
  have cap := tariff_cap (t := core s a b) (filter_subset _ _)
    (fun _ hx => hx) (fun _ hx _ _ _ => .inl hx) h f simple
    (r+d) (r*(r-1)) (d*(d+1)) (fun x => 2*(r-1)+1-x)
    (fun x => 2*d+1-x+(if x=1 then 1 else 0)) wr wd row col pay
  omega

/-- Every word in a multiply occupied projected cell has a private ink.
Remove all such words; the number removed is at most the palette size. -/
theorem private_collision_budget [Fintype C]
    (h : Separates s a b c) (f : Faithful s a b c) :
    let bad := s.filter fun x => ∃ y ∈ s, x ≠ y ∧ a x=a y ∧ b x=b y
    bad.card ≤ Fintype.card C := by
  dsimp only
  refine (card_le_card_of_injOn c (t := (univ : Finset C)) (fun _ _ => mem_univ _) ?_).trans (card_le_univ _)
  · intro x hx y hy eq
    by_contra ne
    obtain ⟨z,hz,xz,ea,eb⟩ := (mem_filter.mp hx).2
    exact private_of_collision h f (mem_filter.mp hx).1 hz xz ea eb
      ⟨y,(mem_filter.mp hy).1,ne,eq⟩

/-- Every adjacent supporting line applies to arbitrary projected cells
with an additive error of at most one palette. -/
theorem adjacent_cap [Fintype A] [Fintype B] [Fintype C]
    (h : Separates s a b c) (f : Faithful s a b c)
    (r d : ℕ) (hr : 2≤r) (hd : 2≤d)
    (sum : r+d = Fintype.card C+1)
    (wr : r+d ≤ r*(r-1)) (wd : r+d ≤ d*(d+1)) :
    s.card*(r+d) ≤ Fintype.card A*(r*(r-1))+
      Fintype.card B*(d*(d+1))+Fintype.card C*(r+d) := by
  let bad := s.filter fun x => ∃ y ∈ s, x ≠ y ∧ a x=a y ∧ b x=b y
  let good := s \ bad
  have sub : good ⊆ s := sdiff_subset
  have h' : Separates good a b c := fun x hx y hy z hz xy xz yz =>
    h x (sub hx) y (sub hy) z (sub hz) xy xz yz
  have f' : Faithful good a b c := fun x hx y hy u v w =>
    f x (sub hx) y (sub hy) u v w
  have simple : ∀ x ∈ good, ∀ y ∈ good, a x=a y → b x=b y → x=y := by
    intro x hx y hy u v
    by_contra ne
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨sub hx,y,sub hy,ne,u,v⟩)
  have cap := adjacent_simple_cap h' f' simple r d hr hd sum wr wd
  have bc : bad.card ≤ Fintype.card C := private_collision_budget h f
  have eq : good.card+bad.card=s.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have bc' := Nat.mul_le_mul_right (r+d) bc
  rw [←eq,add_mul]
  omega

#print axioms wallet_degree
#print axioms shifted_wallet
#print axioms adjacent_simple_cap
#print axioms private_collision_budget
#print axioms adjacent_cap
end Trifference.ThreeBlock
