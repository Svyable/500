module

public import Rival

@[expose] public section

/-! Simultaneous avoidance of lists of rival words and masks. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {B Q L R : Finset (W n)} {x y : W n}

noncomputable def toll (R : Finset (W n)) (x y : W n) :=
  ∑ r ∈ R, MaskTail.badWeight x y r

theorem toll_nonneg (R : Finset (W n)) (x y : W n) : 0 ≤ toll R x y :=
  sum_nonneg fun _ _ => MaskTail.bad_nonneg _ _ _

def Unused (R : Finset (W n)) (q : W n) : Prop :=
  ∀ r ∈ R, ¬MaskTail.Crowded r q

theorem unused_pin (l : Live Q x y) (low : toll R x y < eps n * edge x y)
    {I : Finset (Fin n)} (sub : I ⊆ agreements x y)
    (small : 12000 * (I.card + 1) ≤ n) (z : W n) :
    ∃ q ∈ Q, q ∈ partners x y ∧ Agree I q z ∧ Unused R q := by
  let P := pinned x y I z
  let U := Q ∩ partners x y
  have cp : (P.card:ℚ) * (3:ℚ)^I.card = (3:ℚ)^(agreements x y).card := by
    have h := pinned_count (x := x) (y := y) sub z
    rw [partner_count] at h
    exact_mod_cast h
  have frac := mul_le_mul_of_nonneg_left (mask_budget small) (Nat.cast_nonneg (α := ℚ) P.card)
  rw [pow_succ,mul_left_comm (eps n),← mul_assoc,cp] at frac
  have sz : (P.card:ℚ) + U.card ≤ (partners x y).card + ((P ∩ U).card:ℚ) := by
    have e := card_union_add_card_inter P U
    have d : P ∪ U ⊆ partners x y := union_subset (filter_subset _ _) inter_subset_right
    exact_mod_cast (show P.card + U.card ≤ (partners x y).card + (P ∩ U).card by
      have := card_le_card d; omega)
  rw [partner_count,Nat.cast_pow,Nat.cast_ofNat] at sz
  have big : eps n * (3:ℚ)^(agreements x y).card ≤ (P ∩ U).card := by
    have e : (1-eps n) * (3:ℚ)^(agreements x y).card < U.card := l.frequent
    linarith only [e,sz,frac, mul_nonneg (eps_pos n).le
      (pow_nonneg (by norm_num : (0:ℚ) ≤ 3) (agreements x y).card)]
  by_contra! fail
  apply low.not_ge
  have total := share_total x y
  rw [partner_count,Nat.cast_pow,Nat.cast_ofNat] at total
  rw [← total,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right big (share_nonneg _ _)).trans
  rw [← nsmul_eq_mul,← sum_const]
  unfold toll MaskTail.badWeight
  rw [sum_comm (s := R)]
  have nn (q : W n) (r : W n) : 0 ≤ if MaskTail.Crowded r q then share x y else 0 := by
    split <;> [exact share_nonneg _ _; exact le_rfl]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show P ∩ U ⊆ partners x y from inter_subset_left.trans (filter_subset _ _))
    (fun q _ _ => sum_nonneg fun r _ => nn q r))
  apply sum_le_sum
  intro q mq
  obtain ⟨p,u⟩ := mem_inter.mp mq
  have bad : ¬Unused R q :=
    fail q (mem_inter.mp u).1 (mem_inter.mp u).2 (mem_filter.mp p).2
  unfold Unused at bad
  push Not at bad
  obtain ⟨r,mr,close⟩ := bad
  simpa only [ite_eq_left close] using single_le_sum (fun s _ => nn q s) mr

noncomputable def fee (L : Finset (W n)) (x y : W n) :=
  ∑ u ∈ L, if Rival.Close x u y then edge x y else 0

theorem fee_nn (x y : W n) (u : W n) :
    0 ≤ if Rival.Close x u y then edge x y else 0 := by
  split <;> [exact edge_nonneg _ _; exact le_rfl]

def Safe (L R : Finset (W n)) (x y : W n) : Prop :=
  (∀ u ∈ L, ¬Rival.Close x u y) ∧ toll R x y < eps n * edge x y

theorem pay (L R : Finset (W n)) (x y : W n) :
    eps n * edge x y ≤ (if Safe L R x y then eps n * edge x y else 0)
      + eps n * fee L x y + toll R x y := by
  have a : 0 ≤ eps n * fee L x y :=
    mul_nonneg (eps_pos n).le (sum_nonneg fun u _ => fee_nn x y u)
  have b := toll_nonneg R x y
  split
  · linarith only [a,b]
  next fail =>
    rw [zero_add]
    unfold Safe at fail
    by_cases t : toll R x y < eps n * edge x y
    · have bad : ¬∀ u ∈ L, ¬Rival.Close x u y := fun ok => fail ⟨ok,t⟩
      push Not at bad
      obtain ⟨u,mu,e⟩ := bad
      have one := single_le_sum (f := fun u => if Rival.Close x u y then edge x y else 0)
        (fun u _ => fee_nn x y u) mu
      rw [ite_eq_left e] at one
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left one (eps_pos n).le) b
    · exact le_add_of_nonneg_of_le a (le_of_not_gt t)

theorem total_toll (hc : Trifferent B)
    (size : (R.card:ℚ) ≤ (10107/10000:ℚ)^n) (x : W n) :
    (∑ y ∈ B, toll R x y) ≤ eps n * (2 * (rho^n * 2^n)) := by
  apply (mul_le_mul_iff_right₀ (pow_pos (by unfold MaskTail.stretch; norm_num :
    (0:ℚ) < MaskTail.stretch) n)).mp
  unfold toll
  rw [sum_comm,mul_sum]
  have b := sum_le_sum (s := R) (fun r _ => MaskTail.tail hc x r)
  rw [sum_const,nsmul_eq_mul] at b
  apply b.trans
  have t := size.trans (pow_le_pow_left₀ (by norm_num)
    (show (10107/10000:ℚ) ≤ MaskTail.stretch * (9999/10000) * rho by
      unfold MaskTail.stretch rho; norm_num) n)
  apply (mul_le_mul_of_nonneg_right t (show (0:ℚ) ≤ 2*2^n by
    exact mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))).trans
  unfold eps
  rw [mul_pow,mul_pow]
  exact le_of_eq (by ring)

theorem total_fee (hc : Trifferent B) (far : ProofAtlas500.Trifference.far n B)
    (mx : x ∈ B) (sub : L ⊆ B.erase x) (size : (L.card:ℚ) ≤ (10009/10000:ℚ)^n) :
    (∑ y ∈ B, fee L x y) ≤ 2 * (rho^n * 2^n) := by
  apply (mul_le_mul_iff_right₀ (pow_pos (by unfold Rival.stretch; norm_num :
    (0:ℚ) < Rival.stretch) n)).mp
  unfold fee
  rw [sum_comm,mul_sum]
  have b := sum_le_sum (s := L) (fun u mu => Rival.tail hc
    (far x mx u (mem_erase.mp (sub mu)).2 (mem_erase.mp (sub mu)).1.symm))
  rw [sum_const,nsmul_eq_mul] at b
  apply b.trans
  have t := size.trans (pow_le_pow_left₀ (by norm_num)
    (show (10009/10000:ℚ) ≤ Rival.stretch * rho by unfold Rival.stretch rho; norm_num) n)
  apply (mul_le_mul_of_nonneg_right t (show (0:ℚ) ≤ 2*2^n by
    exact mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))).trans
  rw [mul_pow]
  exact le_of_eq (by ring)

noncomputable def options (B Q L R : Finset (W n)) (x : W n) :=
  (neighbors B Q x).filter (Safe L R x)

theorem remaining (hc : Trifferent B) (far : ProofAtlas500.Trifference.far n B)
    (mx : x ∈ B) (sub : L ⊆ B.erase x) (ls : (L.card:ℚ) ≤ (10009/10000:ℚ)^n)
    (rs : (R.card:ℚ) ≤ (10107/10000:ℚ)^n) :
    (∑ y ∈ neighbors B Q x, edge x y) ≤
      (∑ y ∈ options B Q L R x, edge x y) + 4 * (rho^n * 2^n) := by
  have s : neighbors B Q x ⊆ B := filter_subset _ _
  have f := (sum_le_sum_of_subset_of_nonneg (f := fee L x) s
    (fun y _ _ => sum_nonneg fun u _ => fee_nn x y u)).trans (total_fee hc far mx sub ls)
  have t := (sum_le_sum_of_subset_of_nonneg (f := toll R x) s
    (fun y _ _ => toll_nonneg R x y)).trans (total_toll hc rs x)
  have p := sum_le_sum (s := neighbors B Q x) (fun y _ => pay L R x y)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← mul_sum,← mul_sum,← mul_sum] at p
  apply (mul_le_mul_iff_right₀ (eps_pos n)).mp
  unfold options
  linarith only [p,t,mul_le_mul_of_nonneg_left f (eps_pos n).le]

theorem many_options (hc : Trifferent B) (far : ProofAtlas500.Trifference.far n B)
    (mx : x ∈ B) (sub : L ⊆ B.erase x) (ls : (L.card:ℚ) ≤ (10009/10000:ℚ)^n)
    (rs : (R.card:ℚ) ≤ (10107/10000:ℚ)^n)
    (deg : density B * (2:ℚ)^n ≤ 100000 * ∑ y ∈ neighbors B Q x, edge x y)
    (big : 1000000 * rho^n ≤ density B) :
    6 * (1404/1000:ℚ)^n ≤ (options B Q L R x).card := by
  have rem := remaining (Q := Q) hc far mx sub ls rs
  have d : 6 * (rho^n * (2:ℚ)^n) ≤ ∑ y ∈ options B Q L R x, edge x y := by
    linarith only [rem,deg,mul_le_mul_of_nonneg_right big (pow_nonneg (by norm_num : (0:ℚ) ≤ 2) n)]
  have cap := sum_le_sum (s := options B Q L R x)
    (fun y hy => edge_price (mem_filter.mp (mem_filter.mp hy).1).2)
  rw [← mul_sum,sum_const,nsmul_eq_mul] at cap
  apply (mul_le_mul_iff_left₀ (mul_pos (rho_pos n) (pow_pos (by norm_num : (0:ℚ) < 2) n))).mp
  rw [mul_assoc,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left d (pow_nonneg (by norm_num) _)).trans cap

end Contact399
