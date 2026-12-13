module

public import Branching

@[expose] public section

/-! The same code must realize both exponential degree bounds. -/
set_option autoImplicit false
namespace Contact399
open Finset ProofAtlas500.Trifference
open scoped Classical
variable {n a b K : ℕ} {B C Q : Finset (W n)}

def Rich (n : ℕ) (B : Finset (W n)) : Prop :=
  Regular n B ∧ ∃ Q : Finset (W n),
    (∀ x ∈ B, (1404/1000:ℚ)^n ≤ (neighbors B Q x).card ∧
      density B * (2:ℚ)^n ≤ 100000 * ∑ y ∈ neighbors B Q x, edge x y) ∧
    (∀ q ∈ Q, (1219/1000:ℚ)^n ≤ (endpoints B Q q).card)

theorem Optimal.rich (opt : Optimal C B Q) (hc : Contact399.Trifferent C)
    (big : 10000000*rho^n ≤ density C) (hf : far n C) (bal : Balanced B) : Rich n B := by
  have le : density B ≤ density C := mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_le_card opt.1) (pow_nonneg (by norm_num) _)
  have vert (x : W n) (mx : x ∈ B) :
      density B * (2:ℚ)^n ≤ 100000 * ∑ y ∈ neighbors B Q x, edge x y := by
    have v := opt.vertex mx
    rw [← sum_filter] at v
    exact (mul_le_mul_of_nonneg_right le (pow_nonneg (by norm_num) _)).trans v
  refine ⟨⟨fun x hx y hy => hf x (opt.1 hx) y (opt.1 hy),bal,?_⟩,
    Q,fun x hx => ⟨opt.branch big hx,vert x hx⟩,fun _ mq => opt.matching hc mq⟩
  intro x mx
  exact (vert x mx).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => edge_nonneg _ _) (by norm_num))

theorem rich_failure (hc : Contact399.Trifferent C)
    (ab : 299997*b ≤ 200000*a) (hb : 0 < b) (hk : 100000000 ≤ K)
    (large : K*a^n < C.card*b^n)
    (prior : ∀ d < n, ∀ U : Finset (W d), Contact399.Trifferent U → U.card*b^d ≤ K*a^d) :
    ∃ B ⊆ C, Contact399.Trifferent B ∧ Rich n B ∧ 99996*K*a^n ≤ 100000*B.card*b^n := by
  have ba : b ≤ a := by omega
  have ha : 0 < a := by omega
  obtain ⟨D,dc,hd,farD,sz⟩ := expurgate hc (7*n/50)
  have ev : (ball n (7*n/50)).card * b^n ≤ a^n := by
    have bv : (ball n (7*n/50)).card * 4000^n ≤ 5997^n :=
      entropy_test (p := 7) (q := 43) (by decide) (by decide) (by decide) n
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 4000) (n := n))
    rw [← mul_assoc, mul_comm (4000^n), ← mul_pow 4000]
    apply (Nat.mul_le_mul_right _ bv).trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) n
  have s := Nat.mul_le_mul_right (b^n) sz
  rw [add_mul] at s
  have k := Nat.mul_le_mul_right (a^n) hk
  have enough : 10000000*rho^n ≤ density D := by
    have b1 : 10000000*a^n ≤ D.card*b^n := by omega
    have b2 : 10000000 * (299997:ℕ)^n ≤ D.card * 200000^n := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hb (n := n))
      rw [mul_assoc,← mul_pow]
      apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ab n)).trans
      rw [mul_pow]
      calc
        _ = 10000000 * a^n * 200000^n := by ring
        _ ≤ D.card * b^n * 200000^n := Nat.mul_le_mul_right _ b1
        _ = _ := by ring
    apply (mul_le_mul_iff_left₀ (pow_pos (by norm_num : (0:ℚ) < 300000) n)).mp
    unfold density
    rw [mul_assoc,mul_assoc (D.card:ℚ),← mul_pow,← mul_pow,
      show rho * 300000 = 299997 by unfold rho; norm_num,
      show (2/3:ℚ) * 300000 = 200000 by norm_num]
    exact_mod_cast b2
  obtain ⟨B,Q,opt⟩ := maximize D
  have ht : Contact399.Trifferent B :=
    fun x hx y hy z hz => hd x (opt.1 hx) y (opt.1 hy) z (opt.1 hz)
  have big : 99996*K*a^n ≤ 100000*B.card*b^n := by
    have l := Nat.mul_le_mul_right (b^n) (opt.size hd enough)
    simp only [mul_assoc] at l ⊢
    omega
  refine ⟨B,opt.1.trans dc,ht,opt.rich hd enough farD (balance B ?_),big⟩
  intro f hf q
  obtain ⟨d,eq,U,hu,cases⟩ := shorten ht f hf q
  have short : (blockBox B f q).card * b^d ≤ K*a^d := by
    rcases cases with small|same
    · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left ba _)
    · rw [same]
      exact prior d (by omega) U hu
  exact propagate ab ha hb short (by rw [← eq]; exact big)

/-- The same exponential base transfers, up to a uniform leading constant. -/
theorem rich_iff (hb : 0 < b) (ab : 299997*b ≤ 200000*a) :
    Bound free a b ↔ Bound Rich a b := by
  constructor
  · rintro ⟨c,N,h⟩
    exact ⟨c,N,fun n hn C hc _ => h n hn C hc trivial⟩
  rintro ⟨c,N,h⟩
  let K := 100000000 + 2*c + 3^N
  refine ⟨K,0,?_⟩
  intro n _
  induction n using Nat.strong_induction_on with
  | _ n prior =>
    intro C hc _
    have ba : b ≤ a := by omega
    by_cases hN : n < N
    · have cp : C.card ≤ 3^n := by simpa [Word,Fintype.card_fun] using C.card_le_univ
      have ck : C.card ≤ K :=
        (cp.trans (Nat.pow_le_pow_right (by decide : 0 < 3) hN.le)).trans (by unfold K; omega)
      exact Nat.mul_le_mul ck (Nat.pow_le_pow_left ba _)
    by_contra! large
    have hk : 100000000 ≤ K := by unfold K; generalize 3^N = u; omega
    obtain ⟨B,_,good,reg,big⟩ := rich_failure hc ab hb hk large
      (fun d e U hu => prior d e (Nat.zero_le _) U hu trivial)
    have top := h n (by omega) B good reg
    have lt := Nat.mul_lt_mul_of_pos_right
      (show 100000*c < 99996*K by unfold K; generalize 3^N = u; omega)
      (Nat.pow_pos (show 0 < a by omega) (n := n))
    rw [mul_assoc 100000] at lt
    rw [mul_assoc 100000] at big
    exact (not_lt.mpr (big.trans (Nat.mul_le_mul_left _ top))) lt

theorem rich_strict : BeatsElias free ↔ BeatsElias Rich := by
  constructor
  · rintro ⟨a,b,hb,hs,c,N,h⟩
    exact ⟨a,b,hb,hs,c,N,fun n hn C hc _ => h n hn C hc trivial⟩
  rintro ⟨a,b,hb,hs,bd⟩
  by_cases e : 299997*b ≤ 200000*a
  · exact ⟨a,b,hb,hs,(rich_iff hb e).mpr bd⟩
  refine ⟨299997,200000,by decide,by decide,(rich_iff (by decide) (by decide)).mpr ?_⟩
  obtain ⟨c,N,h⟩ := bd
  refine ⟨c,N,fun n hn C hc hh => ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hb (n := n))
  rw [mul_right_comm,mul_assoc c,← mul_pow]
  apply (Nat.mul_le_mul_right _ (h n hn C hc hh)).trans
  rw [mul_assoc,← mul_pow,mul_comm a 200000]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end Contact399
