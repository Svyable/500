module
public import Moment709

/-! Arbitrary-set upper bounds for Erdős 709. All exponents are expressed
by natural power comparisons. No analytic GCD-sum theorem is required. -/
@[expose] public section
namespace Erdos709
open Finset

private theorem bound_collisions {D : Finset ℕ} {K m Δ : ℕ} (t : ℕ)
    (pd : ∀ d ∈ D, 0 < d) (hd : D.card ≤ m^(5*2^t)) (hΔ : 0 < Δ)
    (div : ∀ z : ℕ, 0 < z → z ≤ (12*K)^(2^t) → z.divisors.card ≤ Δ) :
    collisions D (12*K) ≤ (12*m^5*Δ)*D.card*K := by
  let r := 2^t
  apply (Nat.pow_le_pow_iff_left (Nat.two_pow_pos t).ne').mp
  refine (collision_moment t pd div).trans ?_
  calc
    _ ≤ D.card^r * m^(5*r) * (12*K)^r * Δ^r :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd))
        (Nat.pow_le_pow_right hΔ (Nat.sub_le _ _))
    _ = _ := by
      change _ = (12*m^5*Δ*D.card*K)^r
      rw [pow_mul m]
      simp only [mul_pow]
      ring

/-- One uniform constant per order. The ratio (2r+6)/(5r) tends to 2/5
along r = 2^t. -/
theorem moment_scale (t : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ n m : ℕ, 0 < m → n ≤ m^(5*2^t) →
      Works n (L*m^(2*2^t+6)) := by
  let r := 2^t
  let h := 2*r+6
  have hr : 0 < r := Nat.two_pow_pos t
  have hh : 2 ≤ h := by unfold h; omega
  have hp : 0 < h*r := Nat.mul_pos (by omega) hr
  obtain ⟨B,hb,div⟩ := divisor_power (h*r) hp
  let J := 6*144*B
  have hj : 0 < J := by unfold J; omega
  refine ⟨6*J^2,by positivity,?_⟩
  intro n m hm hn A M ha _ top lo s
  let K := J^2*m^h
  let Δ := B*(12*J*m)
  have hk : 0 < K := by unfold K; positivity
  have hΔ : 0 < Δ := by unfold Δ; positivity
  have dv (z : ℕ) (hz : 0 < z) (le : z ≤ (12*K)^r) : z.divisors.card ≤ Δ := by
    apply (Nat.pow_le_pow_iff_left hp.ne').mp
    have aux : 12*K ≤ (12*J*m)^h := by
      unfold K
      rw [← mul_assoc, mul_pow (12*J) m h, mul_pow 12 J h]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.le_self_pow (n := h) (by omega) 12) (Nat.pow_le_pow_right hj hh))
    calc
      _ ≤ B*z := div z hz
      _ ≤ B^(h*r)*((12*J*m)^h)^r := Nat.mul_le_mul
        (Nat.le_self_pow hp.ne' _) (le.trans (Nat.pow_le_pow_left aux r))
      _ = _ := by unfold Δ; rw [mul_pow B,pow_mul (12*J*m)]
  rw [mul_assoc 6]
  refine collision_matching (k := K) (C := 12*m^5*Δ) hk (by positivity)
    (fun d a => ⟨by have := lo d a; omega,top d a⟩) ?_ ?_ s
  · have upper : A.card ≤ m^(5*r) := ha.le.trans hn
    have base : 6*(144*B)^5 ≤ J^5 := by
      unfold J
      rw [mul_assoc 6, mul_pow 6]
      exact Nat.mul_le_mul_right _ (by decide : 6 ≤ 6^5)
    calc
      _ ≤ 6*(12*m^5*Δ)^5*(m^(5*r))^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper 2)
      _ = 6*(144*B)^5 * (J^5*(m^r)^10*m^30) := by
        unfold Δ
        rw [mul_comm 5 r,pow_mul m r]
        ring
      _ ≤ J^5 * (J^5*(m^r)^10*m^30) := Nat.mul_le_mul_right _ base
      _ = K^5 := by
        unfold K h
        rw [pow_add, mul_comm 2 r, pow_mul m r]
        ring
  · intro D sub
    have pd (d) (a : d ∈ D) : 0 < d := by have := lo d (sub a); omega
    exact bound_collisions t pd ((card_le_card sub).trans (ha.le.trans hn)) hΔ dv

private theorem longer {n a b : ℕ} (ab : a ≤ b) (ha : Works n a) : Works n b := by
  intro A M hA top bound lo s
  obtain ⟨f,i,h⟩ := ha A M hA top bound lo s
  refine ⟨f,i,?_⟩
  intro d hd
  obtain ⟨v,dv⟩ := h d hd
  have le := Nat.mul_le_mul_right M ab
  simp only [window,mem_Icc] at v ⊢
  exact ⟨by omega,dv⟩

/-- Every rational exponent strictly above two fifths. L is independent
of the actual moduli, their maximum, the start and the input size. -/
theorem two_fifths (a b : ℕ) (hb : 0 < b) (cut : 2*b < 5*a) :
    ∃ L : ℕ, 0 < L ∧ ∀ n k : ℕ, n^a ≤ k^b → Works n (L*k) := by
  let t := 6*b
  let r := 2^t
  let h := 2*r+6
  have hr : 0 < r := Nat.two_pow_pos t
  have hh : 0 < h := by unfold h; omega
  have slope : h*b ≤ 5*r*a := by
    have u : 6*b ≤ r := (Nat.lt_two_pow_self (n := t)).le
    unfold h
    nlinarith only [u,Nat.mul_le_mul_left r (show 2*b+1 ≤ 5*a from cut)]
  obtain ⟨L,hL,main⟩ := moment_scale t
  refine ⟨L*2^h,by positivity,?_⟩
  intro n k pow
  rcases Nat.eq_zero_or_pos n with hn | hn
  · intro A M ha hm _ _ _
    have := card_pos.mpr (show A.Nonempty from ⟨M,hm⟩)
    omega
  have hk : 0 < k := by
    by_contra! e
    rw [show k = 0 by omega,zero_pow hb.ne'] at pow
    exact (Nat.not_le_of_gt (pow_pos hn a)) pow
  have v : ∃ m : ℕ, n ≤ m^(5*r) := ⟨n,Nat.le_self_pow (by positivity) n⟩
  let m := Nat.find v
  have bound : n ≤ m^(5*r) := Nat.find_spec v
  have hm : 0 < m := by
    by_contra! e
    rw [show m = 0 by omega,zero_pow (by positivity : 5*r ≠ 0)] at bound
    omega
  have small : m^h ≤ 2^h*k := by
    by_cases one : m = 1
    · rw [one,one_pow]; exact Nat.mul_pos (by positivity) hk
    have prev : (m-1)^(5*r) < n :=
      lt_of_not_ge (Nat.find_min v (show m-1 < m by omega))
    have q : (m-1)^h ≤ k := by
      apply (Nat.pow_le_pow_iff_left hb.ne').mp
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by omega : 0 < m-1) slope).trans
        (by rw [pow_mul]; exact (Nat.pow_le_pow_left prev.le a).trans pow)
    calc
      _ ≤ (2*(m-1))^h := Nat.pow_le_pow_left (by omega) h
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ q
  apply longer _ (main n m hm bound)
  rw [mul_assoc L]
  exact Nat.mul_le_mul_left L small
#print axioms divisor_power
#print axioms collision_moment
#print axioms moment_scale
#print axioms two_fifths
end Erdos709
