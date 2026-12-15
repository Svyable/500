import Selection
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum

/-!
An elementary polylogarithmic width bound with explicit constants.
All estimates are over natural numbers, including the dyadic count.
-/
namespace PrimePatterns.Selection
open Finset

private theorem prod_dvd {P : Finset ℕ} {m : ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hd : ∀ p ∈ P, p ∣ m) :
    (∏ p ∈ P, p) ∣ m := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P h ih =>
    have hpr := hp p (mem_insert_self _ _)
    have hpr' := fun q hq => hp q (mem_insert_of_mem hq : q ∈ insert p P)
    have co : Nat.Coprime p (∏ q ∈ P, q) := by
      suffices ∀ T : Finset ℕ, T ⊆ P → Nat.Coprime p (∏ q ∈ T, q) from this P Subset.rfl
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert q T hq ih' =>
        intro ht
        rw [prod_insert hq]
        have hqP := ht (mem_insert_self q T)
        have hne : p ≠ q := by intro he; subst q; exact h hqP
        exact ((Nat.coprime_primes hpr (hpr' q hqP)).mpr hne).mul_right
          (ih' ((subset_insert q T).trans ht))
    rw [prod_insert h]
    exact co.mul_dvd_of_dvd_of_dvd (hd p (mem_insert_self _ _))
      (ih hpr' (fun q hq => hd q (mem_insert_of_mem hq)))

/-- Bound the number of primes in a partial dyadic block by counting
divisors of a central binomial coefficient. -/
theorem dyadic_count (r : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ 2^r < p ∧ p ≤ 2^r + 2^r) :
    r * P.card ≤ 2 * 2^r := by
  let b := 2^r
  have hd : (∏ p ∈ P, p) ∣ (b+b).choose b :=
    prod_dvd (fun p h => (hp p h).1)
      (fun p h => (hp p h).1.dvd_choose_add (hp p h).2.1 (hp p h).2.1 (hp p h).2.2)
  have hlow : (∏ _p ∈ P, b) ≤ ∏ p ∈ P, p :=
    prod_le_prod fun p h => (hp p h).2.1.le
  rw [prod_const] at hlow
  have high : (b+b).choose b ≤ 2^(b+b) := by
    rw [← Nat.sum_range_choose]
    exact single_le_sum (f := (b+b).choose) (fun i _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right b b)))
  have h := hlow.trans ((Nat.le_of_dvd (Nat.choose_pos (Nat.le_add_right b b)) hd).trans high)
  change (2^r)^P.card ≤ 2^(2^r+2^r) at h
  rw [← Nat.pow_mul, ← Nat.two_mul] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

private theorem union_bound (H : Finset ℕ) (b : ℕ) (P : Finset ℕ)
    (hb : ∀ p ∈ P, b ≤ p) :
    (∏ p ∈ P, p) * b ≤ (∏ p ∈ P, (p - (occupied H p).card)) * b +
      (∏ p ∈ P, p) * (P.card * H.card) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    let a := p - (occupied H p).card
    let X := ∏ q ∈ P, q
    let Y := ∏ q ∈ P, (q - (occupied H q).card)
    have he : X*b ≤ Y*b + X*(P.card*H.card) :=
      ih (fun q h => hb q (mem_insert_of_mem h))
    have hb' := hb p (mem_insert_self _ _)
    have hn : (occupied H p).card ≤ H.card := card_image_le
    have ha : p ≤ a + H.card := by unfold a; omega
    have hap : a ≤ p := Nat.sub_le _ _
    rw [prod_insert hp, prod_insert hp, card_insert_of_notMem hp]
    change p*X*b ≤ a*Y*b + p*X*((P.card+1)*H.card)
    calc
      p*X*b ≤ (a + H.card)*X*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)
      _ = a*(X*b) + X*H.card*b := by rw [Nat.add_mul, Nat.add_mul]; ac_rfl
      _ ≤ a*(Y*b + X*(P.card*H.card)) + X*H.card*p :=
        Nat.add_le_add (Nat.mul_le_mul_left _ he) (Nat.mul_le_mul_left _ hb')
      _ ≤ a*(Y*b) + p*(X*(P.card*H.card)) + X*H.card*p := by
        rw [Nat.mul_add]
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hap) _) _
      _ = a*Y*b + p*X*((P.card+1)*H.card) := by
        rw [Nat.succ_mul P.card, Nat.mul_add]
        ac_rfl


private theorem block_ratio (H : Finset ℕ) (r : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ 2^r < p ∧ p ≤ 2^r + 2^r) :
    (r-2*H.card) * (∏ p ∈ P, p) ≤ r * (∏ p ∈ P, (p - (occupied H p).card)) := by
  let X := ∏ p ∈ P, p
  let Y := ∏ p ∈ P, (p - (occupied H p).card)
  let b := 2^r
  have h := union_bound H b P (fun p h => (hp p h).2.1.le)
  have hc : r * P.card ≤ 2*b := dyadic_count r P hp
  have hh : r*X*b ≤ r*Y*b + 2*H.card*X*b := by
    calc
      r*X*b = r*(X*b) := Nat.mul_assoc _ _ _
      _ ≤ r*(Y*b + X*(P.card*H.card)) := Nat.mul_le_mul_left _ h
      _ = r*Y*b + (r*P.card)*(X*H.card) := by rw [Nat.mul_add]; ac_rfl
      _ ≤ r*Y*b + (2*b)*(X*H.card) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _
      _ = r*Y*b + 2*H.card*X*b := by ac_rfl
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < b from Nat.two_pow_pos _)
  change (r-2*H.card)*X*b ≤ r*Y*b
  rw [Nat.sub_mul, Nat.sub_mul]
  exact Nat.sub_le_iff_le_add.mpr hh

private theorem prime_sub {i j : ℕ} (h : i ≤ j) : primes i ⊆ primes j := by
  intro p hp
  obtain ⟨hp,hpr⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hp).trans_le (Nat.succ_le_succ h)),hpr⟩

def base (H : Finset ℕ) := total (2^(2*H.card+1))

/-- If k ≤ 2^(t+1) and t ≥ 2h, the reciprocal survival factor is
at most the constant base(H) times the binomial coefficient (t choose 2h). -/
theorem polylog {H : Finset ℕ} (ha : Admissible H) {t : ℕ} (ht : 2*H.card ≤ t)
    (k : ℕ) (hk : k ≤ 2^(t+1)) :
    total k ≤ base H * t.choose (2*H.card) * choices H k := by
  induction t, ht using Nat.le_induction generalizing k with
  | base =>
    have h : total k ≤ base H :=
      prod_le_prod_of_subset_of_one_le (prime_sub hk)
        (fun p hp _ => (mem_filter.mp hp).2.one_le)
    rw [Nat.choose_self, Nat.mul_one]
    exact h.trans (Nat.le_mul_of_pos_right _ (choices_pos ha k))
  | succ t ht ih =>
    let b := 2^(t+1)
    by_cases he : k ≤ b
    · exact (ih k he).trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.choose_le_succ _ _)))
    have hbk : b ≤ k := Nat.le_of_not_ge he
    let P := primes k \ primes b
    let X := ∏ p ∈ P, p
    let Y := ∏ p ∈ P, (p - (occupied H p).card)
    have hx : X * total b = total k := prod_sdiff (prime_sub hbk)
    have hy : Y * choices H b = choices H k := prod_sdiff (prime_sub hbk)
    have hb : ∀ p ∈ P, Nat.Prime p ∧ b < p ∧ p ≤ b+b := by
      intro p hp
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
      obtain ⟨h3,h4⟩ := mem_filter.mp h1
      have up := mem_range.mp h3
      have hi : k ≤ b+b := by
        change k ≤ 2^(t+1+1) at hk
        rw [Nat.pow_succ, Nat.mul_two] at hk
        exact hk
      refine ⟨h4, ?_, by omega⟩
      by_contra! hn
      exact h2 (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hn),h4⟩)
    have step : (t+1-2*H.card)*X ≤ (t+1)*Y := block_ratio H (t+1) P hb
    have cross : X*t.choose (2*H.card) ≤ Y*(t+1).choose (2*H.card) := by
      refine Nat.le_of_mul_le_mul_right ?_ (show 0 < t+1-2*H.card by omega)
      calc
        X*t.choose (2*H.card)*(t+1-2*H.card) =
            ((t+1-2*H.card)*X)*t.choose (2*H.card) := by ac_rfl
        _ ≤ ((t+1)*Y)*t.choose (2*H.card) := Nat.mul_le_mul_right _ step
        _ = Y*(t.choose (2*H.card)*(t+1)) := by ac_rfl
        _ = Y*(t+1).choose (2*H.card)*(t+1-2*H.card) := by
          rw [Nat.choose_mul_succ_eq, Nat.mul_assoc]
    rw [← hx, ← hy]
    calc
      X*total b ≤ X*(base H * t.choose (2*H.card) * choices H b) :=
        Nat.mul_le_mul_left _ (ih b le_rfl)
      _ = (X*t.choose (2*H.card))*(base H * choices H b) := by ac_rfl
      _ ≤ (Y*(t+1).choose (2*H.card))*(base H * choices H b) :=
        Nat.mul_le_mul_right _ cross
      _ = _ := by ac_rfl

theorem slots_bound {H : Finset ℕ} (ha : Admissible H) {t : ℕ} (ht : 2*H.card ≤ t)
    {k : ℕ} (hk : k ≤ 2^(t+1)) (m : ℕ) :
    slots H k m ≤ (m-1) * (base H * t.choose (2*H.card)) + 1 := by
  apply Nat.add_le_add_right
  apply Nat.div_le_of_le_mul
  have hh := Nat.mul_le_mul_left (m-1) (polylog ha ht k hk)
  exact hh.trans (by apply le_of_eq; ac_rfl)

end PrimePatterns.Selection
