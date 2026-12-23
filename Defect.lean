module
public import Development
public import Mathlib.Tactic
@[expose] public section

open Finset
namespace Piles

/-- Integer game with a square number of ordered piles. -/
def budgets (k : ℕ) (N : ℤ) : Set ℤ :=
  {S | ∃ x : Idx k → ℤ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = N ∧ Cap x S}

def rootCeil (r : ℕ) : ℕ := if r = 0 then 0 else Nat.sqrt (r-1)+1

def LongWord {k : ℕ} (x : Idx k → ℤ) : Prop :=
  ∃ u, (Chain (up x) u ∨ Chain (down x) u) ∧ k < u.card

/-- For a long word, the entire cap is controlled by its defect.
Center the squares at S/k, then apply Cauchy only to k+1 positions. -/
theorem long_scale {k : ℕ} (x : Idx k → ℤ) (hx : ∀ i, 0 ≤ x i)
    {S : ℤ} (hs : 0 < S) (cap : Cap x S) (long : LongWord x) :
    S ≤ 2*(k:ℤ)*(k+1)*(k*S-∑ i, x i) := by
  obtain ⟨s,hc,hbig⟩ := long
  obtain ⟨u,hu,hn⟩ := exists_subset_card_eq (show k+1 ≤ s.card by omega)
  have hsum := cap u (hc.imp (fun h => h.sub hu) (fun h => h.sub hu))
  have harea : ∑ i, x i ^ 2 ≤ S^2 := by
    have h := area (ups x) (downs x) (covers x) (fun i => (x i:ℝ)) (S:ℝ)
      (fun i => by exact_mod_cast hx i) (by positivity)
      (fun v hv => by exact_mod_cast cap v (.inl hv))
      (fun v hv => by exact_mod_cast cap v (.inr hv))
    exact_mod_cast h
  have hv : ∑ i, (S-k*x i)^2 ≤ 2*(k:ℤ)*S*(k*S-∑ i, x i) := by
    simp_rw [show ∀ a : ℤ, (S-k*a)^2 = S^2 - (2*S*k)*a+(k:ℤ)^2*a^2 by intro a; ring,
      sum_add_distrib,sum_sub_distrib,← mul_sum]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left harea (sq_nonneg (k:ℤ))]
  have ha : S^2 ≤ (∑ i ∈ u, (S-k*x i))^2 := by
    rw [sum_sub_distrib,sum_const,hn,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← mul_sum]
    exact pow_le_pow_left₀ hs.le (by linarith only [mul_le_mul_of_nonneg_left hsum (Int.natCast_nonneg k)]) _
  have hb := sq_sum_le_card_mul_sum_sq (s := u) (f := fun i => S-k*x i)
  rw [hn,Nat.cast_add,Nat.cast_one] at hb
  have hd := (sum_le_sum_of_subset_of_nonneg (f := fun i => (S-k*x i)^2)
    (subset_univ u) (fun i _ _ => sq_nonneg _)).trans hv
  have he := (ha.trans hb).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  apply le_of_mul_le_mul_right _ hs
  linarith only [he]

/-- Exact residue-sensitive criterion. On every nonexceptional grid the
lower bound is automatic, so only long words can break the formula. -/
theorem defect_iff (k r : ℕ) (B : ℤ) (hk : 0 < k) (hr : r < k*k) (hb : (k:ℤ) ≤ B) :
    IsLeast (budgets k ((k:ℤ)*k*B+r)) (k*B+tri k+rootCeil r) ↔
    ∀ (x : Idx k → ℤ) (S : ℤ), (∀ i, 0 ≤ x i) → (∑ i, x i) = (k:ℤ)*k*B+r →
      Cap x S → LongWord x → (k:ℤ)*(tri k+rootCeil r)-r ≤ k*S-∑ i, x i := by
  have kp : 0 < (k:ℤ) := by omega
  constructor
  · intro h x S hx hm hc _
    have hle := h.2 (show S ∈ budgets k ((k:ℤ)*k*B+r) from ⟨x,hx,hm,hc⟩)
    change (k:ℤ)*B+tri k+rootCeil r ≤ S at hle
    rw [hm]
    linarith only [mul_le_mul_of_nonneg_left hle kp.le]
  intro h
  have hs : rootCeil r ≤ k := by
    unfold rootCeil; split
    · omega
    · exact Nat.sqrt_lt.mpr (by omega)
  have hsq : r ≤ rootCeil r * rootCeil r := by
    unfold rootCeil; split
    · omega
    · have := Nat.lt_succ_sqrt (r-1); simp only [Nat.succ_eq_add_one] at this; omega
  have least (t : ℕ) (ht : t < rootCeil r) : t*t < r := by
    by_contra! bad
    have hh := Nat.sqrt_lt.mpr (show r-1 < t*t by unfold rootCeil at ht; split at ht <;> omega)
    unfold rootCeil at ht; split at ht <;> omega
  constructor
  · exact attain hb hs hsq
  · rintro S ⟨x,hx,hm,hc⟩
    by_cases hl : LongWord x
    · have ht := h x S hx hm hc hl
      rw [hm] at ht
      change (k:ℤ)*B+tri k+rootCeil r ≤ S
      apply le_of_mul_le_mul_left _ kp
      linarith only [ht]
    · exact grid_bound hk hx hm hc (fun u hu => le_of_not_gt fun h' => hl ⟨u,hu,h'⟩) hs least

/-- The largest possible residue bonus is attained just after a square. -/
theorem peak_defect (k r : ℕ) (hk : 0 < k) :
    (k:ℤ)*(rootCeil r-1 : ℤ)-r ≤ (k:ℤ)^2/4 - 1 := by
  unfold rootCeil
  split
  · norm_num
    have := sq_nonneg (k:ℤ)
    omega
  · push_cast
    have h : (Nat.sqrt (r-1) : ℤ)^2 < r := by
      have hlt : (r-1 : ℕ) < r := by omega
      have hl : Nat.sqrt (r-1) * Nat.sqrt (r-1) ≤ r-1 := by
        by_contra! bad
        exact (lt_irrefl _) (Nat.sqrt_lt.mpr bad)
      rw [sq]
      exact_mod_cast hl.trans_lt hlt
    have ht := sq_nonneg ((k:ℤ)-2*Nat.sqrt (r-1))
    have hh : 4*((k:ℤ)*((Nat.sqrt (r-1):ℤ)+1-1)-r) ≤ (k:ℤ)^2 - 4 := by
      have h1 : (Nat.sqrt (r-1) : ℤ)^2 + 1 ≤ r := by omega
      linarith only [h1,ht]
    omega

#print axioms long_scale
#print axioms defect_iff
#print axioms peak_defect

/-- No residue can fail beyond this uniform cap cutoff. -/
theorem defect_window (k r : ℕ) (B : ℤ) (hk : 0 < k) (hr : r < k*k)
    (hb : (k:ℤ) ≤ B) (bad : ¬ IsLeast (budgets k ((k:ℤ)*k*B+r)) (k*B+tri k+rootCeil r)) :
    (k:ℤ)*B+tri k+rootCeil r-1 ≤
      2*(k:ℤ)*(k+1)*(k*tri k+(k:ℤ)^2/4-1) := by
  rw [defect_iff k r B hk hr hb] at bad
  push Not at bad
  obtain ⟨x,S,hx,hm,hcap,hl,hlt⟩ := bad
  let A : ℤ := k*B+tri k+rootCeil r-1
  have kp : 0 < (k:ℤ) := by omega
  have hsa : S ≤ A := by
    rw [hm] at hlt
    have h : (k:ℤ)*S < k*(k*B+tri k+rootCeil r) := by linarith only [hlt]
    have := lt_of_mul_lt_mul_left h kp.le
    unfold A
    omega
  have hp : 0 < A := by
    have hs : 0 < S := by
      by_contra! h
      have hz : ∑ i, x i ≤ 0 := sum_nonpos fun i _ => by
        have ht := hcap {i} (Or.inl (by simp [Chain]))
        simpa using ht.trans h
      rw [hm] at hz
      have bp : 0 < B := by omega
      exact (not_le_of_gt (by positivity)) hz
    omega
  have hc : Cap x A := fun u hu => (hcap u hu).trans hsa
  have hlower := long_scale x hx hp hc hl
  rw [hm] at hlower
  apply hlower.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  dsimp [A]
  linarith only [peak_defect k r hk]

#print axioms defect_window

end Piles
