import Dilation
import Digits
import Mathlib.Tactic.Ring

/-!
# From a period back to forbidden differences

An arbitrary period lets us change a complement point by any signed
multiple of that period. Bézout shifts a putative difference into a
coprime dilation of a tile difference, which is impossible.
-/

namespace Atlas426.Newman

private theorem period_multiple {C : Set ℤ} {d : ℤ}
    (h : ∀ x : ℤ, x + d ∈ C ↔ x ∈ C) {y : ℤ} (hy : y ∈ C) (m : ℤ) :
    y + m * d ∈ C := by
  induction m using Int.induction_on with
  | zero => simpa using hy
  | succ m ih =>
    rw [add_mul, one_mul, ← add_assoc]
    exact (h _).mpr ih
  | pred m ih =>
    apply (h _).mp
    rw [sub_mul, one_mul, add_assoc, sub_add_cancel]
    exact ih

/-- Every nonzero tile difference has lower `p`-valuation than any period
whose prime-to-`p` factor is `M`. -/
theorem lt_of_period {p k : ℕ} (hp : p.Prime) {A : Finset ℤ} {C : Set ℤ}
    (hc : A.card = p ^ k) (ht : Tiles A C) {M : ℤ} (hm : ¬ (p : ℤ) ∣ M) {n : ℕ}
    (hper : ∀ x : ℤ, x + M * (p : ℤ) ^ n ∈ C ↔ x ∈ C)
    {j : ℕ} {a b : ℤ} (ha : a ∈ A) (hb : b ∈ A) (hl : Level p j (a - b)) : j < n := by
  by_contra h
  obtain ⟨u, hu⟩ := (pow_dvd_pow (p : ℤ) (le_of_not_gt h)).trans hl.1
  obtain ⟨_, ⟨_, hx⟩, _⟩ := ht 0
  have hne : a ≠ b := fun hab => hl.2 (by rw [hab, sub_self]; exact dvd_zero _)
  apply disjoint_mul hp hc ht ha hb hne (period_multiple hper hx u) hx hm
  rw [add_sub_cancel_left, hu]
  ring

private theorem unit_remainder {p : ℕ} (hp : p.Prime) {u v : ℤ}
    (hu : ¬ (p : ℤ) ∣ u) (hv : ¬ (p : ℤ) ∣ v) {n : ℕ} (hn : 0 < n) :
    ∃ r s : ℤ, ¬ (p : ℤ) ∣ r ∧ v = u * r + (p : ℤ) ^ n * s := by
  have hcop : Int.gcd u ((p : ℤ) ^ n) = 1 := by
    rw [Int.gcd_def, Int.natAbs_pow, Int.natAbs_natCast]
    exact ((hp.coprime_iff_not_dvd.mpr (mt Int.ofNat_dvd_left.mpr hu)).symm.pow_right n).gcd_eq_one
  obtain ⟨r, s, he⟩ : ∃ r s : ℤ, v = u * r + (p : ℤ) ^ n * s := by
    have hg := Int.gcd_eq_gcd_ab u ((p : ℤ) ^ n)
    rw [hcop, Int.natCast_one] at hg
    refine ⟨Int.gcdA u ((p : ℤ) ^ n) * v, Int.gcdB u ((p : ℤ) ^ n) * v, ?_⟩
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ← hg, one_mul]
  refine ⟨r, s, ?_, he⟩
  intro hr
  apply hv
  rw [he]
  exact Int.dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_left (dvd_pow_self _ hn.ne') _)

/-- Every slice along the prime-to-`p` part of a period avoids every
occupied level below the period's exponent. -/
theorem avoid_of_period {p k : ℕ} (hp : p.Prime) {A : Finset ℤ} {C : Set ℤ}
    (hc : A.card = p ^ k) (ht : Tiles A C) {M : ℤ} (hm : ¬ (p : ℤ) ∣ M) {n : ℕ}
    (hper : ∀ x : ℤ, x + M * (p : ℤ) ^ n ∈ C ↔ x ∈ C)
    {j : ℕ} (hj : j < n) {a b : ℤ} (ha : a ∈ A) (hb : b ∈ A) (hl : Level p j (a - b))
    {z : ℤ} (hz : Level p j z) {x y : ℤ} (hx : x ∈ C) (hy : y ∈ C) : x - y ≠ M * z := by
  have fac {w : ℤ} (hw : Level p j w) :
      ∃ u : ℤ, ¬ (p : ℤ) ∣ u ∧ w = (p : ℤ) ^ j * u := by
    obtain ⟨u, hu⟩ := hw.1
    refine ⟨u, ?_, hu⟩
    intro hd
    apply hw.2
    rw [hu, pow_succ]
    exact mul_dvd_mul_left _ hd
  obtain ⟨u, hu, he⟩ := fac hl
  obtain ⟨v, hv, hf⟩ := fac hz
  obtain ⟨r, s, hr, hg⟩ := unit_remainder hp hu hv (Nat.zero_lt_of_lt hj)
  have hmr : ¬ (p : ℤ) ∣ M * r := by
    rw [Int.ofNat_dvd_left, Int.natAbs_mul]
    exact hp.not_dvd_mul (mt Int.ofNat_dvd_left.mpr hm) (mt Int.ofNat_dvd_left.mpr hr)
  have hne : a ≠ b := fun hab => hl.2 (by rw [hab, sub_self]; exact dvd_zero _)
  intro hxy
  apply disjoint_mul hp hc ht ha hb hne hx (period_multiple hper hy ((p : ℤ) ^ j * s)) hmr
  rw [← sub_sub, hxy, hf, hg, he]
  ring

end Atlas426.Newman

#print axioms Atlas426.Newman.lt_of_period
#print axioms Atlas426.Newman.avoid_of_period
