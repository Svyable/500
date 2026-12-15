import Profile

namespace Atlas426.Newman

/-- Every occupied position actually occurs as a difference level from
each point of a saturated tile. One nonzero input digit suffices. -/
theorem branch_at {p k : ℕ} (hp : p.Prime) {A : Finset ℤ} (hc : A.card = p ^ k)
    (hs : (levels p A).card = k) {a : ℤ} (ha : a ∈ A)
    {j : ℕ} (hj : j ∈ levels p A) : ∃ c ∈ A, Level p j (a - c) := by
  let S := levels p A
  let digit : S → Fin p := fun i =>
    if i.val = j then ⟨1, hp.one_lt⟩ else ⟨0, hp.pos⟩
  have hcard : A.card = p ^ S.card := hc.trans (congrArg (p ^ ·) hs.symm)
  obtain ⟨c, he⟩ := (readAt_bijective hp hcard (Finset.Subset.refl S) a).2 digit
  have hd (i : ℕ) (hi : i ∈ S) :
      ((digit ⟨i, hi⟩).val : ℤ) = (a - c.val) / (p : ℤ) ^ i % p := by
    rw [← he]
    exact readAt_eq hp a c ⟨i, hi⟩
  have hne : a ≠ c.val := by
    intro h
    have t := hd j hj
    simp [digit, h] at t
  obtain ⟨i, hi, hl⟩ := level_in hp (Finset.Subset.refl S) ha c.property hne
  refine ⟨c.val, c.property, ?_⟩
  by_cases h : i = j
  · exact h ▸ hl
  obtain ⟨u, hu, hfac⟩ := factor_level hl
  have t := hd i hi
  rw [hfac, Int.mul_ediv_cancel_left _ (pow_ne_zero i (Int.ofNat_ne_zero.mpr hp.ne_zero))] at t
  exact (hu (Int.dvd_iff_emod_eq_zero.mpr (by simpa [digit, h] using t.symm))).elim

/-- Two points that agree up to position n can both branch away to the
same point at any earlier occupied position. -/
theorem common_lower {p k : ℕ} (hp : p.Prime) {A : Finset ℤ} (hc : A.card = p ^ k)
    (hs : (levels p A).card = k) {a b : ℤ} (ha : a ∈ A) (_hb : b ∈ A)
    {n : ℕ} (h : Level p n (a - b)) {j : ℕ} (hj : j ∈ levels p A) (hlt : j < n) :
    ∃ c ∈ A, Level p j (a - c) ∧ Level p j (b - c) := by
  obtain ⟨c, hc', hj'⟩ := branch_at hp hc hs ha hj
  have hd : (p : ℤ) ^ (j + 1) ∣ a - b :=
    dvd_trans (pow_dvd_pow (p : ℤ) (Nat.succ_le_of_lt hlt)) h.1
  refine ⟨c, hc', hj', ?_, ?_⟩
  · have hd' := dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ j)) hd
    rw [show b - c = a - c - (a - b) by omega]
    exact dvd_sub hj'.1 hd'
  · intro hbc
    apply hj'.2
    rw [show a - c = (a - b) + (b - c) by omega]
    exact dvd_add hd hbc

end Atlas426.Newman

#print axioms Atlas426.Newman.branch_at
#print axioms Atlas426.Newman.common_lower
