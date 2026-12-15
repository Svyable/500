import Dilation
import Digits

/-!
# The exact periods of a universal complement

A test tile containing zero and each occupied digit vector forces all its
complements to miss the occupied difference levels. This yields a period in
both directions. Conversely, even a one-sided translation preserving the
complement must be divisible by that period.
-/

namespace Atlas426.Newman

/-- Testing against the individual digit vectors excludes the entire
corresponding difference levels in the complement. -/
theorem standard_avoid {p : ℕ} (hp : p.Prime) {S : Finset ℕ} {A : Finset ℤ} {C : Set ℤ}
    (hc : A.card = p ^ S.card) (h0 : 0 ∈ A) (hb : ∀ j ∈ S, (p : ℤ) ^ j ∈ A)
    (ht : Tiles A C) : ∀ j ∈ S, ∀ x ∈ C, ∀ y ∈ C, ¬ Level p j (x - y) := by
  intro j hj x hx y hy hev
  have hne : (p : ℤ) ^ j ≠ 0 := Int.pow_ne_zero (Int.ofNat_ne_zero.mpr hp.ne_zero)
  obtain ⟨m, hm⟩ := hev.1
  have hn : ¬ (p : ℤ) ∣ m := by
    intro hd
    apply hev.2
    rw [hm, pow_succ]
    exact (Int.mul_dvd_mul_iff_left hne).mpr hd
  exact disjoint_mul hp hc ht (hb j hj) h0 hne hx hy hn (by rw [sub_zero, mul_comm m, hm])

private theorem preserve_multiple {C : Set ℤ} {d : ℤ}
    (hs : ∀ x ∈ C, x + d ∈ C) (x : ℤ) (hx : x ∈ C) (n : ℕ) :
    x + (n : ℤ) * d ∈ C := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc]
    exact hs _ ih

/-- If the complement misses difference level `n`, every one-sided shift
preserving it is divisible by `p ^ (n+1)`. An offending lower difference
could otherwise be raised to level `n` by repeating that shift. -/
private theorem divisible_shift {p n : ℕ} (hp : p.Prime) {C : Set ℤ}
    (hn : ∀ x ∈ C, ∀ y ∈ C, ¬ Level p n (x - y)) {c d : ℤ} (hc : c ∈ C)
    (hs : ∀ x ∈ C, x + d ∈ C) : (p : ℤ) ^ (n + 1) ∣ d := by
  have aux (i : ℕ) (hi : i ≤ n + 1) : (p : ℤ) ^ i ∣ d := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hle : i ≤ n := Nat.le_of_succ_le_succ hi
      have hd := ih (Nat.le_trans hle (Nat.le_succ n))
      have hmem := preserve_multiple hs c hc (p ^ (n - i))
      have havoid := hn _ hmem c hc
      rw [add_sub_cancel_left, Int.natCast_pow] at havoid
      by_contra hbad
      apply havoid
      have hne : (p : ℤ) ^ (n - i) ≠ 0 :=
        Int.pow_ne_zero (Int.ofNat_ne_zero.mpr hp.ne_zero)
      have he : (p : ℤ) ^ n = (p : ℤ) ^ (n - i) * (p : ℤ) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      constructor
      · rw [he]
        exact (Int.mul_dvd_mul_iff_left hne).mpr hd
      · rw [pow_succ, he, mul_assoc, ← pow_succ]
        exact mt (Int.mul_dvd_mul_iff_left hne).mp hbad
  exact aux _ le_rfl

/-- Every multiple of the asserted period preserves the complement.
A nonzero tile point in the representation of `c + d` would create a
forbidden difference at the same level as that point. -/
private theorem preserve_shift {p : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    {A : Finset ℤ} {C : Set ℤ} (h0 : 0 ∈ A)
    (hdiff : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ j ∈ S, Level p j (x - y))
    (ht : Tiles A C) (hav : ∀ j ∈ S, ∀ x ∈ C, ∀ y ∈ C, ¬ Level p j (x - y))
    {d : ℤ} (hd : (p : ℤ) ^ (S.max' hS + 1) ∣ d) : ∀ c ∈ C, c + d ∈ C := by
  intro c hc
  obtain ⟨a, ⟨ha, hca⟩, _⟩ := ht (c + d)
  by_cases h : a = 0
  · simpa [h] using hca
  obtain ⟨j, hj, hv⟩ := hdiff a ha 0 h0 h
  rw [sub_zero] at hv
  have hle : j + 1 ≤ S.max' hS + 1 := Nat.succ_le_succ (S.le_max' j hj)
  have hd' : (p : ℤ) ^ (j + 1) ∣ d := (pow_dvd_pow _ hle).trans hd
  exfalso
  apply hav j hj c hc _ hca
  rw [show c - (c + d - a) = a - d by omega]
  refine ⟨Int.dvd_sub hv.1 ((pow_dvd_pow _ (Nat.le_succ j)).trans hd'), ?_⟩
  intro he
  exact hv.2 (by simpa using Int.dvd_add he hd')

/-- Exact period subgroup of every complement of the standard test tile.
The tile can be any representative satisfying the four finite tests. -/
theorem standard_period_iff {p : ℕ} (hp : p.Prime) {S : Finset ℕ} (hS : S.Nonempty)
    {A : Finset ℤ} {C : Set ℤ}
    (hc : A.card = p ^ S.card) (h0 : 0 ∈ A) (hb : ∀ j ∈ S, (p : ℤ) ^ j ∈ A)
    (hdiff : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ j ∈ S, Level p j (x - y))
    (ht : Tiles A C) (d : ℤ) :
    (∀ x : ℤ, x + d ∈ C ↔ x ∈ C) ↔ (p : ℤ) ^ (S.max' hS + 1) ∣ d := by
  have hav := standard_avoid hp hc h0 hb ht
  constructor
  · intro h
    obtain ⟨_, ⟨_, hx⟩, _⟩ := ht 0
    exact divisible_shift hp (hav _ (S.max'_mem hS)) hx (fun x => (h x).mpr)
  · intro hd x
    refine ⟨fun hx => ?_, preserve_shift hS h0 hdiff ht hav hd x⟩
    simpa using preserve_shift hS h0 hdiff ht hav (Int.dvd_neg.mpr hd) (x + d) hx

end Atlas426.Newman

#print axioms Atlas426.Newman.standard_avoid
#print axioms Atlas426.Newman.standard_period_iff
