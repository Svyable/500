import Mathlib

/-! Prime isolation for the distinct-multiples windows of Erdős #709 and #710. -/

namespace DistinctMultipleWindows

/-- A large prime of a target is already a prime of its retained label.
This uses the actual right endpoint and does not assume the interval starts at zero. -/
theorem prime_dvd_label_of_dvd_target {T s a y q : ℕ}
    (hs : s ≤ a) (hy : y ≤ T) (hcut : T < s*q)
    (hq : q.Prime) (ha : a ∣ y) (hqy : q ∣ y) (hpos : 0 < y) : q ∣ a := by
  obtain ⟨k, rfl⟩ := ha
  rcases hq.dvd_mul.mp hqy with H | H
  · exact H
  · have hk : 0 < k := by
      by_contra! hh
      obtain rfl : k = 0 := by omega
      simp at hpos
    have hb := Nat.le_of_dvd hk H
    exact False.elim (not_lt_of_ge ((Nat.mul_le_mul hs hb).trans hy) hcut)

/-- A retained label and its target lie in the same large-prime block. -/
theorem prime_dvd_target_iff {T s a y q : ℕ}
    (hs : s ≤ a) (hy : y ≤ T) (hcut : T < s*q)
    (hq : q.Prime) (ha : a ∣ y) (hpos : 0 < y) : q ∣ y ↔ q ∣ a :=
  ⟨fun h => prime_dvd_label_of_dvd_target hs hy hcut hq ha h hpos,
    fun h => h.trans ha⟩

/-- Two candidate block primes whose product exceeds the endpoint cannot
occur together in any positive target. -/
theorem distinct_prime_blocks {T y p q : ℕ} (hpos : 0 < y) (hy : y ≤ T)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hcut : T < p*q) (hpy : p ∣ y) (hqy : q ∣ y) : False := by
  have hc := (Nat.coprime_primes hp hq).mpr hne
  have hb := Nat.le_of_dvd hpos (hc.mul_dvd_of_dvd_of_dvd hpy hqy)
  exact not_lt_of_ge (hb.trans hy) hcut

#print axioms prime_dvd_label_of_dvd_target
#print axioms prime_dvd_target_iff
#print axioms distinct_prime_blocks

end DistinctMultipleWindows
