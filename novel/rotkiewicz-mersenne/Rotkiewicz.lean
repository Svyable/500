import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.LucasLehmer

/-!
# Rotkiewicz's theorem (1965), exact Formal Conjectures statement

`Mersenne.rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne` from
`FormalConjectures/Wikipedia/Mersenne.lean` (FC commit 257e566, category `research solved`):
if infinitely many `mersenne n = 2^n - 1` are squarefree, then infinitely many primes are
not Wieferich primes.

Proof: if only the primes in a finite set `S` are non-Wieferich, every odd prime factor of a
squarefree `2^n - 1` lies in `S` (a Wieferich prime `p ∣ 2^n - 1` has `p^2 ∣ 2^n - 1`, by
lifting the exponent), so `2^n - 1 ∣ ∏ S` and `n` is bounded.
-/

/-- Copied verbatim from Formal Conjectures
`FormalConjecturesForMathlib/NumberTheory/WieferichPrime.lean`. -/
@[mk_iff]
structure IsWieferichPrimeBase (a p : ℕ) : Prop where
  prime : p.Prime
  sq_dvd_pow_sub_one : p ^ 2 ∣ a ^ (p - 1) - 1

/-- Copied verbatim from Formal Conjectures. -/
abbrev IsWieferichPrime (p : ℕ) : Prop := IsWieferichPrimeBase 2 p

namespace Rotkiewicz

/-- If `p` is an odd Wieferich prime dividing `2^m - 1`, then `p^2` divides `2^m - 1`. -/
lemma sq_dvd_of_wieferich {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hw : IsWieferichPrime p) (hdvd : p ∣ 2 ^ m - 1) : p ^ 2 ∣ 2 ^ m - 1 := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hnd2 : ∀ k, ¬ p ∣ 2 ^ k := fun k h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hferm : p ∣ 2 ^ (p - 1) - 1 := (dvd_pow_self p two_ne_zero).trans hw.sq_dvd_pow_sub_one
  have e1 := Nat.emultiplicity_pow_sub_pow hp hodd (x := 2 ^ m) (y := 1) hdvd (hnd2 m) (p - 1)
  have e2 := Nat.emultiplicity_pow_sub_pow hp hodd (x := 2 ^ (p - 1)) (y := 1) hferm
    (hnd2 _) m
  have hz : emultiplicity p (p - 1) = 0 :=
    emultiplicity_eq_zero.mpr (Nat.not_dvd_of_pos_of_lt hp1 (by omega))
  have hcomm : (2 ^ m) ^ (p - 1) = (2 ^ (p - 1)) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [one_pow, hz, add_zero, hcomm] at e1
  rw [one_pow, e1] at e2
  have hw2 : ((2 : ℕ) : ℕ∞) ≤ emultiplicity p (2 ^ (p - 1) - 1) :=
    pow_dvd_iff_le_emultiplicity.mp hw.sq_dvd_pow_sub_one
  apply pow_dvd_iff_le_emultiplicity.mpr
  rw [e2]
  exact hw2.trans le_self_add

/-- If finitely many primes are non-Wieferich, a squarefree `2^n - 1` divides their product. -/
lemma mersenne_dvd_prod {S : Finset ℕ} (hS : ∀ p, p.Prime → ¬ IsWieferichPrime p → p ∈ S)
    {n : ℕ} (hsq : Squarefree (mersenne n)) : mersenne n ∣ ∏ p ∈ S.filter Nat.Prime, p := by
  have hne : mersenne n ≠ 0 := hsq.ne_zero
  have hsub : (mersenne n).primeFactors ⊆ S.filter Nat.Prime := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    refine Finset.mem_filter.mpr ⟨?_, hpp⟩
    by_contra hpS
    have hw : IsWieferichPrime p := by
      by_contra hnw; exact hpS (hS p hpp hnw)
    have hp2 : p ≠ 2 := by
      rintro rfl
      have hn : n ≠ 0 := by rintro rfl; exact hne rfl
      have : Odd (mersenne n) := by
        unfold mersenne
        exact Nat.Even.sub_odd Nat.one_le_two_pow (Nat.even_pow.mpr ⟨even_two, hn⟩) odd_one
      exact (Nat.not_even_iff_odd.mpr this) (even_iff_two_dvd.mpr hpd)
    have h2 : p ^ 2 ∣ mersenne n := sq_dvd_of_wieferich hpp hp2 hw hpd
    have := hsq p (by simpa [sq] using h2)
    exact hpp.one_lt.ne' (Nat.isUnit_iff.mp this)
  calc mersenne n = ∏ p ∈ (mersenne n).primeFactors, p :=
        (Nat.prod_primeFactors_of_squarefree hsq).symm
    _ ∣ ∏ p ∈ S.filter Nat.Prime, p := Finset.prod_dvd_prod_of_subset _ _ _ hsub

end Rotkiewicz

namespace Mersenne

open Rotkiewicz

/--
Rotkiewicz's theorem (1965): if infinitely many values $M_n = 2^n - 1$ are squarefree, then
infinitely many primes fail `IsWieferichPrime`. Allowing $n$ to range over all natural numbers
rather than only primes gives the stronger form of this implication.
-/
theorem rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne :
    {n : ℕ | Squarefree (mersenne n)}.Infinite →
      {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime p}.Infinite := by
  intro hinf
  by_contra hfin
  rw [Set.not_infinite] at hfin
  set S := hfin.toFinset
  have hS : ∀ p, p.Prime → ¬ IsWieferichPrime p → p ∈ S := fun p hp hw =>
    hfin.mem_toFinset.mpr ⟨hp, hw⟩
  set P := ∏ p ∈ S.filter Nat.Prime, p
  have hP : 0 < P := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  apply hinf
  refine (Set.finite_lt_nat (P + 1)).subset ?_
  intro n hn
  have hd := mersenne_dvd_prod hS hn
  have hle : mersenne n ≤ P := Nat.le_of_dvd hP hd
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  have : n < P + 1 := by
    unfold mersenne at hle
    omega
  exact this

end Mersenne

#print axioms Mersenne.rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne
