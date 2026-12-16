import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.LucasLehmer

/-!
# The simple part `U(n)` of `2^n - 1`

`U n` is the product of the primes `p` with `v_p(2^n - 1) = 1`, i.e. `p ∣ 2^n - 1` and `p^2 ∤ 2^n - 1`. This file proves:

* every prime factor of `U n` is non-Wieferich (`not_wieferich_of_dvd_U`);
* every odd non-Wieferich prime `p` divides `U (p - 1)` (`dvd_U_pred`);
* `U` is unbounded iff infinitely many primes are non-Wieferich (`U_unbounded_iff`);
* `U n = 2^n - 1` when `2^n - 1` is squarefree (`U_eq_of_squarefree`), which gives
  Rotkiewicz's theorem again (`rotkiewicz_via_U`);
* `2^n - 1` is powerful iff `U n = 1`, so the Formal Conjectures Erdős 936 variant for
  `2^n - 1` is exactly `∀ᶠ n, 1 < U n` (`erdos936_mersenne_iff`).

Definitions `Nat.Full`, `Nat.Powerful`, `IsWieferichPrimeBase`, `IsWieferichPrime` and
`Erdos936.EventuallyNotPowerful` are copied verbatim from Formal Conjectures.
-/

open Filter

namespace Nat
/-- Copied from Formal Conjectures. -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n
/-- Copied from Formal Conjectures. -/
abbrev Powerful : ℕ → Prop := (2).Full
end Nat

/-- Copied from Formal Conjectures. -/
@[mk_iff]
structure IsWieferichPrimeBase (a p : ℕ) : Prop where
  prime : p.Prime
  sq_dvd_pow_sub_one : p ^ 2 ∣ a ^ (p - 1) - 1

/-- Copied from Formal Conjectures. -/
abbrev IsWieferichPrime (p : ℕ) : Prop := IsWieferichPrimeBase 2 p

namespace Erdos936
/-- Copied from Formal Conjectures. -/
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop := atTop.Eventually (fun n => ¬ (a n).Powerful)
end Erdos936

namespace MersenneSimplePart

/-- The primes occurring in `x` to exactly the first power: prime factors `p` with `p^2 ∤ x`. -/
def simpleFactors (x : ℕ) : Finset ℕ := x.primeFactors.filter (fun p => ¬ p ^ 2 ∣ x)

/-- The simple part of `x`: the product of the primes occurring in `x` to exactly the first
power. -/
def simplePart (x : ℕ) : ℕ := ∏ p ∈ simpleFactors x, p

/-- `U n`: the simple part of `2^n - 1`. -/
def U (n : ℕ) : ℕ := simplePart (2 ^ n - 1)

lemma simplePart_pos (x : ℕ) : 0 < simplePart x :=
  Finset.prod_pos fun _ hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

lemma prime_dvd_simplePart_iff {x p : ℕ} (hp : p.Prime) :
    p ∣ simplePart x ↔ p ∈ simpleFactors x := by
  constructor
  · intro h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun q : ℕ => q)).mp h
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    rwa [(Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq]
  · intro h; exact Finset.dvd_prod_of_mem _ h

/-- `x` is powerful iff its simple part is `1`. -/
theorem not_powerful_iff_one_lt_simplePart (x : ℕ) : ¬ x.Powerful ↔ 1 < simplePart x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Nat.Powerful, Nat.Full, simplePart, simpleFactors]
  constructor
  · intro h
    simp only [Nat.Powerful, Nat.Full, not_forall] at h
    obtain ⟨p, hp, hnd⟩ := h
    have hmem : p ∈ simpleFactors x :=
      Finset.mem_filter.mpr ⟨hp, hnd⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact lt_of_lt_of_le hpp.one_lt
      (Nat.le_of_dvd (simplePart_pos x) (Finset.dvd_prod_of_mem _ hmem))
  · intro h hpow
    have hne : (simpleFactors x).Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      simp [simplePart, he] at h
    obtain ⟨p, hp⟩ := hne
    obtain ⟨hpf, hv⟩ := Finset.mem_filter.mp hp
    exact hv (hpow p hpf)

/-- **The Formal Conjectures Erdős 936 variant for `2^n - 1` is exactly `U n > 1`
eventually.** -/
theorem erdos936_mersenne_iff :
    Erdos936.EventuallyNotPowerful (2 ^ · - 1) ↔ ∀ᶠ n in atTop, 1 < U n := by
  simp only [Erdos936.EventuallyNotPowerful, U, not_powerful_iff_one_lt_simplePart]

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

lemma not_isWieferichPrime_two : ¬ IsWieferichPrime 2 := by
  rintro ⟨-, h⟩
  norm_num at h

/-- **Every prime factor of `U n` is non-Wieferich.** -/
theorem not_wieferich_of_dvd_U {n p : ℕ} (hp : p.Prime) (h : p ∣ U n) :
    ¬ IsWieferichPrime p := by
  intro hw
  have hmem := (prime_dvd_simplePart_iff hp).mp h
  obtain ⟨hpf, hv⟩ := Finset.mem_filter.mp hmem
  have hp2 : p ≠ 2 := by rintro rfl; exact not_isWieferichPrime_two hw
  exact hv (sq_dvd_of_wieferich hp hp2 hw (Nat.dvd_of_mem_primeFactors hpf))

/-- **Every odd non-Wieferich prime `p` divides `U (p - 1)`.** -/
theorem dvd_U_pred {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hnw : ¬ IsWieferichPrime p) :
    p ∣ U (p - 1) := by
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
  have he := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hp] at he
  have hdvd : p ∣ 2 ^ (p - 1) - 1 := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp he.symm
  have hx : 2 ^ (p - 1) - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ (p - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by norm_num) (by have := hp.two_le; omega)
    omega
  have hpf : p ∈ (2 ^ (p - 1) - 1).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hx⟩
  have hnsq : ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 := fun h => hnw ⟨hp, h⟩
  exact (prime_dvd_simplePart_iff hp).mpr
    (Finset.mem_filter.mpr ⟨hpf, hnsq⟩)

/-- **`U` is unbounded iff infinitely many primes are non-Wieferich.** -/
theorem U_unbounded_iff :
    (∀ M : ℕ, ∃ n, M < U n) ↔ {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime p}.Infinite := by
  constructor
  · intro hU hfin
    set P := ∏ p ∈ hfin.toFinset, p
    have hP : 0 < P := Finset.prod_pos fun _ hp => (hfin.mem_toFinset.mp hp).1.pos
    obtain ⟨n, hn⟩ := hU P
    have hsub : simpleFactors (2 ^ n - 1) ⊆ hfin.toFinset := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      exact hfin.mem_toFinset.mpr
        ⟨hpp, not_wieferich_of_dvd_U hpp ((prime_dvd_simplePart_iff hpp).mpr hp)⟩
    have hd : U n ∣ P := Finset.prod_dvd_prod_of_subset _ _ _ hsub
    exact absurd (Nat.le_of_dvd hP hd) (not_le.mpr hn)
  · intro hinf M
    obtain ⟨p, ⟨hp, hnw⟩, hpM⟩ := hinf.exists_gt (M + 2)
    have hp2 : p ≠ 2 := by omega
    exact ⟨p - 1, lt_of_lt_of_le (by omega)
      (Nat.le_of_dvd (simplePart_pos _) (dvd_U_pred hp hp2 hnw))⟩

/-- At squarefree `2^n - 1`, `U n = 2^n - 1`. -/
theorem U_eq_of_squarefree {n : ℕ} (h : Squarefree (2 ^ n - 1)) : U n = 2 ^ n - 1 := by
  have hx : 2 ^ n - 1 ≠ 0 := h.ne_zero
  have hfilt : simpleFactors (2 ^ n - 1) = (2 ^ n - 1).primeFactors := by
    refine Finset.filter_true_of_mem fun p hp hsq => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact hpp.one_lt.ne' (Nat.isUnit_iff.mp (h p (by simpa [sq] using hsq)))
  rw [U, simplePart, hfilt, Nat.prod_primeFactors_of_squarefree h]

/-- Rotkiewicz's theorem, recovered from the simple part. -/
theorem rotkiewicz_via_U :
    {n : ℕ | Squarefree (mersenne n)}.Infinite →
      {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime p}.Infinite := by
  intro hinf
  refine U_unbounded_iff.mp fun M => ?_
  obtain ⟨n, hn, hnM⟩ := hinf.exists_gt (M + 1)
  refine ⟨n, ?_⟩
  rw [U_eq_of_squarefree hn]
  have : n < 2 ^ n := Nat.lt_two_pow_self
  omega

end MersenneSimplePart

#print axioms MersenneSimplePart.erdos936_mersenne_iff
#print axioms MersenneSimplePart.not_wieferich_of_dvd_U
#print axioms MersenneSimplePart.dvd_U_pred
#print axioms MersenneSimplePart.U_unbounded_iff
#print axioms MersenneSimplePart.U_eq_of_squarefree
#print axioms MersenneSimplePart.rotkiewicz_via_U
