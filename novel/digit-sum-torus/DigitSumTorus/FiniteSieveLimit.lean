/-
SPDX-License-Identifier: Apache-2.0
Independent finite-sieve limitation by Sven Hardy Benson (AI-assisted).
Fermat–Euler and the structure of the finite group of units are classical.
The related setting of Borowiecki, arXiv:2610.33567, is a different
power-sum problem; no theorem from it is assumed here.
A fixed finite collection of moduli cannot eliminate every large prime
exponent for any even base. This does not assert a genuine integer power,
or preclude a collection of moduli that varies with the exponent.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace DigitSumTorus

/-- With a positive common exponent divisible by M!, the normalized four-term
sum is a unit modulo M for every even base. -/
theorem factorial_step_unit {B M d : ℕ} (hB : 2 ∣ B) (hM : 1 < M)
    (hd : 0 < d) (hfac : Nat.factorial M ∣ d) :
    Nat.Coprime (1 + B ^ d + B ^ (2 * d) + B ^ (3 * d)) M := by
  apply Nat.coprime_of_dvd'
  intro p hp hsum hpM
  have hzero := Nat.modEq_zero_iff_dvd.mpr hsum
  have hone : 1 ≡ 1 [MOD p] := Nat.ModEq.refl _
  by_cases hpB : p ∣ B
  · have h := Nat.modEq_zero_iff_dvd.mpr hpB
    have ha : B ^ d ≡ 0 [MOD p] := by
      simpa only [zero_pow hd.ne'] using h.pow d
    have hb : B ^ (2 * d) ≡ 0 [MOD p] := by
      simpa only [zero_pow (by omega : 2 * d ≠ 0)] using h.pow (2 * d)
    have hc : B ^ (3 * d) ≡ 0 [MOD p] := by
      simpa only [zero_pow (by omega : 3 * d ≠ 0)] using h.pow (3 * d)
    have h1 : 1 + B ^ d + B ^ (2 * d) + B ^ (3 * d) ≡ 1 [MOD p] := by
      simpa only [Nat.add_zero] using ((hone.add ha).add hb).add hc
    exact Nat.modEq_zero_iff_dvd.mp (h1.symm.trans hzero)
  · have hple : p ≤ M := Nat.le_of_dvd (by omega) hpM
    have hdiv : p - 1 ∣ Nat.factorial M :=
      Nat.dvd_factorial (by have := hp.two_le; omega) (by omega)
    obtain ⟨j, hj⟩ := dvd_trans hdiv hfac
    have hc : Nat.Coprime B p :=
      ((Nat.coprime_or_dvd_of_prime hp B).resolve_right hpB).symm
    have ha : B ^ d ≡ 1 [MOD p] := by
      rw [hj, pow_mul]
      simpa only [one_pow] using (Nat.ModEq.pow_card_sub_one_eq_one hp hc).pow j
    have hb : B ^ (2 * d) ≡ 1 [MOD p] := by
      rw [Nat.mul_comm 2 d, pow_mul]
      simpa only [one_pow] using ha.pow 2
    have hc' : B ^ (3 * d) ≡ 1 [MOD p] := by
      rw [Nat.mul_comm 3 d, pow_mul]
      simpa only [one_pow] using ha.pow 3
    have h4 : 1 + B ^ d + B ^ (2 * d) + B ^ (3 * d) ≡ 4 [MOD p] :=
      ((hone.add ha).add hb).add hc'
    have h4div := Nat.modEq_zero_iff_dvd.mp (h4.symm.trans hzero)
    have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ (2 : ℕ) ^ 2 from h4div)
    have hpEq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    exact False.elim (hpB (hpEq.symm ▸ hB))

/-- Raising to an exponent coprime to the totient is surjective on units.
Take the value of a root in the actual native group of units. -/
theorem unit_root_modEq {M k R : ℕ} (hM : 1 < M)
    (hk : Nat.Coprime k M.totient) (hR : Nat.Coprime R M) :
    ∃ n : ℕ, n ^ k ≡ R [MOD M] := by
  let : NeZero M := ⟨by omega⟩
  let u : (ZMod M)ˣ := ZMod.unitOfCoprime R hR
  have horder : orderOf u ∣ M.totient := orderOf_dvd_of_pow_eq_one (ZMod.pow_totient u)
  obtain ⟨j, hj⟩ := exists_pow_eq_self_of_coprime (x := u)
    (hk.coprime_dvd_right horder)
  let z : ZMod M := ↑(u ^ j)
  have he : (u ^ j) ^ k = u := by
    rw [← pow_mul, Nat.mul_comm j k, pow_mul]
    exact hj
  have hcast := congrArg (fun v : (ZMod M)ˣ => (v : ZMod M)) he
  have hz : z ^ k = (R : ZMod M) := by
    simpa only [z, Units.val_pow_eq_pow_val, u, ZMod.coe_unitOfCoprime] using hcast
  refine ⟨z.val, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_pow, ZMod.natCast_zmod_val, hz]

/-- Arbitrarily large distinct exponent triples survive a fixed finite
modulus whenever the power exponent is coprime to its totient. -/
theorem fixed_modulus_survivor {B M k : ℕ} (_hBpos : 2 ≤ B) (hB : 2 ∣ B)
    (hM : 1 < M) (hk : Nat.Coprime k M.totient) (T : ℕ) :
    ∃ a b c n : ℕ, T < a ∧ a < b ∧ b < c ∧
      Nat.Coprime (1 + B ^ a + B ^ b + B ^ c) M ∧
      n ^ k ≡ 1 + B ^ a + B ^ b + B ^ c [MOD M] := by
  let d := Nat.factorial M * (T + 1)
  have hd : T < d := by
    have h := Nat.mul_le_mul_right (T + 1) (show 1 ≤ Nat.factorial M from Nat.factorial_pos M)
    simp only [one_mul] at h
    dsimp [d]
    omega
  have hc := factorial_step_unit hB hM (by omega : 0 < d)
    (show Nat.factorial M ∣ d from ⟨T + 1, rfl⟩)
  obtain ⟨n, hn⟩ := unit_root_modEq hM hk hc
  exact ⟨d, 2 * d, 3 * d, n, hd, by omega, by omega, hc, hn⟩

/-- A product M of any fixed finite collection of positive moduli handles
them simultaneously: the same exponent triple and root work for every divisor. -/
theorem large_prime_survives_divisors {B M k : ℕ} (hBpos : 2 ≤ B) (hB : 2 ∣ B)
    (hM : 1 < M) (hk : k.Prime) (hlarge : M.totient < k) (T : ℕ) :
    ∃ a b c n : ℕ, T < a ∧ a < b ∧ b < c ∧
      Nat.Coprime (1 + B ^ a + B ^ b + B ^ c) M ∧
      ∀ m : ℕ, m ∣ M → n ^ k ≡ 1 + B ^ a + B ^ b + B ^ c [MOD m] := by
  have hphi : M.totient ≠ 0 := ne_of_gt (Nat.totient_pos.mpr (by omega))
  have hcop := Nat.coprime_of_lt_prime hphi hlarge hk
  obtain ⟨a, b, c, n, ha, hb, hc, hu, hn⟩ :=
    fixed_modulus_survivor hBpos hB hM hcop T
  exact ⟨a, b, c, n, ha, hb, hc, hu, fun m hm => hn.of_dvd hm⟩

/-- Odd bases need not have a unit survivor: 9 has every power equal to
1 modulo 8, whereas no cube has residue 4 modulo 8. -/
theorem odd_base9_mod8_control (n a b c : ℕ) :
    ¬ n ^ 3 ≡ 1 + 9 ^ a + 9 ^ b + 9 ^ c [MOD 8] := by
  intro h
  have h9 : 9 ≡ 1 [MOD 8] := by decide
  have hone : 1 ≡ 1 [MOD 8] := Nat.ModEq.refl _
  have h4 : 1 + 9 ^ a + 9 ^ b + 9 ^ c ≡ 4 [MOD 8] := by
    have hs : (1 : ℕ) + 1 + 1 + 1 = 4 := by decide
    simpa only [one_pow, hs] using ((hone.add (h9.pow a)).add (h9.pow b)).add (h9.pow c)
  have hc := h.trans h4
  change n ^ 3 % 8 = 4 at hc
  have hr : ∀ x : Fin 8, x.val ^ 3 % 8 ≠ 4 := by decide +kernel
  have hn := hr ⟨n % 8, Nat.mod_lt _ (by decide)⟩
  exact hn ((Nat.pow_mod n 3 8).symm.trans hc)

end DigitSumTorus
