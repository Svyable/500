import Mirror

namespace Bridge
/-- Necessary conditions on the actual difference set, with no assumed
multiplier or arithmetic test. -/
theorem semiprimeBarrier {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
    {d : I → G} {n p r t e : ℕ} (P : Perfect d) (size : Fintype.card I = n+1)
    (order : Fintype.card G = n*n+n+1) (prime : (n*n+n+1).Prime)
    (pp : p.Prime) (rp : r.Prime) (lt : p < r) (hn : n=p*r)
    (side : t=n ∨ t=n+1) (form : t=21*2^e) :
    458 ≤ e ∧ 2^154 < p ∧ 2*(n*n+n+1) < p^6 := by
  have h := Nat.mul_le_mul pp.two_le rp.two_le
  have : Fact (n*n+n+1).Prime := ⟨prime⟩
  obtain ⟨s,hs,sd,F⟩ := commonExponent P size order rfl (by omega)
  have td : 3 ∣ t := by rw [form]; exact dvd_mul_of_dvd_left (by decide) _
  have st : s = t := by omega
  have dv : p ∣ n := hn.symm ▸ Nat.dvd_mul_right p r
  have g : Generated n p := by simpa using Generated.power dv 1
  have c := F _ g 21 e (dvd_of_eq (st.trans form))
  rw [← Nat.cast_pow,← Nat.cast_one (R := ZMod (n*n+n+1)),ZMod.natCast_eq_natCast_iff] at c
  rcases side with a|a
  · have low : 458 ≤ e := by
      by_contra! bad
      exact eitherSide21 pp rp lt hn prime (.inl a) form (by omega) c
    have two : 2 ∣ p*r := by
      rw [← hn,← a,form]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : e ≠ 0)) _
    have small : 2=p ∨ 2=r :=
      ((by decide : Nat.Prime 2).dvd_mul.mp two).imp
        (Nat.prime_dvd_prime_iff_eq (by decide) pp).mp
        (Nat.prime_dvd_prime_iff_eq (by decide) rp).mp
    have d : 3 ∣ p*r := by rw [← hn,← a,form]; exact dvd_mul_of_dvd_left (by decide) _
    have three : 3=p ∨ 3=r :=
      ((by decide : Nat.Prime 3).dvd_mul.mp d).imp
        (Nat.prime_dvd_prime_iff_eq (by decide) pp).mp
        (Nat.prime_dvd_prime_iff_eq (by decide) rp).mp
    have h2 := pp.two_le
    have e6 : p*r = 6 := by rw [show p=2 by omega,show r=3 by omega]
    omega
  · exact barrier21 pp rp lt hn prime (a.symm.trans form) c

#print axioms semiprimeBarrier
end Bridge
