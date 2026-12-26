import Least

namespace Bridge
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
  {d : I → G} {n v q k : ℕ}

/-- A small power of any divisor of n forces n to divide that power.
The extra factor q−1 comes from reducing the quotient modulo q. -/
theorem powerGap (P : Perfect d) (size : Fintype.card I = n+1)
    (order : Fintype.card G = n*n+n+1) (prime : (n*n+n+1).Prime)
    (hn : 2 ≤ n) {t e : ℕ} (side : t = n ∨ t = n+1) (three : 3 ∣ t)
    (cover : t ∣ 3*k*2^e) (hk : 0 < k) (hq : 2 ≤ q) (dv : q ∣ n)
    (small : q^k ≤ (q-1)*(n*n+n+1)) : n ∣ q^k := by
  let v := n*n+n+1
  have : Fact v.Prime := ⟨prime⟩
  obtain ⟨s,hs,sd,F⟩ := commonExponent (v := v) P size order rfl hn
  have st : s = t := by omega
  subst s
  have g : Generated n q := by simpa using Generated.power dv 1
  have c : ((q^k : ℕ) : ZMod v)^3 = 1 := by
    rw [Nat.cast_pow,← pow_mul,Nat.mul_comm k 3]
    exact F q g _ e cover
  apply cubicLift prime hn hq dv (dvd_pow_self q (by omega)) small
  rw [← Nat.cast_pow,← Nat.cast_one (R := ZMod v),ZMod.natCast_eq_natCast_iff] at c
  exact c

private theorem fifth (hq : 2 ≤ q) (large : q*(q+1) ≤ n) :
    q^5 ≤ (q-1)*(n*n+n+1) := by
  have z : (q-1)*((q*(q+1))*(q*(q+1))) =
      q^5 + q^2*((q-2)*(q+1)+1) := by
    obtain ⟨a,rfl⟩ : ∃ a, q = a+2 := ⟨q-2,by omega⟩
    rw [show a+2-1 = a+1 by omega, Nat.add_sub_cancel]
    ring
  exact (show q^5 ≤ (q-1)*((q*(q+1))*(q*(q+1))) by omega).trans
    (Nat.mul_le_mul_left _ ((Nat.mul_le_mul large large).trans (by omega)))

theorem shortPower (P : Perfect d) (size : Fintype.card I = n+1)
    (order : Fintype.card G = n*n+n+1) (prime : (n*n+n+1).Prime)
    (hn : 2 ≤ n) {t e : ℕ} (side : t = n ∨ t = n+1) (three : 3 ∣ t)
    (cover : t ∣ 3*k*2^e) (hk : 0 < k) (cap : k ≤ 5) :
    ∃ p j : ℕ, p.Prime ∧ j ≤ 5 ∧ n = p^j := by
  by_cases hp : n.Prime
  · exact ⟨n,1,hp,by decide,(pow_one n).symm⟩
  let p := n.minFac
  have pr : p.Prime := Nat.minFac_prime (by omega)
  have big : 2 ≤ p := pr.two_le
  have sq : p*p ≤ n := by simpa [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hp
  by_cases h : n = p*p
  · exact ⟨p,2,pr,by decide,h.trans (pow_two p).symm⟩
  have dv : p ∣ n := Nat.minFac_dvd n
  have large : p*(p+1) ≤ n := by
    obtain ⟨m,hm⟩ := dv
    have l : p < m := (Nat.mul_lt_mul_left (by omega : 0 < p)).mp (by omega)
    exact hm.symm ▸ Nat.mul_le_mul_left p l
  have w := powerGap P size order prime hn side three cover hk big dv
    ((Nat.pow_le_pow_right (by omega : 0 < p) cap).trans (fifth big large))
  obtain ⟨j,hj,h⟩ := (Nat.dvd_prime_pow pr).mp w
  exact ⟨p,j,pr,hj.trans cap,h⟩

#print axioms powerGap
#print axioms shortPower
end Bridge
