import Orbits

namespace Bridge
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
  {d : I → G} {n v q k : ℕ}

private theorem liftBound (_hn : 2 ≤ n) (hq : 2 ≤ q)
    (dv : q ∣ n) (hk : 0 < k) (formula : v = n*n+n+1)
    (small : q^k ≤ (q-1)*v)
    {r : ℕ} (hr : 0 < r) (lt : r < v) (kind : r = 1 ∨ n ∣ r)
    (eq : q^k ≡ r [MOD v]) : n ∣ q^k := by
  have h : q^k % v = r := Eq.trans eq (Nat.mod_eq_of_lt lt)
  let c := q^k / v
  have ec : r + v*c = q^k := by
    simpa only [h] using Nat.mod_add_div (q^k) v
  clear_value c
  have low : c < q-1 := by
    by_contra! ge
    have u := Nat.mul_le_mul_right v ge
    rw [Nat.mul_comm c v] at u
    omega
  have dq : q ∣ q^k := dvd_pow_self q (by omega)
  have wc : q ∣ r+c := by
    have h' : q ∣ (n*n+n)*c := dvd_mul_of_dvd_left
      (dvd_add (dvd_mul_of_dvd_left dv _) dv) _
    rw [← ec,formula,add_mul,one_mul,← add_assoc,add_right_comm] at dq
    exact (Nat.dvd_add_iff_left h').mpr dq
  rcases kind with rfl|d
  · have u := Nat.le_of_dvd (by omega : 0 < 1+c) wc
    omega
  have z := (Nat.dvd_add_iff_right (dv.trans d)).mpr wc
  have zero : c = 0 := by
    by_contra! nz
    have := Nat.le_of_dvd (by omega : 0 < c) z
    omega
  rw [← ec,zero,mul_zero,add_zero]
  exact d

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
  rcases cubeRoots (n := n) rfl c with h|h|h
  · rw [← Nat.cast_one (R := ZMod v),ZMod.natCast_eq_natCast_iff] at h
    exact liftBound hn hq dv hk rfl small (by decide) (by omega) (.inl rfl) h
  · rw [ZMod.natCast_eq_natCast_iff] at h
    exact liftBound hn hq dv hk rfl small (by omega) (by omega) (.inr (dvd_refl _)) h
  · rw [pow_two,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff] at h
    exact liftBound hn hq dv hk rfl small (Nat.mul_pos (by omega) (by omega)) (by omega)
      (.inr (Nat.dvd_mul_right _ _)) h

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
