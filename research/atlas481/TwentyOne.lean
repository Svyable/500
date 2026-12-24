import Sharp

namespace Bridge

/-- When 3 does not divide j, the order-three factor q²+q+1 divides
q^{2j}+q^j+1, because q has multiplicative order dividing 3 modulo it. -/
theorem tripleFactor (q j : ℕ) (hj : j % 3 = 1 ∨ j % 3 = 2) :
    q*q+q+1 ∣ q^j*q^j+q^j+1 := by
  have h : (q : ZMod (q*q+q+1))*q+q+1 = 0 := by
    exact_mod_cast ZMod.natCast_self (q*q+q+1)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  generalize (q : ZMod (q*q+q+1)) = x at h ⊢
  have p : x^3 = 1 := by
    have e : x^3 = (x*x+x+1)*(x-1)+1 := by ring
    rw [e,h,zero_mul,zero_add]
  have r : x^j = x^(j%3) := by
    conv_lhs => rw [← Nat.mod_add_div j 3]
    rw [pow_add,pow_mul,p,one_pow,mul_one]
  rw [r]
  rcases hj with e|e <;> rw [e]
  · rw [pow_one]; exact h
  · have f : x^2*x^2+x^2+1 = (x*x+x+1)*(x*x-x+1) := by ring
    rw [f,h,zero_mul]

/-- A prime power n = q^j with j ≥ 2 and 3 ∤ j never has n²+n+1 prime. -/
theorem notTriplePower {q j : ℕ} (hq : 2 ≤ q) (hj2 : 2 ≤ j)
    (hj : j % 3 = 1 ∨ j % 3 = 2) (pr : (q^j*q^j+q^j+1).Prime) : False := by
  have e := tripleFactor q j hj
  have lt : q < q^j := by
    have a := Nat.pow_le_pow_right (by omega : 0 < q) hj2
    rw [pow_two] at a
    have b := Nat.mul_le_mul_left q hq
    omega
  have le := Nat.mul_le_mul lt.le lt.le
  rcases pr.eq_one_or_self_of_dvd _ e with h|h <;> omega

/-- A prime cube q³ with q³+1 = 21·2^e does not exist: the odd factor
q²−q+1 of q³+1 would divide 21. -/
theorem cubeTwentyOne {q e : ℕ} (p : q.Prime) (form : q^3+1 = 21*2^e) : False := by
  have hq := p.two_le
  have bound : q ≤ 5 := by
    let m := q*(q-1)+1
    have dv : m ∣ q^3+1 := by
      refine ⟨q+1,?_⟩
      unfold m
      obtain ⟨a,rfl⟩ : ∃ a, q = a+1 := ⟨q-1,by omega⟩
      rw [Nat.add_sub_cancel]
      ring
    have odd : m%2 = 1 := by
      unfold m
      rw [Nat.add_mod,Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one q with h|h
      · rw [h,zero_mul]; rfl
      · rw [h,show (q-1)%2=0 by omega]
    have cp : m.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr odd)
    have h : m ∣ 21 := (cp.pow_right e).dvd_of_dvd_mul_right (form ▸ dv)
    have small : m ≤ 21 := Nat.le_of_dvd (by norm_num) h
    by_contra! big
    have l := Nat.mul_le_mul big (show 5 ≤ q-1 by omega)
    unfold m at small
    omega
  have two := Nat.one_le_two_pow (n := e)
  interval_cases q
  · omega
  · omega
  · exact absurd p (by decide)
  · have h3 : 3 ∣ 2^e := ⟨2,by omega⟩
    exact absurd ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3) (by decide)

private theorem seventh {q n : ℕ} (hq : 2 ≤ q) (large : q*q*(q+1) ≤ n) :
    q^7 ≤ (q-1)*(n*n+n+1) := by
  have z : q^7 ≤ (q-1)*((q*q*(q+1))*(q*q*(q+1))) := by
    obtain ⟨a,rfl⟩ : ∃ a, q = a+2 := ⟨q-2,by omega⟩
    rw [show a+2-1 = a+1 by omega]
    calc (a+2)^7 ≤ (a+2)^7 + (a+2)^4*(a^2+3*a+1) := Nat.le_add_right _ _
      _ = _ := by ring
  exact z.trans (Nat.mul_le_mul_left _ ((Nat.mul_le_mul large large).trans (by omega)))

/-- The first odd part not covered by the small-odd-part classification.
For prime group order, let t be the multiple of 3 among n and n+1 and
suppose t = 21·2^e. Then n is prime, or n+1 = 21·2^e and n = q·p is a
product of two distinct primes q < p whose smaller factor is too large for
the power gap: (q−1)(n²+n+1) < q^7. The order n = 21 is excluded because
3^21 ≢ 1 modulo 463. -/
theorem oddPartTwentyOne {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
    {d : I → G} {n t e : ℕ} (P : Perfect d) (size : Fintype.card I = n+1)
    (order : Fintype.card G = n*n+n+1) (prime : (n*n+n+1).Prime)
    (hn : 2 ≤ n) (side : t=n ∨ t=n+1) (three : 3 ∣ t) (form : t = 21*2^e) :
    n.Prime ∨ (n+1 = 21*2^e ∧ ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ q < p ∧
      n = q*p ∧ (q-1)*(n*n+n+1) < q^7) := by
  have cover : t ∣ 3*7*2^e := ⟨1,by rw [form]; ring⟩
  rcases side with h|h
  · rw [h] at form three cover
    exfalso
    rcases Nat.eq_zero_or_pos e with ez|epos
    · rw [ez,pow_zero,mul_one] at form
      have : Fact (n*n+n+1).Prime := ⟨prime⟩
      obtain ⟨s,hs,sd,F⟩ := commonExponent (v := n*n+n+1) P size order rfl hn
      have g : Generated n 3 := by simpa using Generated.power three 1
      have s21 : s = 21 := by omega
      have c := F 3 g 21 0 (by rw [s21]; norm_num)
      have c' : ((3^21 : ℕ) : ZMod (n*n+n+1)) = ((1 : ℕ) : ZMod (n*n+n+1)) := by
        rw [Nat.cast_pow,Nat.cast_one]; exact c
      have m := (ZMod.natCast_eq_natCast_iff _ _ _).mp c'
      rw [form] at m
      exact absurd m (by decide)
    · have e1 : 2^e = 2*2^(e-1) := by
        rw [← pow_succ']; congr 1; omega
      have dv : 2 ∣ n := ⟨21*2^(e-1),by rw [form,e1]; ring⟩
      have big : 42 ≤ n := by rw [form,e1]; have := Nat.one_le_two_pow (n := e-1); omega
      have small : 2^7 ≤ (2-1)*(n*n+n+1) := by
        have := Nat.mul_le_mul big big
        norm_num
        omega
      have w := powerGap P size order prime hn (t := n) (Or.inl rfl) three cover
        (by norm_num) le_rfl dv small
      exact absurd (three.trans w) (by decide)
  · rw [h] at form three cover
    by_cases hp : n.Prime
    · exact .inl hp
    right
    refine ⟨form,?_⟩
    obtain ⟨q,hqdef⟩ : ∃ q, q = n.minFac := ⟨_,rfl⟩
    have pr : q.Prime := hqdef ▸ Nat.minFac_prime (by omega)
    have hq := pr.two_le
    have dv : q ∣ n := hqdef ▸ Nat.minFac_dvd n
    have noPower : ∀ j, 2 ≤ j → j ≤ 7 → n ≠ q^j := by
      intro j j2 j7 eq
      rw [eq] at prime form
      rcases (show j%3=1 ∨ j%3=2 ∨ j=3 ∨ j=6 by omega) with a|a|a|a
      · exact notTriplePower hq j2 (.inl a) prime
      · exact notTriplePower hq j2 (.inr a) prime
      · subst a; exact cubeTwentyOne pr form
      · subst a
        rw [show 6 = 3*2 by rfl,pow_mul] at prime
        exact notTriplePower (le_trans (by norm_num) (Nat.pow_le_pow_left hq 3))
          le_rfl (.inr rfl) prime
    by_cases small : q^7 ≤ (q-1)*(n*n+n+1)
    · exfalso
      have w := powerGap P size order prime hn (t := n+1) (Or.inr rfl) three cover
        (by norm_num) hq dv small
      obtain ⟨j,hj,eq⟩ := (Nat.dvd_prime_pow pr).mp w
      rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with a|a|a
      · rw [a,pow_zero] at eq; omega
      · rw [a,pow_one] at eq; exact hp (eq ▸ pr)
      · exact noPower j a hj eq
    rw [not_le] at small
    obtain ⟨m,hm⟩ := dv
    have m1 : m ≠ 1 := by
      rintro rfl; rw [mul_one] at hm; exact hp (hm ▸ pr)
    have m0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm; omega
    have mn : m ∣ n := Dvd.intro_left q hm.symm
    have qm : q ≤ m.minFac := hqdef ▸
      Nat.minFac_le_of_dvd (Nat.minFac_prime m1).two_le ((Nat.minFac_dvd m).trans mn)
    by_cases mp : m.Prime
    · have qle : q ≤ m := qm.trans (Nat.minFac_le (by omega))
      rcases qle.lt_or_eq with lt|eq
      · exact ⟨q,m,pr,mp,lt,hm,small⟩
      · exfalso
        exact noPower 2 le_rfl (by norm_num) (by rw [hm,← eq,pow_two])
    · exfalso
      have rs : m.minFac*m.minFac ≤ m := by
        simpa [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < m) mp
      have rpos : 0 < m.minFac := Nat.minFac_pos m
      obtain ⟨s,hs⟩ := Nat.minFac_dvd m
      generalize m.minFac = r at rs rpos hs qm
      subst hs
      have sr : r ≤ s := Nat.le_of_mul_le_mul_left rs rpos
      by_cases cube : r = q ∧ s = q
      · exact noPower 3 (by norm_num) (by norm_num)
          (by rw [hm,cube.1,cube.2]; ring)
      · have mq : q*(q+1) ≤ r*s := by
          rcases qm.lt_or_eq with lt|eq
          · exact Nat.mul_le_mul (by omega) (by omega)
          · have : q < s := by
              rcases (show q < s ∨ s = q by omega) with a|a
              · exact a
              · exact absurd ⟨eq.symm,a⟩ cube
            rw [← eq]
            exact Nat.mul_le_mul_left q (by omega)
        have large : q*q*(q+1) ≤ n := by
          rw [hm,mul_assoc]; exact Nat.mul_le_mul_left q mq
        have := seventh hq large
        omega

#print axioms tripleFactor
#print axioms cubeTwentyOne
#print axioms oddPartTwentyOne

/-- The two smallest members of the residual family whose group order is
prime, n = 671 = 11·61 and n = 1343 = 17·79, fail the common exponent:
the multiplier q = 11, respectively 17, has q^21 ≢ 1 modulo n²+n+1. -/
theorem residualFirst {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
    {d : I → G} {n : ℕ} (P : Perfect d) (size : Fintype.card I = n+1)
    (order : Fintype.card G = n*n+n+1) (prime : (n*n+n+1).Prime)
    (hn : n = 671 ∨ n = 1343) : False := by
  have : Fact (n*n+n+1).Prime := ⟨prime⟩
  obtain ⟨s,hs,sd,F⟩ := commonExponent (v := n*n+n+1) P size order rfl
    (by rcases hn with h|h <;> omega)
  have test (q e : ℕ) (dq : q ∣ n) (cover : s ∣ 21*2^e)
      (bad : ¬ q^21 ≡ 1 [MOD n*n+n+1]) : False := by
    have g : Generated n q := by simpa using Generated.power dq 1
    have c := F q g 21 e cover
    have c' : ((q^21 : ℕ) : ZMod (n*n+n+1)) = ((1 : ℕ) : ZMod (n*n+n+1)) := by
      rw [Nat.cast_pow,Nat.cast_one]; exact c
    exact bad ((ZMod.natCast_eq_natCast_iff _ _ _).mp c')
  rcases hn with h|h
  · have s672 : s = 672 := by omega
    exact test 11 5 (by rw [h]; norm_num) (by rw [s672]; norm_num)
      (by rw [h]; decide)
  · have s1344 : s = 1344 := by omega
    exact test 17 6 (by rw [h]; norm_num) (by rw [s1344]; norm_num)
      (by rw [h]; decide)

#print axioms residualFirst
end Bridge
