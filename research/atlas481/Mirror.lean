import Window

namespace Bridge
variable {n p r k : ℕ}

/-- Every factor and its complementary factor pass or fail together.
Neither primality of the group order nor primality of the factors is needed. -/
theorem complementary (hn : n=p*r) (k : ℕ) :
    p^(3*k) ≡ 1 [MOD n*n+n+1] ↔ r^(3*k) ≡ 1 [MOD n*n+n+1] := by
  let v := n*n+n+1
  have C : n^3 ≡ 1 [MOD v] := by
    by_cases h : n=0
    · unfold v; rw [h]; decide
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero h
    have B : n^3 = 1+v*u := by unfold v; rw [hu,Nat.succ_eq_add_one]; ring
    rw [B]
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left]
  have both : p^(3*k)*r^(3*k) ≡ 1 [MOD v] := by
    rw [← mul_pow,← hn,pow_mul]
    simpa using C.pow k
  constructor
  · intro h
    have a := h.mul_right (r^(3*k))
    rw [one_mul] at a
    exact a.symm.trans both
  · intro h
    have a := h.mul_left (p^(3*k))
    rw [mul_one] at a
    exact a.symm.trans both

/-- Exact reduction in the prime case. -/
theorem threeWays (hn : n=p*r) (hp : 0 < p) (hr : 0 < r)
    (prime : (n*n+n+1).Prime) (k : ℕ) :
    p^(3*(k+2)) ≡ 1 [MOD n*n+n+1] ↔
    p^(k+2) ≡ 1 [MOD n*n+n+1] ∨
    p^(k+1) ≡ r [MOD n*n+n+1] ∨
    p^k ≡ r^2 [MOD n*n+n+1] := by
  let v := n*n+n+1
  have : Fact v.Prime := ⟨prime⟩
  have pl : p ≤ n := hn.symm ▸ Nat.le_mul_of_pos_right _ hr
  have nz : (p : ZMod v) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro d
    have := Nat.le_of_dvd hp d
    unfold v at this
    omega
  have c : ((p : ZMod v)^(k+2))^3 = 1 ↔
      (p : ZMod v)^(k+2) = 1 ∨ (p : ZMod v)^(k+2) = n ∨
      (p : ZMod v)^(k+2) = (n : ZMod v)^2 := by
    refine ⟨cubeRoots (n := n) rfl,?_⟩
    rintro (h|h|h)
    · rw [h,one_pow]
    · rw [h,periodThree (n := n) (v := v) rfl]
    · rw [h,← pow_mul,show 2*3=3*2 by decide,pow_mul,
        periodThree (n := n) (v := v) rfl,one_pow]
  have e : (n : ZMod v) = p*(r : ZMod v) := by rw [hn,Nat.cast_mul]
  have m : (p : ZMod v)^(k+2) = n ↔ (p : ZMod v)^(k+1) = r := by
    rw [e,pow_succ',mul_right_inj' nz]
  have l : (p : ZMod v)^(k+2) = (n : ZMod v)^2 ↔ (p : ZMod v)^k = (r : ZMod v)^2 := by
    rw [e,mul_pow,add_comm k 2,pow_add,mul_right_inj' (pow_ne_zero 2 nz)]
  rw [m,l] at c
  rw [Nat.mul_comm 3,← ZMod.natCast_eq_natCast_iff,← ZMod.natCast_eq_natCast_iff,
    ← ZMod.natCast_eq_natCast_iff,← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_pow,Nat.cast_one,pow_mul]
  exact c

#print axioms complementary
#print axioms threeWays
end Bridge

namespace Bridge
theorem eitherSide21 {n p r t e : ℕ} (pp : p.Prime) (rp : r.Prime) (lt : p < r)
    (hn : n=p*r) (prime : (n*n+n+1).Prime) (side : t=n ∨ t=n+1)
    (form : t=21*2^e) (bound : e ≤ 457) :
    ¬ p^21 ≡ 1 [MOD n*n+n+1] := by
  rcases side with h|h
  · have d : 3 ∣ p*r := by rw [← hn,← h,form]; exact dvd_mul_of_dvd_left (by decide) _
    have u : 7 ∣ p*r := by rw [← hn,← h,form]; exact dvd_mul_of_dvd_left (by decide) _
    have three : 3=p ∨ 3=r :=
      ((by decide : Nat.Prime 3).dvd_mul.mp d).imp
        (Nat.prime_dvd_prime_iff_eq (by decide) pp).mp
        (Nat.prime_dvd_prime_iff_eq (by decide) rp).mp
    have seven : 7=p ∨ 7=r :=
      ((by decide : Nat.Prime 7).dvd_mul.mp u).imp
        (Nat.prime_dvd_prime_iff_eq (by decide) pp).mp
        (Nat.prime_dvd_prime_iff_eq (by decide) rp).mp
    rw [hn,show p=3 by omega,show r=7 by omega]
    decide
  · exact window21 pp rp lt hn prime (h.symm.trans form) bound
#print axioms eitherSide21
end Bridge

namespace Bridge
set_option exponentiation.threshold 1000 in
theorem barrier21 {n p r e : ℕ} (pp : p.Prime) (rp : r.Prime) (lt : p < r)
    (hn : n=p*r) (prime : (n*n+n+1).Prime) (form : n+1=21*2^e)
    (hit : p^21 ≡ 1 [MOD n*n+n+1]) :
    458 ≤ e ∧ 2^154 < p ∧ 2*(n*n+n+1) < p^6 := by
  have low : 458 ≤ e := by
    by_contra! bad
    exact window21 pp rp lt hn prime form (by omega) hit
  have odd : n%2 = 1 := by
    cases e with
    | zero => omega
    | succ e => rw [pow_succ] at form; omega
  have high := semiprime21 pp rp lt hn odd prime hit
  refine ⟨low,?_,high⟩
  have nlo : 2^462 ≤ n := by
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) low
    omega
  have b := Nat.mul_le_mul nlo nlo
  by_contra! bad
  have h := Nat.pow_le_pow_left bad 6
  rw [show (2^154 : ℕ)^6 = 2^462*2^462 by decide] at h
  omega

#print axioms barrier21
end Bridge
