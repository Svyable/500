import Orbits

namespace Bridge
variable {n v q k a : ℕ}

/-- Lift a cubic residue using any common divisor of the base order and
the quantity being lifted. No hypothesis about a difference set. -/
theorem sharedLift {x : ℕ} (hq : 2 ≤ q)
    (dv : q ∣ n) (dq : q ∣ x) (formula : v = n*n+n+1)
    (small : x ≤ (q-1)*v)
    {r : ℕ} (hr : 0 < r) (lt : r < v) (kind : r = 1 ∨ n ∣ r)
    (eq : x ≡ r [MOD v]) : n ∣ x := by
  have h : x % v = r := Eq.trans eq (Nat.mod_eq_of_lt lt)
  let c := x / v
  have ec : r + v*c = x := by
    simpa only [h] using Nat.mod_add_div (x) v
  clear_value c
  have low : c < q-1 := by
    by_contra! ge
    have u := Nat.mul_le_mul_right v ge
    rw [Nat.mul_comm c v] at u
    omega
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

/-- Pure arithmetic test. The full common divisor can replace the first
power of the least prime in the previous lifting threshold. -/
theorem cubicLift (prime : (n*n+n+1).Prime) {x b : ℕ}
    (hn : 2 ≤ n) (hb : 2 ≤ b) (dv : b ∣ n) (dx : b ∣ x)
    (small : x ≤ (b-1)*(n*n+n+1)) (hit : x^3 ≡ 1 [MOD n*n+n+1]) : n ∣ x := by
  let v := n*n+n+1
  have : Fact v.Prime := ⟨prime⟩
  have c : (x : ZMod v)^3 = 1 := by
    rw [← Nat.cast_pow,← Nat.cast_one (R := ZMod v),ZMod.natCast_eq_natCast_iff]
    exact hit
  rcases cubeRoots (n := n) rfl c with h|h|h
  · rw [← Nat.cast_one (R := ZMod v),ZMod.natCast_eq_natCast_iff] at h
    exact sharedLift hb dv dx rfl small (by decide) (by omega) (.inl rfl) h
  · rw [ZMod.natCast_eq_natCast_iff] at h
    exact sharedLift hb dv dx rfl small (by omega) (by omega) (.inr (dvd_refl _)) h
  · rw [pow_two,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff] at h
    exact sharedLift hb dv dx rfl small (Nat.mul_pos (by omega) (by omega)) (by omega)
      (.inr (Nat.dvd_mul_right _ _)) h

private theorem productBound (q : ℕ) (L : List ℕ)
    (low : ∀ r ∈ L, q ≤ r) :
    q^L.length ≤ L.prod ∧
    (L.prod = q^L.length ∨ ∃ s : ℕ, L.length = s+1 ∧ q^s*(q+1) ≤ L.prod) := by
  induction L with
  | nil => simp
  | cons r L ih =>
    obtain ⟨le,e⟩ := ih (fun z hz => low z (by simp [hz]))
    have qr := low r (by simp)
    rw [List.length_cons,List.prod_cons,pow_succ']
    refine ⟨Nat.mul_le_mul qr le,?_⟩
    rcases e with h|⟨s,hs,hl⟩
    · by_cases eq : r = q
      · exact .inl (by rw [eq,h])
      exact .inr ⟨_,rfl,by rw [mul_comm]; exact Nat.mul_le_mul (by omega) le⟩
    · right
      refine ⟨_,rfl,?_⟩
      rw [hs,pow_succ',mul_assoc]
      exact Nat.mul_le_mul qr hl

private theorem scale (hq : 2 ≤ q) (ha : 0 < a) {s : ℕ}
    (large : q^s*(q+1) ≤ n) :
    q^(2*(s+1)+a) ≤ (q^a-1)*(n*n+n+1) := by
  have h : q*q ≤ (q-1)*(q+1+q) := by
    obtain ⟨r,rfl⟩ : ∃ r, q = r+2 := ⟨q-2,by omega⟩
    rw [show r+2-1 = r+1 by omega]
    have e : (r+1)*(r+2+1+(r+2)) = (r+2)*(r+2) + (r*r+3*r+1) := by ring
    omega
  have qa : q ≤ q^a := by simpa using Nat.pow_le_pow_right (by omega : 0 < q)
    (show 1 ≤ a from ha)
  have h' := h.trans (Nat.mul_le_mul_right (q+1+q) (Nat.sub_le_sub_right qa 1))
  have aux : q^a*(q*q) ≤ (q^a-1)*((q+1)*(q+1)) := by
    rw [show (q+1)*(q+1) = q*q+(q+1+q) by ring,mul_add]
    have l := Nat.add_le_add_left h' ((q^a-1)*(q*q))
    rw [← Nat.succ_mul, Nat.sub_add_cancel (by omega : 1 ≤ q^a)] at l
    exact l
  calc
    _ = q^s*q^s*(q^a*(q*q)) := by rw [pow_add, two_mul,pow_add,pow_succ]; ring
    _ ≤ q^s*q^s*((q^a-1)*((q+1)*(q+1))) := Nat.mul_le_mul_left _ aux
    _ = (q^a-1)*((q^s*(q+1))*(q^s*(q+1))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul large large).trans (by omega))

/-- Ω counts prime factors with multiplicity. If the least prime passes
the exponent test at 3k, k must exceed 2Ω(n)+a for every q^a dividing n. -/
theorem leastBreaks (prime : (n*n+n+1).Prime) (hn : 2 ≤ n)
    (mixed : ¬ ∃ p j : ℕ, p.Prime ∧ n = p^j)
    (ha : 0 < a) (dv : n.minFac^a ∣ n) (hk : 0 < k)
    (cap : k ≤ 2*n.primeFactorsList.length + a) :
    ¬ n.minFac^(3*k) ≡ 1 [MOD n*n+n+1] := by
  intro hit
  let q := n.minFac
  have pr : q.Prime := Nat.minFac_prime (by omega)
  have hq := pr.two_le
  have pn := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
  have l := (productBound q n.primeFactorsList (fun r h =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList h).two_le
      (Nat.dvd_of_mem_primeFactorsList h))).2
  rw [pn] at l
  obtain ⟨s,hs,large⟩ := l.resolve_left (fun e => mixed ⟨q,_,pr,e⟩)
  rw [hs] at cap
  rw [Nat.mul_comm 3 k,pow_mul] at hit
  have nd : n ∣ q^k := by
    by_cases h : a ≤ k
    · have qa : q ≤ q^a := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < q) (show 1 ≤ a from ha)
      exact cubicLift prime hn (hq.trans qa) dv (Nat.pow_dvd_pow q h)
        ((Nat.pow_le_pow_right (by omega) cap).trans (scale hq ha large)) hit
    · have dq : q^k ∣ n := (Nat.pow_dvd_pow q (by omega : k ≤ a)).trans dv
      have qk : q ≤ q^k := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < q) (show 1 ≤ k from hk)
      apply cubicLift prime hn (hq.trans qk) dq (dvd_refl _) _ hit
      exact (Nat.le_of_dvd (by omega : 0 < n) dq).trans
        ((show n ≤ n*n+n+1 by omega).trans (Nat.le_mul_of_pos_left _ (by omega)))
  obtain ⟨j,_,e⟩ := (Nat.dvd_prime_pow pr).mp nd
  exact mixed ⟨q,j,pr,e⟩

#print axioms sharedLift
#print axioms cubicLift
#print axioms leastBreaks
end Bridge

namespace Bridge
/-- A growing range of the prime group order conjecture, from the
standalone arithmetic theorem and the simultaneous orbit exponent. -/
theorem manyFactors {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
    {d : I → G} {n t k a e : ℕ} (P : Perfect d) (size : Fintype.card I = n+1)
    (order : Fintype.card G = n*n+n+1) (prime : (n*n+n+1).Prime)
    (hn : 2 ≤ n) (side : t=n ∨ t=n+1) (form : t = 3*k*2^e)
    (ha : 0 < a) (dv : n.minFac^a ∣ n)
    (cap : k ≤ 2*n.primeFactorsList.length + a) :
    ∃ p j : ℕ, p.Prime ∧ n = p^j := by
  have hk : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega,mul_zero,zero_mul] at form
    omega
  have td : 3 ∣ t := form.symm ▸ (dvd_mul_of_dvd_left (Nat.dvd_mul_right 3 k) (2^e))
  have : Fact (n*n+n+1).Prime := ⟨prime⟩
  obtain ⟨s,hs,sd,F⟩ := commonExponent P size order rfl hn
  have st : s = t := by omega
  have g : Generated n n.minFac := by simpa using Generated.power (Nat.minFac_dvd n) 1
  have c := F _ g (3*k) e (dvd_of_eq (st.trans form))
  by_contra mixed
  apply leastBreaks prime hn mixed ha dv hk cap
  rw [← Nat.cast_pow,← Nat.cast_one (R := ZMod (n*n+n+1)),ZMod.natCast_eq_natCast_iff] at c
  exact c

#print axioms manyFactors
end Bridge
