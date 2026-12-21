namespace ArbitraryAffine930

/-!
# Arbitrary-block private-root theorem for Erdős #930 affine factors

Pure core Lean 4 (no Mathlib) formalization of the arbitrary-block reduction
described in `novel/erdos-930-affine/ThreeAffine930.lean` / PR #215:

1. A strictly smaller positive slope `b < a` can hit an intercept `t` only when
   the reduced modulus `d = a / gcd(a, b) > 1` divides `t`.
2. Every `d > 1` has a prime divisor `p ≥ 2`, so choosing one prime divisor per
   strictly smaller slope yields a list `ps` of distinct primes.
3. By inclusion-exclusion (proved directly by induction on `ps` with integer
   scaling — no reals or Mathlib needed), in any run of `L` consecutive integers
   `x, x+1, ..., x+L-1`, the count `avoidCount x L ps` of integers divisible by
   none of the primes in `ps` satisfies
       |(∏ p) * avoidCount x L ps - L * ∏ (p - 1)| ≤ 2^s * (∏ p).
4. Since `2 * (p - 1) ≥ p` for every `p ≥ 2`, whenever `L > 4^s` there exists
   an intercept `t ∈ [x, x+L-1]` avoiding every prime in `ps`.
5. Consequently, for any finite list of competing affine blocks with positive
   slopes `b ≤ a` and disjoint equal-slope intercept intervals, a maximal-slope
   block of length `L > 4^s` (where `s` is the number of distinct chosen primes
   for the strictly smaller slopes) has a private root.
-/

/-- `a * u = b * t` has an integer solution `u`. -/
def Hits (a b t : Int) : Prop := ∃ u : Int, a * u = b * t

/-- Elementary primality predicate in core Lean. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ m : Nat, m ∣ p → m = 1 ∨ m = p

/-- Every natural number `≥ 2` has a prime divisor. -/
theorem exists_prime_dvd_aux : ∀ (n : Nat), 2 ≤ n → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  intro n
  refine Nat.strongRecOn n ?_
  intro k ih hk
  by_cases hprime : IsPrime k
  · exact ⟨k, hprime, Nat.dvd_refl k⟩
  · have hex : ∃ m : Nat, m ∣ k ∧ m ≠ 1 ∧ m ≠ k := by
      apply Classical.byContradiction
      intro hno
      apply hprime
      refine ⟨hk, ?_⟩
      intro m hm
      apply Classical.byContradiction
      intro hne
      apply hno
      exact ⟨m, hm, fun h => hne (Or.inl h), fun h => hne (Or.inr h)⟩
    obtain ⟨m, hmk, hm1, hmkne⟩ := hex
    have hkpos : 0 < k := by omega
    have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hmk hkpos
    have hmle : m ≤ k := Nat.le_of_dvd hkpos hmk
    have hmlt : m < k := Nat.lt_of_le_of_ne hmle hmkne
    have hm2 : 2 ≤ m := by omega
    obtain ⟨p, hp, hpm⟩ := ih m hmlt hm2
    exact ⟨p, hp, Nat.dvd_trans hpm hmk⟩

theorem exists_prime_dvd {d : Nat} (hd : 1 < d) : ∃ p : Nat, IsPrime p ∧ p ∣ d :=
  exists_prime_dvd_aux d (by omega)

/-- Distinct primes are coprime. -/
theorem prime_coprime_of_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.Coprime p q := by
  unfold Nat.Coprime
  have hdp : Nat.gcd p q ∣ p := Nat.gcd_dvd_left p q
  have hdq : Nat.gcd p q ∣ q := Nat.gcd_dvd_right p q
  rcases hp.2 _ hdp with h1 | hpe
  · exact h1
  · rw [hpe] at hdq
    rcases hq.2 _ hdq with hq1 | hqe
    · have := hp.1; omega
    · exact absurd hqe hne

/-- If `a` is a positive integer, `0 < b < a`, and `Hits a b t`, then the reduced
modulus `d = a / gcd(a, b)` satisfies `1 < d` and `(d : Int) ∣ t`. -/
theorem hits_imp_dvd_reduced {a b t : Int} (hb : 0 < b) (hba : b < a) (h : Hits a b t) :
    1 < a.natAbs / Nat.gcd a.natAbs b.natAbs ∧
      ((a.natAbs / Nat.gcd a.natAbs b.natAbs : Nat) : Int) ∣ t := by
  obtain ⟨u, hu⟩ := h
  have ha : 0 < a := by omega
  let g : Nat := Nat.gcd a.natAbs b.natAbs
  have ha_abs : (a.natAbs : Int) = a := Int.natAbs_of_nonneg (by omega)
  have hb_abs : (b.natAbs : Int) = b := Int.natAbs_of_nonneg (by omega)
  have hga : g ∣ a.natAbs := Nat.gcd_dvd_left a.natAbs b.natAbs
  have hgb : g ∣ b.natAbs := Nat.gcd_dvd_right a.natAbs b.natAbs
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left b.natAbs (by omega)
  let a' : Nat := a.natAbs / g
  let b' : Nat := b.natAbs / g
  have hga_eq : g * a' = a.natAbs := Nat.mul_div_cancel' hga
  have hgb_eq : g * b' = b.natAbs := Nat.mul_div_cancel' hgb
  have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hgpos
  have hblta' : b' < a' := by
    have h1 : g * b' < g * a' := by
      rw [hgb_eq, hga_eq]
      omega
    exact Nat.lt_of_mul_lt_mul_left h1
  have hb'pos : 0 < b' := by
    have h1 : 0 < g * b' := by rw [hgb_eq]; omega
    exact Nat.pos_of_mul_pos_left h1
  have ha'gt1 : 1 < a' := by omega
  have heq : (a' : Int) * u = (b' : Int) * t := by
    have h1 : (g : Int) * ((a' : Int) * u) = (g : Int) * ((b' : Int) * t) := by
      have ha_eq' : (g : Int) * (a' : Int) = a := by
        rw [← ha_abs]
        rw [← Int.natCast_mul]
        exact congrArg (fun n : Nat => (n : Int)) hga_eq
      have hb_eq' : (g : Int) * (b' : Int) = b := by
        rw [← hb_abs]
        rw [← Int.natCast_mul]
        exact congrArg (fun n : Nat => (n : Int)) hgb_eq
      calc (g : Int) * ((a' : Int) * u)
          = ((g : Int) * (a' : Int)) * u := by rw [Int.mul_assoc]
        _ = a * u := by rw [ha_eq']
        _ = b * t := hu
        _ = ((g : Int) * (b' : Int)) * t := by rw [hb_eq']
        _ = (g : Int) * ((b' : Int) * t) := by rw [Int.mul_assoc]
    exact Int.eq_of_mul_eq_mul_left (by omega : (g : Int) ≠ 0) h1
  have hdvd_nat : a' ∣ b' * t.natAbs := by
    refine ⟨u.natAbs, ?_⟩
    have := congrArg Int.natAbs heq
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
    exact this.symm
  have ha'_dvd_nat : a' ∣ t.natAbs := hcop.dvd_of_dvd_mul_left hdvd_nat
  have ha'_dvd_int : (a' : Int) ∣ t := by
    obtain ⟨k, hk⟩ := ha'_dvd_nat
    by_cases ht : 0 ≤ t
    · refine ⟨(k : Int), ?_⟩
      have htabs : (t.natAbs : Int) = t := Int.natAbs_of_nonneg ht
      rw [← htabs, hk, Int.natCast_mul]
    · refine ⟨-(k : Int), ?_⟩
      have htabs : (t.natAbs : Int) = -t := Int.ofNat_natAbs_of_nonpos (by omega)
      have : (a' : Int) * (k : Int) = -t := by rw [← htabs, hk, Int.natCast_mul]
      rw [Int.mul_neg]; omega
  exact ⟨ha'gt1, ha'_dvd_int⟩

/-! ## Interval divisibility counts and inclusion-exclusion -/

/-- Number of `k ∈ [0, L)` such that `(m : Int) ∣ x + k`. -/
def multCount (x : Int) : Nat → Nat → Nat
  | 0, _ => 0
  | L + 1, m =>
      multCount x L m + (if (m : Int) ∣ (x + (L : Int)) then 1 else 0)

/-- Exact telescoping identity for `multCount`:
`m * multCount x L m = L + ((x - 1) % m) - ((x + L - 1) % m)`. -/
theorem multCount_exact (x : Int) (m : Nat) (hm : 0 < m) :
    ∀ L : Nat,
      (m : Int) * (multCount x L m : Int) =
        (L : Int) + ((x - 1) % (m : Int)) - ((x + (L : Int) - 1) % (m : Int)) := by
  have hmI : (0 : Int) < (m : Int) := by omega
  intro L
  induction L with
  | zero =>
    simp [multCount]
  | succ L ih =>
    change (m : Int) * (((multCount x L m + if (m : Int) ∣ (x + (L : Int)) then 1 else 0) : Nat) : Int) = _
    rw [Int.natCast_add, Int.mul_add, ih]
    let y : Int := x + (L : Int) - 1
    have hy1 : x + (L : Int) = y + 1 := by omega
    have hy2 : x + ↑(L + 1) - 1 = y + 1 := by omega
    have hr_nonneg : 0 ≤ y % (m : Int) := Int.emod_nonneg y (by omega)
    have hr_lt : y % (m : Int) < (m : Int) := Int.emod_lt_of_pos y hmI
    have hr1_nonneg : 0 ≤ (y + 1) % (m : Int) := Int.emod_nonneg (y + 1) (by omega)
    have hr1_lt : (y + 1) % (m : Int) < (m : Int) := Int.emod_lt_of_pos (y + 1) hmI
    have hstep : (y + 1) % (m : Int) = (y % (m : Int) + 1) % (m : Int) := by
      have h1 := Int.add_emod y 1 (m : Int)
      have h2 := Int.add_emod (y % (m : Int)) 1 (m : Int)
      rw [Int.emod_emod] at h2
      omega
    have hy0 : y + 1 - 1 = y := by omega
    rw [hy1, hy2]
    by_cases hdvd : (m : Int) ∣ (y + 1)
    · have hz : (y + 1) % (m : Int) = 0 := Int.emod_eq_zero_of_dvd hdvd
      have hr_eq : y % (m : Int) = (m : Int) - 1 := by
        apply Classical.byContradiction
        intro hne
        have hlt : y % (m : Int) + 1 < (m : Int) := by omega
        have heq := Int.emod_eq_of_lt (show 0 ≤ y % (m : Int) + 1 by omega) hlt
        rw [← hstep] at heq
        omega
      simp only [hdvd, ↓reduceIte, Int.natCast_one, Int.mul_one]
      rw [hz, hy0, hr_eq]
      omega
    · have hne0 : (y + 1) % (m : Int) ≠ 0 := by
        intro h0
        exact hdvd (Int.dvd_of_emod_eq_zero h0)
      have hr_lt_m1 : y % (m : Int) + 1 < (m : Int) := by
        apply Classical.byContradiction
        intro hge
        have hr_eq : y % (m : Int) = (m : Int) - 1 := by omega
        have : (y + 1) % (m : Int) = 0 := by
          rw [hstep, hr_eq]
          have : (m : Int) - 1 + 1 = (m : Int) := by omega
          rw [this, Int.emod_self]
        exact hne0 this
      have hr1_eq : (y + 1) % (m : Int) = y % (m : Int) + 1 := by
        rw [hstep]
        exact Int.emod_eq_of_lt (show 0 ≤ y % (m : Int) + 1 by omega) hr_lt_m1
      simp only [hdvd, ↓reduceIte, Int.natCast_zero, Int.mul_zero]
      rw [hr1_eq, hy0]
      omega

/-- Discrepancy bound for `multCount`: `|m * multCount x L m - L| ≤ m`. -/
theorem multCount_abs_diff_le (x : Int) (L m : Nat) (hm : 0 < m) :
    ((m : Int) * (multCount x L m : Int) - (L : Int)).natAbs ≤ m := by
  have hmI : (0 : Int) < (m : Int) := by omega
  have heq := multCount_exact x m hm L
  have h1 : 0 ≤ (x - 1) % (m : Int) := Int.emod_nonneg _ (by omega)
  have h2 : (x - 1) % (m : Int) < (m : Int) := Int.emod_lt_of_pos _ hmI
  have h3 : 0 ≤ (x + (L : Int) - 1) % (m : Int) := Int.emod_nonneg _ (by omega)
  have h4 : (x + (L : Int) - 1) % (m : Int) < (m : Int) := Int.emod_lt_of_pos _ hmI
  omega

/-- Number of `k ∈ [0, L)` such that `(m : Int) ∣ x + k` and `∀ p ∈ ps, ¬ ((p : Int) ∣ x + k)`. -/
def avoidCountMod (x : Int) : Nat → Nat → List Nat → Nat
  | 0, _, _ => 0
  | L + 1, m, ps =>
      avoidCountMod x L m ps +
        (if (m : Int) ∣ (x + (L : Int)) ∧ ∀ p ∈ ps, ¬ ((p : Int) ∣ (x + (L : Int)))
         then 1 else 0)

/-- Number of `k ∈ [0, L)` such that `∀ p ∈ ps, ¬ ((p : Int) ∣ x + k)`. -/
def avoidCount (x : Int) (L : Nat) (ps : List Nat) : Nat :=
  avoidCountMod x L 1 ps

@[simp]
theorem avoidCountMod_nil (x : Int) (L m : Nat) :
    avoidCountMod x L m [] = multCount x L m := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp [avoidCountMod, multCount, ih]

/-- Helper: for `n : Nat` and `y : Int`, `(n : Int) ∣ y ↔ n ∣ y.natAbs`. -/
theorem natCast_dvd_int_iff (n : Nat) (y : Int) : (n : Int) ∣ y ↔ n ∣ y.natAbs := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    have := congrArg Int.natAbs hk
    rw [Int.natAbs_mul, Int.natAbs_natCast] at this
    exact this
  · rintro ⟨k, hk⟩
    by_cases hy : 0 ≤ y
    · refine ⟨(k : Int), ?_⟩
      have habs : (y.natAbs : Int) = y := Int.natAbs_of_nonneg hy
      rw [← habs, hk, Int.natCast_mul]
    · refine ⟨-(k : Int), ?_⟩
      have habs : (y.natAbs : Int) = -y := Int.ofNat_natAbs_of_nonpos (by omega)
      have : (n : Int) * (k : Int) = -y := by rw [← habs, hk, Int.natCast_mul]
      rw [Int.mul_neg]; omega

/-- For `p` coprime to `m`, `(m : Int) ∣ y ∧ (p : Int) ∣ y ↔ ((m * p : Nat) : Int) ∣ y`. -/
theorem dvd_and_dvd_iff_mul_dvd {m p : Nat} (hcop : Nat.Coprime m p) (y : Int) :
    ((m : Int) ∣ y ∧ (p : Int) ∣ y) ↔ ((m * p : Nat) : Int) ∣ y := by
  constructor
  · rintro ⟨hm, hp⟩
    have hmn : m ∣ y.natAbs := (natCast_dvd_int_iff m y).mp hm
    have hpn : p ∣ y.natAbs := (natCast_dvd_int_iff p y).mp hp
    have hmp : m * p ∣ y.natAbs := hcop.mul_dvd_of_dvd_of_dvd hmn hpn
    exact (natCast_dvd_int_iff (m * p) y).mpr hmp
  · intro hmp
    have hmul : ((m * p : Nat) : Int) = (m : Int) * (p : Int) := Int.natCast_mul m p
    constructor
    · exact Int.dvd_trans ⟨(p : Int), hmul⟩ hmp
    · exact Int.dvd_trans ⟨(m : Int), by rw [hmul, Int.mul_comm]⟩ hmp

/-- Inclusion-exclusion recurrence:
`avoidCountMod x L m (p :: ps) + avoidCountMod x L (m * p) ps = avoidCountMod x L m ps`. -/
theorem avoidCountMod_cons (x : Int) (L m p : Nat) (ps : List Nat) (hcop : Nat.Coprime m p) :
    avoidCountMod x L m (p :: ps) + avoidCountMod x L (m * p) ps = avoidCountMod x L m ps := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [avoidCountMod, List.mem_cons, forall_eq_or_imp]
    let y : Int := x + (L : Int)
    have hmp := dvd_and_dvd_iff_mul_dvd hcop y
    change (avoidCountMod x L m (p :: ps) +
        if (m : Int) ∣ y ∧ ¬(p : Int) ∣ y ∧ ∀ q ∈ ps, ¬(q : Int) ∣ y then 1 else 0) +
      (avoidCountMod x L (m * p) ps +
        if ((m * p : Nat) : Int) ∣ y ∧ ∀ q ∈ ps, ¬(q : Int) ∣ y then 1 else 0) =
      avoidCountMod x L m ps +
        if (m : Int) ∣ y ∧ ∀ q ∈ ps, ¬(q : Int) ∣ y then 1 else 0
    by_cases hm : (m : Int) ∣ y
    · by_cases hp : (p : Int) ∣ y
      · have hmp' : ((m * p : Nat) : Int) ∣ y := hmp.mp ⟨hm, hp⟩
        by_cases hps : ∀ q ∈ ps, ¬ ((q : Int) ∣ y)
        · have h1 : ¬ (¬ (p : Int) ∣ y ∧ ∀ q ∈ ps, ¬ (q : Int) ∣ y) := fun h => h.1 hp
          simp only [hm, h1, and_false, ↓reduceIte, hmp', true_and]
          omega
        · simp only [hm, hps, and_false, ↓reduceIte]
          omega
      · have hmp' : ¬ ((m * p : Nat) : Int) ∣ y := fun h => hp (hmp.mpr h).2
        by_cases hps : ∀ q ∈ ps, ¬ ((q : Int) ∣ y)
        · simp only [hm, hp, not_false_eq_true, ↓reduceIte, hmp', false_and, true_and]
          omega
        · simp only [hm, hp, not_false_eq_true, hps, and_false, ↓reduceIte, hmp']
          omega
    · have hmp' : ¬ ((m * p : Nat) : Int) ∣ y := fun h => hm (hmp.mpr h).1
      simp only [hm, hmp', false_and, ↓reduceIte]
      omega

/-- Product of moduli `∏_{p ∈ ps} p`. -/
def prodDen : List Nat → Nat
  | [] => 1
  | p :: ps => p * prodDen ps

/-- Totient-like numerator `∏_{p ∈ ps} (p - 1)`. -/
def phiNum : List Nat → Nat
  | [] => 1
  | p :: ps => (p - 1) * phiNum ps

theorem prodDen_pos {ps : List Nat} (hpos : ∀ p ∈ ps, 0 < p) : 0 < prodDen ps := by
  induction ps with
  | nil => simp [prodDen]
  | cons p ps ih =>
    simp only [prodDen]
    exact Nat.mul_pos (hpos p (by simp)) (ih fun q hq => hpos q (by simp [hq]))

/-- For `p ≥ 2` in every entry, `prodDen ps ≤ 2^ps.length * phiNum ps`. -/
theorem prodDen_le_two_pow_mul_phiNum (ps : List Nat) (hge2 : ∀ p ∈ ps, 2 ≤ p) :
    prodDen ps ≤ 2 ^ ps.length * phiNum ps := by
  induction ps with
  | nil => simp [prodDen, phiNum]
  | cons p ps ih =>
    simp only [prodDen, phiNum, List.length_cons, Nat.pow_succ]
    have hp2 : 2 ≤ p := hge2 p (by simp)
    have hps := ih (fun q hq => hge2 q (by simp [hq]))
    calc p * prodDen ps
        ≤ (2 * (p - 1)) * (2 ^ ps.length * phiNum ps) :=
          Nat.mul_le_mul (by omega) hps
      _ = (2 ^ ps.length * 2) * ((p - 1) * phiNum ps) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- Pairwise coprimality of a list of natural numbers. -/
def PairwiseCoprime : List Nat → Prop
  | [] => True
  | p :: ps => (∀ q ∈ ps, Nat.Coprime p q) ∧ PairwiseCoprime ps

/-- Core inclusion-exclusion discrepancy bound (pure integer arithmetic, no reals):
for any `m ≥ 1` coprime to every element of a pairwise-coprime list `ps` of integers `≥ 2`,
`|m * P * avoidCountMod x L m ps - L * Φ| ≤ 2^s * (m * P)`. -/
theorem avoidCountMod_abs_diff_le (x : Int) (L : Nat) :
    ∀ (ps : List Nat) (m : Nat),
      0 < m →
      (∀ p ∈ ps, 2 ≤ p) →
      (∀ p ∈ ps, Nat.Coprime m p) →
      PairwiseCoprime ps →
      (((m * prodDen ps : Nat) : Int) * (avoidCountMod x L m ps : Int) -
        (L : Int) * (phiNum ps : Int)).natAbs ≤
        2 ^ ps.length * (m * prodDen ps) := by
  intro ps
  induction ps with
  | nil =>
    intro m hm _ _ _
    simp only [prodDen, phiNum, avoidCountMod_nil, List.length_nil, Nat.pow_zero,
               Nat.mul_one, Nat.one_mul, Int.natCast_one, Int.mul_one]
    exact multCount_abs_diff_le x L m hm
  | cons p ps ih =>
    intro m hm hge2 hcop_m hpw
    have hp2 : 2 ≤ p := hge2 p (by simp)
    have hps2 : ∀ q ∈ ps, 2 ≤ q := fun q hq => hge2 q (by simp [hq])
    have hcop_mp : Nat.Coprime m p := hcop_m p (by simp)
    have hcop_mps : ∀ q ∈ ps, Nat.Coprime m q := fun q hq => hcop_m q (by simp [hq])
    have hcop_pps : ∀ q ∈ ps, Nat.Coprime p q := hpw.1
    have hcop_m_p_ps : ∀ q ∈ ps, Nat.Coprime (m * p) q :=
      fun q hq => Nat.Coprime.mul_left (hcop_mps q hq) (hcop_pps q hq)
    have hih1 := ih m hm hps2 hcop_mps hpw.2
    have hih2 := ih (m * p) (Nat.mul_pos hm (by omega)) hps2 hcop_m_p_ps hpw.2
    have hrec := avoidCountMod_cons x L m p ps hcop_mp
    let P : Nat := prodDen ps
    let Φ : Nat := phiNum ps
    let A : Int := (avoidCountMod x L m (p :: ps) : Int)
    let B : Int := (avoidCountMod x L m ps : Int)
    let C : Int := (avoidCountMod x L (m * p) ps : Int)
    have hABC : A + C = B := by
      have := congrArg (fun n : Nat => (n : Int)) hrec
      rw [Int.natCast_add] at this
      exact this
    have hA : A = B - C := by omega
    have hident :
        ((m * (p * P) : Nat) : Int) * A - (L : Int) * (((p - 1) * Φ : Nat) : Int) =
          (p : Int) * (((m * P : Nat) : Int) * B - (L : Int) * (Φ : Int)) -
          (((m * p * P : Nat) : Int) * C - (L : Int) * (Φ : Int)) := by
      rw [hA]
      have hp1 : (((p - 1) : Nat) : Int) = (p : Int) - 1 := by omega
      rw [Int.natCast_mul m (p * P), Int.natCast_mul p P,
          Int.natCast_mul (p - 1) Φ, hp1,
          Int.natCast_mul m P, Int.natCast_mul (m * p) P, Int.natCast_mul m p]
      have h1 : (m : Int) * ((p : Int) * (P : Int)) * (B - C) =
          (p : Int) * ((m : Int) * (P : Int) * B) - (m : Int) * (p : Int) * (P : Int) * C := by
        rw [Int.mul_sub]
        have hl : (m : Int) * ((p : Int) * (P : Int)) * B = (p : Int) * ((m : Int) * (P : Int) * B) := by
          simp only [Int.mul_left_comm, Int.mul_comm]
        have hr : (m : Int) * ((p : Int) * (P : Int)) * C = (m : Int) * (p : Int) * (P : Int) * C := by
          simp only [Int.mul_assoc]
        rw [hl, hr]
      have h2 : (L : Int) * (((p : Int) - 1) * (Φ : Int)) =
          (p : Int) * ((L : Int) * (Φ : Int)) - (L : Int) * (Φ : Int) := by
        rw [Int.sub_mul, Int.one_mul, Int.mul_sub]
        have : (L : Int) * ((p : Int) * (Φ : Int)) = (p : Int) * ((L : Int) * (Φ : Int)) := by
          simp only [Int.mul_left_comm]
        rw [this]
      rw [h1, h2]
      rw [Int.mul_sub]
      omega
    simp only [prodDen, phiNum, List.length_cons, Nat.pow_succ]
    change (((m * (p * P) : Nat) : Int) * A - (L : Int) * (((p - 1) * Φ : Nat) : Int)).natAbs ≤
      2 ^ ps.length * 2 * (m * (p * P))
    rw [hident]
    have htri := Int.natAbs_sub_le
      ((p : Int) * (((m * P : Nat) : Int) * B - (L : Int) * (Φ : Int)))
      (((m * p * P : Nat) : Int) * C - (L : Int) * (Φ : Int))
    have hterm1 : ((p : Int) * (((m * P : Nat) : Int) * B - (L : Int) * (Φ : Int))).natAbs ≤
        2 ^ ps.length * (m * (p * P)) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      calc p * (((m * P : Nat) : Int) * B - (L : Int) * (Φ : Int)).natAbs
          ≤ p * (2 ^ ps.length * (m * P)) := Nat.mul_le_mul_left p hih1
        _ = 2 ^ ps.length * (m * (p * P)) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hterm2 : (((m * p * P : Nat) : Int) * C - (L : Int) * (Φ : Int)).natAbs ≤
        2 ^ ps.length * (m * (p * P)) := by
      calc (((m * p * P : Nat) : Int) * C - (L : Int) * (Φ : Int)).natAbs
          ≤ 2 ^ ps.length * (m * p * P) := hih2
        _ = 2 ^ ps.length * (m * (p * P)) := by rw [Nat.mul_assoc m p P]
    calc ((p : Int) * (((m * P : Nat) : Int) * B - (L : Int) * (Φ : Int)) -
            (((m * p * P : Nat) : Int) * C - (L : Int) * (Φ : Int))).natAbs
        ≤ ((p : Int) * (((m * P : Nat) : Int) * B - (L : Int) * (Φ : Int))).natAbs +
          (((m * p * P : Nat) : Int) * C - (L : Int) * (Φ : Int)).natAbs := htri
      _ ≤ 2 ^ ps.length * (m * (p * P)) + 2 ^ ps.length * (m * (p * P)) :=
          Nat.add_le_add hterm1 hterm2
      _ = 2 ^ ps.length * 2 * (m * (p * P)) := by
          rw [Nat.mul_two (2 ^ ps.length), Nat.add_mul]

/-- Explicit integer lower bound on `avoidCount`:
`(∏ p) * avoidCount x L ps ≥ L * ∏ (p - 1) - 2^s * (∏ p)`. -/
theorem avoidCount_lower_bound (x : Int) (L : Nat) (ps : List Nat)
    (hge2 : ∀ p ∈ ps, 2 ≤ p) (hpw : PairwiseCoprime ps) :
    (L : Int) * (phiNum ps : Int) - (2 ^ ps.length : Int) * (prodDen ps : Int) ≤
      (prodDen ps : Int) * (avoidCount x L ps : Int) := by
  have h := avoidCountMod_abs_diff_le x L ps 1 (by omega) hge2
    (fun p _ => Nat.coprime_one_left p) hpw
  simp only [Nat.one_mul, avoidCount] at h ⊢
  have hpow : ((2 ^ ps.length * prodDen ps : Nat) : Int) =
      (2 ^ ps.length : Int) * (prodDen ps : Int) := by
    rw [Int.natCast_mul, Int.natCast_pow]; rfl
  omega

/-- If `ps` is a pairwise-coprime list of `s` integers `≥ 2` and `L > 4^s`,
then `avoidCount x L ps > 0`. -/
theorem avoidCount_pos_of_gt_four_pow (x : Int) (L : Nat) (ps : List Nat)
    (hge2 : ∀ p ∈ ps, 2 ≤ p) (hpw : PairwiseCoprime ps) (hL : 4 ^ ps.length < L) :
    0 < avoidCount x L ps := by
  have hlb := avoidCount_lower_bound x L ps hge2 hpw
  have hphi := prodDen_le_two_pow_mul_phiNum ps hge2
  have hPpos : 0 < prodDen ps := prodDen_pos (fun p hp => by have := hge2 p hp; omega)
  have h2pow_pos : (0 : Int) < (2 ^ ps.length : Int) := by
    have : 0 < 2 ^ ps.length := Nat.pow_pos (by omega)
    exact_mod_cast this
  have h4eq : 2 ^ ps.length * 2 ^ ps.length = 4 ^ ps.length := by
    rw [← Nat.mul_pow]
  have hphi_int : (prodDen ps : Int) ≤ (2 ^ ps.length : Int) * (phiNum ps : Int) := by
    exact_mod_cast hphi
  have hP_pos_int : (0 : Int) < (prodDen ps : Int) := by exact_mod_cast hPpos
  have hL_int : ((4 ^ ps.length : Nat) : Int) < (L : Int) := by exact_mod_cast hL
  have h1 : (L : Int) * (prodDen ps : Int) ≤
      (L : Int) * ((2 ^ ps.length : Int) * (phiNum ps : Int)) :=
    Int.mul_le_mul_of_nonneg_left hphi_int (by omega)
  have h2 : ((4 ^ ps.length : Nat) : Int) * (prodDen ps : Int) =
      (2 ^ ps.length : Int) * ((2 ^ ps.length : Int) * (prodDen ps : Int)) := by
    rw [← Int.mul_assoc]
    have : (2 ^ ps.length : Int) * (2 ^ ps.length : Int) = ((4 ^ ps.length : Nat) : Int) := by
      exact_mod_cast h4eq
    rw [this]
  have h3 : (2 ^ ps.length : Int) *
      ((L : Int) * (phiNum ps : Int) - (2 ^ ps.length : Int) * (prodDen ps : Int)) ≤
      (2 ^ ps.length : Int) * ((prodDen ps : Int) * (avoidCount x L ps : Int)) :=
    Int.mul_le_mul_of_nonneg_left hlb (by omega)
  have h4 : (L : Int) * (prodDen ps : Int) - ((4 ^ ps.length : Nat) : Int) * (prodDen ps : Int) ≤
      (2 ^ ps.length : Int) * ((prodDen ps : Int) * (avoidCount x L ps : Int)) := by
    have hLmul : (2 ^ ps.length : Int) * ((L : Int) * (phiNum ps : Int)) =
        (L : Int) * ((2 ^ ps.length : Int) * (phiNum ps : Int)) := by
      simp only [Int.mul_assoc, Int.mul_comm]
    rw [Int.mul_sub, hLmul, ← h2] at h3
    omega
  have hpos_lhs : (0 : Int) <
      (L : Int) * (prodDen ps : Int) - ((4 ^ ps.length : Nat) : Int) * (prodDen ps : Int) := by
    have : ((L : Int) - ((4 ^ ps.length : Nat) : Int)) * (prodDen ps : Int) =
        (L : Int) * (prodDen ps : Int) - ((4 ^ ps.length : Nat) : Int) * (prodDen ps : Int) :=
      Int.sub_mul _ _ _
    rw [← this]
    exact Int.mul_pos (by omega) hP_pos_int
  have hpos_rhs : (0 : Int) <
      (2 ^ ps.length : Int) * ((prodDen ps : Int) * (avoidCount x L ps : Int)) :=
    Int.lt_of_lt_of_le hpos_lhs h4
  apply Classical.byContradiction
  intro hzero
  have h0 : avoidCount x L ps = 0 := by omega
  rw [h0] at hpos_rhs
  simp at hpos_rhs

/-- If `0 < avoidCountMod x L m ps`, there exists `k < L` satisfying the divisibility
and avoidance conditions. -/
theorem exists_of_avoidCountMod_pos (x : Int) (L m : Nat) (ps : List Nat)
    (h : 0 < avoidCountMod x L m ps) :
    ∃ k : Nat, k < L ∧ (m : Int) ∣ (x + (k : Int)) ∧
      ∀ p ∈ ps, ¬ ((p : Int) ∣ (x + (k : Int))) := by
  induction L with
  | zero => simp [avoidCountMod] at h
  | succ L ih =>
    simp only [avoidCountMod] at h
    by_cases hlast : (m : Int) ∣ (x + (L : Int)) ∧ ∀ p ∈ ps, ¬ ((p : Int) ∣ (x + (L : Int)))
    · exact ⟨L, by omega, hlast.1, hlast.2⟩
    · simp only [hlast, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨k, hk, h1, h2⟩ := ih h
      exact ⟨k, by omega, h1, h2⟩

/-- A duplicate-free list of primes is pairwise coprime. -/
theorem pairwiseCoprime_of_primes {ps : List Nat}
    (hprimes : ∀ p ∈ ps, IsPrime p) (hnodup : ps.Nodup) :
    PairwiseCoprime ps := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    simp only [List.nodup_cons] at hnodup
    refine ⟨?_, ih (fun q hq => hprimes q (by simp [hq])) hnodup.2⟩
    intro q hq
    exact prime_coprime_of_ne (hprimes p (by simp)) (hprimes q (by simp [hq]))
      (fun heq => hnodup.1 (heq ▸ hq))

/-- In any run of `L > 4^s` consecutive integers avoiding `s` distinct primes,
there exists an element divisible by none of them. -/
theorem exists_avoiding_primes (x : Int) (L : Nat) (ps : List Nat)
    (hprimes : ∀ p ∈ ps, IsPrime p) (hnodup : ps.Nodup) (hL : 4 ^ ps.length < L) :
    ∃ t : Int, x ≤ t ∧ t < x + (L : Int) ∧ ∀ p ∈ ps, ¬ ((p : Int) ∣ t) := by
  have hge2 : ∀ p ∈ ps, 2 ≤ p := fun p hp => (hprimes p hp).1
  have hpw : PairwiseCoprime ps := pairwiseCoprime_of_primes hprimes hnodup
  have hpos := avoidCount_pos_of_gt_four_pow x L ps hge2 hpw hL
  obtain ⟨k, hk, _, havoid⟩ := exists_of_avoidCountMod_pos x L 1 ps hpos
  exact ⟨x + (k : Int), by omega, by omega, havoid⟩

/-! ## Arbitrary-block private-root theorem -/

/-- A competing affine block has slope `b` and intercept interval `[y, Y]`. -/
structure Block where
  b : Int
  y : Int
  Y : Int

/-- Arbitrary-block private-root theorem:
Given maximal slope `a > 0`, a block `[x, X]` of length `L = (X - x + 1).toNat`,
a finite list of competing blocks with positive slopes `b ≤ a` (equal-slope blocks
disjoint from `[x, X]`), and a duplicate-free list `ps` of distinct primes such that
every strictly smaller slope block has a prime `p ∈ ps` dividing `a / gcd(a, b)`,
if `L > 4 ^ ps.length` then `[x, X]` contains a private root avoiding every block. -/
theorem arbitrary_blocks_private_root
    {a x X : Int} (ha : 0 < a) (hxX : x ≤ X)
    (blocks : List Block)
    (hslopes : ∀ B ∈ blocks, 0 < B.b ∧ B.b ≤ a)
    (hdisj : ∀ B ∈ blocks, B.b = a → ∀ t, x ≤ t → t ≤ X → ¬ (B.y ≤ t ∧ t ≤ B.Y))
    (ps : List Nat)
    (hprimes : ∀ p ∈ ps, IsPrime p)
    (hnodup : ps.Nodup)
    (hcover : ∀ B ∈ blocks, B.b < a →
      ∃ p ∈ ps, p ∣ (a.natAbs / Nat.gcd a.natAbs B.b.natAbs))
    (hL : 4 ^ ps.length < (X - x + 1).toNat) :
    ∃ t : Int, x ≤ t ∧ t ≤ X ∧
      ∀ B ∈ blocks, ∀ u : Int, B.y ≤ u → u ≤ B.Y → a * u ≠ B.b * t := by
  let L : Nat := (X - x + 1).toNat
  obtain ⟨t, ht1, ht2, havoid⟩ := exists_avoiding_primes x L ps hprimes hnodup hL
  have htX : t ≤ X := by omega
  refine ⟨t, ht1, htX, ?_⟩
  intro B hB u huy huY heq
  have ⟨hbpos, hble⟩ := hslopes B hB
  by_cases hbeq : B.b = a
  · rw [hbeq] at heq
    have hzero : a * (u - t) = 0 := by
      rw [Int.mul_sub, heq, Int.sub_self]
    have hut : u = t := by
      rcases Int.mul_eq_zero.mp hzero with h1 | h2 <;> omega
    exact hdisj B hB hbeq t ht1 htX ⟨by simpa [hut] using huy, by simpa [hut] using huY⟩
  · have hblt : B.b < a := by omega
    have ⟨_, hdvd_red⟩ := hits_imp_dvd_reduced hbpos hblt ⟨u, heq⟩
    obtain ⟨p, hp_mem, hp_dvd⟩ := hcover B hB hblt
    have hp_dvd_int : (p : Int) ∣ ((a.natAbs / Nat.gcd a.natAbs B.b.natAbs : Nat) : Int) :=
      Int.natCast_dvd_natCast.mpr hp_dvd
    have hp_dvd_t : (p : Int) ∣ t := Int.dvd_trans hp_dvd_int hdvd_red
    exact havoid p hp_mem hp_dvd_t

/-- One prime per smaller slope suffices. A prime already selected for
another block can be reused without increasing the size of the cover. -/
private theorem prime_cover {a : Int} (blocks : List Block)
    (positive : ∀ B ∈ blocks, 0 < B.b) :
    ∃ ps : List Nat, ps.length ≤ blocks.length ∧ (∀ p ∈ ps, IsPrime p) ∧
      ps.Nodup ∧ ∀ B ∈ blocks, B.b < a →
        ∃ p ∈ ps, p ∣ (a.natAbs / Nat.gcd a.natAbs B.b.natAbs) := by
  induction blocks with
  | nil => exact ⟨[], by simp⟩
  | cons B bs ih =>
    obtain ⟨ps, size, primes, nd, cover⟩ := ih
      (fun C h => positive C (List.mem_cons_of_mem _ h))
    by_cases lt : B.b < a
    · have hb := positive B (by simp)
      have large := (hits_imp_dvd_reduced hb lt (t := 0) ⟨0, by simp⟩).1
      obtain ⟨p, hp, hd⟩ := exists_prime_dvd large
      by_cases mem : p ∈ ps
      · refine ⟨ps, by simp only [List.length_cons]; omega, primes, nd, ?_⟩
        intro C hC hc
        rcases List.mem_cons.mp hC with rfl | h
        · exact ⟨p, mem, hd⟩
        · exact cover C h hc
      · refine ⟨p :: ps, Nat.succ_le_succ size, ?_, List.nodup_cons.mpr ⟨mem, nd⟩, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | h
          · exact hp
          · exact primes q h
        · intro C hC hc
          rcases List.mem_cons.mp hC with rfl | h
          · exact ⟨p, by simp, hd⟩
          · obtain ⟨q, hq, hdiv⟩ := cover C h hc
            exact ⟨q, List.mem_cons_of_mem _ hq, hdiv⟩
    · refine ⟨ps, by simp only [List.length_cons]; omega, primes, nd, ?_⟩
      intro C hC hc
      rcases List.mem_cons.mp hC with rfl | h
      · exact False.elim (lt hc)
      · exact cover C h hc

/-- A uniform bound in the number of competing blocks alone.
The caller supplies neither a prime cover nor any factorization data. -/
theorem uniform_private_root
    {a x X : Int} (ha : 0 < a) (blocks : List Block)
    (hslopes : ∀ B ∈ blocks, 0 < B.b ∧ B.b ≤ a)
    (hdisj : ∀ B ∈ blocks, B.b = a → ∀ t, x ≤ t → t ≤ X → ¬ (B.y ≤ t ∧ t ≤ B.Y))
    (hL : 4 ^ blocks.length < (X - x + 1).toNat) :
    ∃ t : Int, x ≤ t ∧ t ≤ X ∧
      ∀ B ∈ blocks, ∀ u : Int, B.y ≤ u → u ≤ B.Y → a * u ≠ B.b * t := by
  obtain ⟨ps, size, primes, nd, cover⟩ :=
    prime_cover (a := a) blocks (fun B h => (hslopes B h).1)
  have len : 0 < (X - x + 1).toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hL
  exact arbitrary_blocks_private_root ha (by omega) blocks hslopes hdisj ps primes nd cover
    (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 4) size) hL)

#print axioms uniform_private_root
#print axioms exists_prime_dvd
#print axioms hits_imp_dvd_reduced
#print axioms avoidCount_lower_bound
#print axioms exists_avoiding_primes
#print axioms arbitrary_blocks_private_root

end ArbitraryAffine930
