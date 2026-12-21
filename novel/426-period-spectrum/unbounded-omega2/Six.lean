module

@[expose] public section

-- Lean 4.36.0, no dependencies beyond Init.
-- Unbounded number of maximal compatible families of integer tiles of size m = 6 (ω(6) = 2).
-- Specialization of Unbounded.lean to the factors 2 and 3.
namespace UnboundedSix

/-- Sylvester-like product of pairwise coprime moduli all congruent to 1 mod 6. -/
def Q : Nat → Nat
  | 0 => 1
  | n + 1 => Q n * (6 * Q n + 1)

/-- The first moduli are 7, 43 and 1807. -/
def q (n : Nat) : Nat := 6 * Q n + 1

theorem Q_succ (n : Nat) : Q (n + 1) = Q n * q n := rfl

theorem Q_pos : ∀ n : Nat, 0 < Q n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Q_pos n) (Nat.succ_pos _)

theorem q_ge (n : Nat) : 7 ≤ q n := by
  have h := Q_pos n
  unfold q
  omega

theorem Q_mod : ∀ n : Nat, Q n % 6 = 1
  | 0 => by decide
  | n + 1 => by
    have h := Q_mod n
    unfold Q
    rw [Nat.mul_mod, h]
    omega

theorem q_mod (n : Nat) : q n % 6 = 1 := by
  unfold q
  omega

theorem Q_dvd_mono {m k : Nat} (h : m ≤ k) : Q m ∣ Q k := by
  induction k with
  | zero =>
    have : m = 0 := by omega
    subst this
    exact Nat.dvd_refl _
  | succ k ih =>
    by_cases hm : m ≤ k
    · exact Nat.dvd_trans (ih hm) ⟨q k, rfl⟩
    · have : m = k + 1 := by omega
      subst this
      exact Nat.dvd_refl _

theorem q_dvd_Q {j k : Nat} (h : j < k) : q j ∣ Q k :=
  Nat.dvd_trans ⟨Q j, by rw [Q_succ, Nat.mul_comm]⟩ (Q_dvd_mono h)

theorem coprime_of_dvd_sub_one {a b : Nat} (h : a ∣ b) : Nat.Coprime a (6 * b + 1) := by
  rw [Nat.Coprime]
  have hd : Nat.gcd a (6 * b + 1) ∣ 1 := by
    have h1 : Nat.gcd a (6 * b + 1) ∣ a := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd a (6 * b + 1) ∣ 6 * b + 1 := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd a (6 * b + 1) ∣ 6 * b :=
      Nat.dvd_mul_left_of_dvd (Nat.dvd_trans h1 h) 6
    exact (Nat.dvd_add_right h3).mp h2
  exact Nat.eq_one_of_dvd_one hd

theorem q_coprime {i j : Nat} (h : i ≠ j) : Nat.Coprime (q i) (q j) := by
  rcases Nat.lt_or_gt_of_ne h with hij | hji
  · exact coprime_of_dvd_sub_one (q_dvd_Q hij)
  · exact (coprime_of_dvd_sub_one (q_dvd_Q hji)).symm

theorem q_coprime_6 (n : Nat) : Nat.Coprime (q n) 6 := by
  rw [Nat.Coprime]
  have hd : Nat.gcd (q n) 6 ∣ 1 := by
    have h1 : Nat.gcd (q n) 6 ∣ q n := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (q n) 6 ∣ 6 := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd (q n) 6 ∣ 6 * Q n := Nat.dvd_mul_right_of_dvd h2 (Q n)
    unfold q at h1
    exact (Nat.dvd_add_right h3).mp h1
  exact Nat.eq_one_of_dvd_one hd

theorem q_coprime_Q {j k : Nat} (h : j ≥ k) : Nat.Coprime (q j) (Q k) := by
  induction k with
  | zero => exact Nat.coprime_one_right _
  | succ k ih =>
    rw [Q_succ]
    exact Nat.Coprime.mul_right (ih (by omega)) (q_coprime (by omega))

theorem Q_div_q_mul {k j : Nat} (hj : j < k) : q j * (Q k / q j) = Q k :=
  Nat.mul_div_cancel' (q_dvd_Q hj)

theorem Q_div_q_pos {k j : Nat} (hj : j < k) : 0 < Q k / q j := by
  have hQ := Q_pos k
  have heq := Q_div_q_mul hj
  cases h : Q k / q j with
  | zero => rw [h, Nat.mul_zero] at heq; omega
  | succ m => exact Nat.succ_pos m

theorem q_dvd_Q_div_q {k j l : Nat} (hj : j < k) (hl : l < k) (hne : l ≠ j) :
    q l ∣ Q k / q j := by
  have h1 : q l ∣ Q k := q_dvd_Q hl
  rw [← Q_div_q_mul hj] at h1
  exact (q_coprime hne).dvd_of_dvd_mul_left h1

theorem q_not_dvd_Q_div_q {k j : Nat} (hj : j < k) : ¬ (q j ∣ Q k / q j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Q_succ]
    by_cases hjk : j = k
    · subst hjk
      have hq : 0 < q j := Nat.lt_of_lt_of_le (by decide) (q_ge j)
      rw [Nat.mul_div_cancel (Q j) hq]
      intro hd
      have hc : Nat.Coprime (q j) (Q j) := q_coprime_Q (Nat.le_refl j)
      have := Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_refl _) hd)
      have := q_ge j
      omega
    · have hj' : j < k := by omega
      have hdiv : Q k * q k / q j = (Q k / q j) * q k := by
        have := Q_div_q_mul hj'
        have hq : 0 < q j := Nat.lt_of_lt_of_le (by decide) (q_ge j)
        calc Q k * q k / q j
            = (q j * (Q k / q j)) * q k / q j := by rw [this]
          _ = q j * ((Q k / q j) * q k) / q j := by rw [Nat.mul_assoc]
          _ = (Q k / q j) * q k := Nat.mul_div_cancel_left _ hq
      rw [hdiv]
      intro hd
      have h1 : q j ∣ Q k / q j := (q_coprime hjk).dvd_of_dvd_mul_right hd
      exact ih hj' h1

/-- Bézout's identity for natural numbers, proved directly in core Lean. -/
theorem bezout : ∀ a b : Nat, ∃ x y : Int, (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Int) := by
  intro a b
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst hb
      exact ⟨1, 0, by simp⟩
    · have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      obtain ⟨x, y, hxy⟩ := ih (a % b) hlt b
      have hgcd : Nat.gcd b (a % b) = Nat.gcd a b := by
        rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd] at hxy
      refine ⟨y, x - y * ((a / b : Nat) : Int), ?_⟩
      have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
        exact_mod_cast (Nat.div_add_mod a b).symm
      rw [hdiv]
      calc ((b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int)) * y +
            (b : Int) * (x - y * ((a / b : Nat) : Int))
          = (b : Int) * x + ((a % b : Nat) : Int) * y := by
            rw [Int.add_mul, Int.mul_sub]
            have hcomm : (b : Int) * ((a / b : Nat) : Int) * y =
                (b : Int) * (y * ((a / b : Nat) : Int)) := by
              rw [Int.mul_assoc, Int.mul_comm ((a / b : Nat) : Int) y]
            rw [hcomm]
            omega
        _ = (Nat.gcd a b : Int) := hxy

/-- Chinese Remainder Theorem for two coprime natural moduli. -/
theorem crt_pair {m₁ m₂ : Nat} (h : Nat.Coprime m₁ m₂) (a b : Int) :
    ∃ r : Int, (m₁ : Int) ∣ r - a ∧ (m₂ : Int) ∣ r - b := by
  obtain ⟨x, y, hxy⟩ := bezout m₁ m₂
  rw [h.gcd_eq_one] at hxy
  refine ⟨a + (m₁ : Int) * x * (b - a), ?_, ?_⟩
  · refine ⟨x * (b - a), ?_⟩
    rw [Int.mul_assoc]
    omega
  · refine ⟨y * (a - b), ?_⟩
    have h1 : (m₁ : Int) * x = 1 - (m₂ : Int) * y := by omega
    calc a + (m₁ : Int) * x * (b - a) - b
        = (m₁ : Int) * x * (b - a) - (b - a) := by omega
      _ = (1 - (m₂ : Int) * y) * (b - a) - (b - a) := by rw [h1]
      _ = (m₂ : Int) * (y * (a - b)) := by
        simp [Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        omega

/-- Simultaneous CRT for any residue target function over the moduli q 0, ..., q (k - 1). -/
theorem crt_all (k : Nat) (a : Nat → Int) :
    ∃ r : Int, ∀ j : Nat, j < k → (q j : Int) ∣ r - a j := by
  induction k with
  | zero => exact ⟨0, fun _ h => by omega⟩
  | succ k ih =>
    obtain ⟨r₀, hr₀⟩ := ih
    have hc : Nat.Coprime (Q k) (q k) := (q_coprime_Q (Nat.le_refl k)).symm
    obtain ⟨r, h1, h2⟩ := crt_pair hc r₀ (a k)
    refine ⟨r, ?_⟩
    intro j hj
    by_cases hjk : j < k
    · have hqQ : (q j : Int) ∣ (Q k : Int) := Int.ofNat_dvd.mpr (q_dvd_Q hjk)
      have hr : (q j : Int) ∣ r - r₀ := Int.dvd_trans hqQ h1
      have := Int.dvd_add hr (hr₀ j hjk)
      simpa [show r - r₀ + (r₀ - a j) = r - a j by omega] using this
    · have : j = k := by omega
      subst this
      exact h2

/-- If q j ∣ t for all j < k, then Q k ∣ t. -/
theorem Q_dvd_of_forall_q_dvd (k : Nat) (t : Int) :
    (∀ j : Nat, j < k → (q j : Int) ∣ t) → (Q k : Int) ∣ t := by
  induction k with
  | zero =>
    intro _
    exact ⟨t, by simp [Q]⟩
  | succ k ih =>
    intro h
    have h1 : (Q k : Int) ∣ t := ih (fun j hj => h j (by omega))
    have h2 : (q k : Int) ∣ t := h k (by omega)
    have hc : Nat.Coprime (Q k) (q k) := (q_coprime_Q (Nat.le_refl k)).symm
    have hnat : Q k * q k ∣ t.natAbs :=
      hc.mul_dvd_of_dvd_of_dvd (Int.ofNat_dvd_left.mp h1) (Int.ofNat_dvd_left.mp h2)
    rw [Q_succ]
    exact Int.ofNat_dvd_left.mpr hnat

/-- Avoidance lemma: for any modulus m ≥ 3 and any shift t, one of {1, 2} avoids 0 and -t mod m. -/
theorem exists_avoid (m : Nat) (hm : 3 ≤ m) (t : Int) :
    ∃ a : Int, ¬ ((m : Int) ∣ a) ∧ ¬ ((m : Int) ∣ a + t) := by
  have h1 : ¬ ((m : Int) ∣ 1) := fun ⟨c, hc⟩ => by
    have : m ∣ 1 := Int.ofNat_dvd_left.mp ⟨c, hc⟩
    have := Nat.eq_one_of_dvd_one this
    omega
  have h2 : ¬ ((m : Int) ∣ 2) := fun ⟨c, hc⟩ => by
    have : m ∣ 2 := Int.ofNat_dvd_left.mp ⟨c, hc⟩
    have := Nat.le_of_dvd (by decide) this
    omega
  by_cases c1 : (m : Int) ∣ 1 + t
  · by_cases c2 : (m : Int) ∣ 2 + t
    · exfalso
      have hsub : (m : Int) ∣ (2 + t) - (1 + t) := Int.dvd_sub c2 c1
      have heq : (2 + t) - (1 + t) = 1 := by omega
      rw [heq] at hsub
      exact h1 hsub
    · exact ⟨2, h2, c2⟩
  · exact ⟨1, h1, c1⟩

/-! ### Tile family definitions (size m = 6, period P k = 6 * Q k) -/

def P (k : Nat) : Int := 6 * (Q k : Int)
def shiftVal (k j : Nat) : Int := 6 * ((Q k / q j : Nat) : Int)

abbrev I (k : Nat) := Fin k × Bool
def u (a : Bool) : Int := if a then 3 else 2
def shift (k j : Nat) (a : Bool) (i : Int) : Int :=
  if u a ∣ i then shiftVal k j else 0
def point (k : Nat) (p : I k) (i : Int) : Int :=
  (Q k : Int) * i + shift k p.1.val p.2 i
def inside (i : Int) : Prop := 0 ≤ i ∧ i < 6
def Tile (k : Nat) (p : I k) (x : Int) : Prop :=
  ∃ i, inside i ∧ x = point k p i

def Tiles (A C : Int → Prop) : Prop :=
  ∀ t, ∃ x, (A x ∧ C (t - x)) ∧ ∀ y, A y → C (t - y) → y = x
def Least (p : Int) (C : Int → Prop) : Prop :=
  ∀ t : Int, (∀ x, C (x + t) ↔ C x) ↔ p ∣ t
def Works (k : Nat) (S : I k → Prop) : Prop :=
  ∃ C, Least (P k) C ∧ ∀ p, S p → Tiles (Tile k p) C

theorem P_pos (k : Nat) : 0 < P k := by
  have h := Q_pos k
  unfold P
  omega

theorem shiftVal_pos {k j : Nat} (hj : j < k) : 0 < shiftVal k j := by
  have h := Q_div_q_pos hj
  unfold shiftVal
  omega

theorem shiftVal_lt_P {k j : Nat} (hj : j < k) : shiftVal k j < P k := by
  have hQ := Q_div_q_mul hj
  have hpos := Q_div_q_pos hj
  have hq := q_ge j
  unfold shiftVal P
  have : Q k / q j < Q k := by
    calc Q k / q j = 1 * (Q k / q j) := by omega
      _ < q j * (Q k / q j) := Nat.mul_lt_mul_of_pos_right (by omega) hpos
      _ = Q k := hQ
  omega

theorem shiftVal_mul_q {k j : Nat} (hj : j < k) : (q j : Int) * shiftVal k j = P k := by
  have h := Q_div_q_mul hj
  unfold shiftVal P
  calc (q j : Int) * (6 * ((Q k / q j : Nat) : Int))
      = 6 * ((q j * (Q k / q j) : Nat) : Int) := by
        simp [Int.mul_left_comm, Int.natCast_mul]
    _ = 6 * (Q k : Int) := by rw [h]

theorem shiftVal_dvd_6 (k j : Nat) : (6 : Int) ∣ shiftVal k j :=
  ⟨((Q k / q j : Nat) : Int), rfl⟩

theorem q_not_dvd_shiftVal {k j : Nat} (hj : j < k) : ¬ ((q j : Int) ∣ shiftVal k j) := by
  intro hd
  have h1 : q j ∣ 6 * (Q k / q j) := Int.ofNat_dvd.mp hd
  have h2 : q j ∣ Q k / q j := (q_coprime_6 j).dvd_of_dvd_mul_left h1
  exact q_not_dvd_Q_div_q hj h2

theorem q_dvd_shiftVal_other {k j l : Nat} (hj : j < k) (hl : l < k) (hne : l ≠ j) :
    (q l : Int) ∣ shiftVal k j :=
  Int.dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (q_dvd_Q_div_q hj hl hne))

theorem residue (k : Nat) (p : I k) (i : Int) : 6 ∣ point k p i - i := by
  have hm : (6 : Int) ∣ (Q k : Int) - 1 := by
    have h := Q_mod k
    omega
  have hs : (6 : Int) ∣ shift k p.1.val p.2 i := by
    unfold shift
    split
    · exact shiftVal_dvd_6 k p.1.val
    · exact ⟨0, by omega⟩
  have hq : (6 : Int) ∣ ((Q k : Int) - 1) * i := Int.dvd_mul_of_dvd_left hm
  have := Int.dvd_add hq hs
  simpa [point, Int.sub_mul, show (Q k : Int) * i - i + shift k p.1.val p.2 i =
    (Q k : Int) * i + shift k p.1.val p.2 i - i by omega] using this

theorem size (k : Nat) (p : I k) :
    ∃ f : Fin 6 → Int, (∀ i j, f i = f j → i = j) ∧
      ∀ x, Tile k p x ↔ ∃ i, x = f i := by
  refine ⟨fun i => point k p i.val, ?_, ?_⟩
  · intro i j h
    change point k p i.val = point k p j.val at h
    have hi := residue k p i.val
    have hj := residue k p j.val
    apply Fin.ext
    omega
  · intro x
    constructor
    · rintro ⟨i, ⟨lo, hi⟩, rfl⟩
      exact ⟨⟨i.toNat, by omega⟩, by simp [Int.toNat_of_nonneg lo]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, ⟨by omega, by omega⟩, rfl⟩

theorem distinct (k : Nat) {p p' : I k}
    (h : ∀ x, Tile k p x ↔ Tile k p' x) : p = p' := by
  have hj : p.1 = p'.1 :=
    Classical.byContradiction fun hne => by
      have hval : p.1.val ≠ p'.1.val := fun e => hne (Fin.ext e)
      have hmem : Tile k p (shiftVal k p.1.val) := by
        refine ⟨0, ⟨by omega, by omega⟩, ?_⟩
        simp [point, shift, u]
      obtain ⟨i, _, hi⟩ := (h _).mp hmem
      have hdiv : (q p.1.val : Int) ∣ point k p' i := by
        unfold point shift
        have hQ : (q p.1.val : Int) ∣ (Q k : Int) := Int.ofNat_dvd.mpr (q_dvd_Q p.1.isLt)
        have h1 : (q p.1.val : Int) ∣ (Q k : Int) * i := Int.dvd_mul_of_dvd_left hQ
        have h2 : (q p.1.val : Int) ∣ (if u p'.2 ∣ i then shiftVal k p'.1.val else 0) := by
          split
          · exact q_dvd_shiftVal_other p'.1.isLt p.1.isLt hval
          · exact ⟨0, by omega⟩
        exact Int.dvd_add h1 h2
      rw [← hi] at hdiv
      exact q_not_dvd_shiftVal p.1.isLt hdiv
  cases p with
  | mk j a =>
    cases p' with
    | mk j' b =>
      simp only at hj
      subst hj
      congr 1
      have aux : ¬ (∀ z, Tile k (j, false) z ↔ Tile k (j, true) z) := by
        intro heq
        have hmem : Tile k (j, false) (point k (j, false) 2) :=
          ⟨2, ⟨by omega, by omega⟩, rfl⟩
        obtain ⟨i, hi, he⟩ := (heq _).mp hmem
        have r1 := residue k (j, false) 2
        have r2 := residue k (j, true) i
        have hi2 : i = 2 := by
          unfold inside at hi
          omega
        subst hi2
        unfold point shift u at he
        simp at he
        have hs := shiftVal_pos j.isLt
        omega
      cases a <;> cases b
      · rfl
      · exact absurd h aux
      · exact absurd (fun z => (h z).symm) aux
      · rfl

/-! ### Explicit complements and decoding -/

def graph (f : Int → Int) (x : Int) : Prop := 6 ∣ x - f x

private theorem decode (k j : Nat) (hj : j < k) (a : Bool) (f : Int → Int)
    (per : ∀ x y, (Q k : Int) ∣ x - y → f x = f y)
    (inv : ∀ t i, u a ∣ f (t - shift k j a i) - f t) :
    Tiles (Tile k (⟨j, hj⟩, a)) (graph f) := by
  intro t
  let b := shift k j a (t - f t)
  let r := (t - f (t - b)) % 6
  have key (i : Int) (hi : inside i) : graph f (t - point k (⟨j, hj⟩, a) i) ↔ i = r := by
    have d := residue k (⟨j, hj⟩, a) i
    have eq : f (t - point k (⟨j, hj⟩, a) i) = f (t - shift k j a i) := by
      apply per
      refine ⟨-i, ?_⟩
      unfold point
      simp [Int.mul_neg]
      omega
    have aux (s : Int) (h : 6 ∣ t - f (t - shift k j a s) - i) : shift k j a i = b := by
      have v := inv t s
      have e : u a ∣ i ↔ u a ∣ t - f t := by
        cases a <;> simp only [u, Bool.false_eq_true, ↓reduceIte] at v ⊢ <;> omega
      unfold b
      simp only [shift, e]
    unfold graph
    rw [eq]
    unfold inside at hi
    constructor
    · intro h
      have h' : 6 ∣ t - f (t - shift k j a i) - i := by
        have hd' : 6 ∣ (t - point k (⟨j, hj⟩, a) i - f (t - shift k j a i)) +
            (point k (⟨j, hj⟩, a) i - i) := Int.dvd_add h d
        simpa [show t - point k (⟨j, hj⟩, a) i - f (t - shift k j a i) +
          (point k (⟨j, hj⟩, a) i - i) = t - f (t - shift k j a i) - i by omega] using hd'
      have e := aux i h'
      rw [e] at h'
      unfold r
      omega
    · intro h
      unfold r at h
      have h' : 6 ∣ t - f (t - b) - i := by omega
      have e := aux (t - f t) h'
      have h'' : 6 ∣ t - f (t - shift k j a i) - i := by rw [e]; exact h'
      have hd' : 6 ∣ (t - f (t - shift k j a i) - i) - (point k (⟨j, hj⟩, a) i - i) :=
        Int.dvd_sub h'' d
      simpa [show t - f (t - shift k j a i) - i - (point k (⟨j, hj⟩, a) i - i) =
        t - point k (⟨j, hj⟩, a) i - f (t - shift k j a i) by omega] using hd'
  have hr : inside r := by unfold inside r; omega
  refine ⟨point k (⟨j, hj⟩, a) r, ⟨⟨r, hr, rfl⟩, (key r hr).mpr rfl⟩, ?_⟩
  rintro _ ⟨i, hi, rfl⟩ h
  rw [(key i hi).mp h]

/-- Additive indicator mark function indexed by σ : Fin k → Bool. -/
def markSum : (n : Nat) → (Nat → Bool) → Int → Int
  | 0, _, _ => 0
  | n + 1, σ, x => markSum n σ x + (if (q n : Int) ∣ x then 0 else u (σ n))

def mark (k : Nat) (σ : Fin k → Bool) (x : Int) : Int :=
  markSum k (fun n => if h : n < k then σ ⟨n, h⟩ else false) x

private theorem markSum_periodic (n : Nat) (σ : Nat → Bool) (x y : Int)
    (h : ∀ j, j < n → (q j : Int) ∣ x - y) :
    markSum n σ x = markSum n σ y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold markSum
    have h1 := ih (fun j hj => h j (by omega))
    have h2 : (q n : Int) ∣ x ↔ (q n : Int) ∣ y := by
      have hd := h n (by omega)
      constructor
      · intro hx; have := Int.dvd_sub hx hd; simpa [show x - (x - y) = y by omega] using this
      · intro hy; have := Int.dvd_add hd hy; simpa [show x - y + y = x by omega] using this
    rw [h1]
    simp only [h2]

private theorem mark_periodic (k : Nat) (σ : Fin k → Bool) (x y : Int)
    (h : (Q k : Int) ∣ x - y) : mark k σ x = mark k σ y := by
  apply markSum_periodic
  intro j hj
  exact Int.dvd_trans (Int.ofNat_dvd.mpr (q_dvd_Q hj)) h

private theorem markSum_inv (n j : Nat) (σ : Nat → Bool) (x y : Int)
    (h : ∀ l, l < n → l ≠ j → (q l : Int) ∣ x - y) :
    u (σ j) ∣ markSum n σ x - markSum n σ y := by
  induction n with
  | zero => simp [markSum]
  | succ n ih =>
    unfold markSum
    have h1 := ih (fun l hl hne => h l (by omega) hne)
    by_cases hnj : n = j
    · subst hnj
      have h2 : u (σ n) ∣ (if (q n : Int) ∣ x then 0 else u (σ n)) -
          (if (q n : Int) ∣ y then 0 else u (σ n)) := by
        split <;> split <;> simp
      have := Int.dvd_add h1 h2
      simpa [show markSum n σ x - markSum n σ y +
        ((if (q n : Int) ∣ x then 0 else u (σ n)) - (if (q n : Int) ∣ y then 0 else u (σ n))) =
        markSum n σ x + (if (q n : Int) ∣ x then 0 else u (σ n)) -
        (markSum n σ y + (if (q n : Int) ∣ y then 0 else u (σ n))) by omega] using this
    · have hd := h n (by omega) hnj
      have hiff : (q n : Int) ∣ x ↔ (q n : Int) ∣ y := by
        constructor
        · intro hx; have := Int.dvd_sub hx hd; simpa [show x - (x - y) = y by omega] using this
        · intro hy; have := Int.dvd_add hd hy; simpa [show x - y + y = x by omega] using this
      simpa [hiff, show markSum n σ x + (if (q n : Int) ∣ y then 0 else u (σ n)) -
        (markSum n σ y + (if (q n : Int) ∣ y then 0 else u (σ n))) =
        markSum n σ x - markSum n σ y by omega] using h1

private theorem markSum_diff_single (n j : Nat) (σ : Nat → Bool) (r t : Int)
    (hj : j < n)
    (hother : ∀ l, l < n → l ≠ j → ¬ ((q l : Int) ∣ r) ∧ ¬ ((q l : Int) ∣ r + t))
    (hrj : (q j : Int) ∣ r)
    (hrtj : ¬ ((q j : Int) ∣ r + t)) :
    markSum n σ (r + t) - markSum n σ r = u (σ j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold markSum
    by_cases hnj : n = j
    · subst hnj
      have h1 : markSum n σ (r + t) = markSum n σ r := by
        have aux : ∀ m, m ≤ n → markSum m σ (r + t) = markSum m σ r := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ihm =>
            unfold markSum
            have ⟨hn1, hn2⟩ := hother m (by omega) (by omega)
            rw [ihm (by omega)]
            simp [hn1, hn2]
        exact aux n (Nat.le_refl n)
      simp [h1, hrj, hrtj]
      omega
    · have ⟨hn1, hn2⟩ := hother n (by omega) hnj
      have h1 := ih (by omega) (fun l hl hne => hother l (by omega) hne)
      simp [hn1, hn2]
      omega

private theorem markSum_diff_zero (n : Nat) (σ : Nat → Bool) (r t : Int)
    (hall : ∀ l, l < n → ¬ ((q l : Int) ∣ r) ∧ ¬ ((q l : Int) ∣ r + t)) :
    markSum n σ (r + t) - markSum n σ r = 0 := by
  induction n with
  | zero => simp [markSum]
  | succ n ih =>
    unfold markSum
    have ⟨hn1, hn2⟩ := hall n (by omega)
    have h1 := ih (fun l hl => hall l (by omega))
    simp [hn1, hn2]
    omega

private theorem shift_of_period {f : Int → Int} (Qval : Nat) (hQ : Qval % 6 = 1)
    (per : ∀ x y, (Qval : Int) ∣ x - y → f x = f y)
    {t : Int} (ht : ∀ x, graph f (x + t) ↔ graph f x) (r : Int) :
    6 ∣ t - (f (r + t) - f r) := by
  let x : Int := r + (Qval : Int) * (f r - r)
  have hfx : f x = f r := by
    apply per
    exact ⟨f r - r, by unfold x; omega⟩
  have hfxt : f (x + t) = f (r + t) := by
    apply per
    exact ⟨f r - r, by unfold x; omega⟩
  have hmem : graph f x := by
    unfold graph
    rw [hfx]
    have hmod : (6 : Int) ∣ (Qval : Int) - 1 := by omega
    have hmul : (6 : Int) ∣ ((Qval : Int) - 1) * (f r - r) := Int.dvd_mul_of_dvd_left hmod
    simpa [x, Int.sub_mul, show r + (Qval : Int) * (f r - r) - f r =
      (Qval : Int) * (f r - r) - (f r - r) by omega] using hmul
  have hmem' : graph f (x + t) := (ht x).mpr hmem
  unfold graph at hmem hmem'
  rw [hfxt] at hmem'
  rw [hfx] at hmem
  have := Int.dvd_sub hmem' hmem
  simpa [show x + t - f (r + t) - (x - f r) = t - (f (r + t) - f r) by omega] using this

theorem mark_least (k : Nat) (σ : Fin k → Bool) : Least (P k) (graph (mark k σ)) := by
  intro t
  constructor
  · intro ht
    have hq_all : ∀ j, j < k → (q j : Int) ∣ t := by
      intro j hj
      exact Classical.byContradiction fun hnd => by
        let σ' : Nat → Bool := fun n => if h : n < k then σ ⟨n, h⟩ else false
        have hex : ∀ l : Nat, ∃ a : Int, ¬ ((q l : Int) ∣ a) ∧ ¬ ((q l : Int) ∣ a + t) :=
          fun l => exists_avoid (q l) (Nat.le_trans (by decide) (q_ge l)) t
        let a : Nat → Int := fun l => Classical.choose (hex l)
        have ha : ∀ l : Nat, ¬ ((q l : Int) ∣ a l) ∧ ¬ ((q l : Int) ∣ a l + t) :=
          fun l => Classical.choose_spec (hex l)
        let a₁ : Nat → Int := fun l => if l = j then 0 else a l
        obtain ⟨r₁, hr₁⟩ := crt_all k a₁
        obtain ⟨r₂, hr₂⟩ := crt_all k a
        have hr₁_j : (q j : Int) ∣ r₁ := by
          have := hr₁ j hj
          simpa [a₁] using this
        have hr₁_jt : ¬ ((q j : Int) ∣ r₁ + t) := by
          intro hd
          have := Int.dvd_sub hd hr₁_j
          exact hnd (by simpa [show r₁ + t - r₁ = t by omega] using this)
        have hr₁_other : ∀ l, l < k → l ≠ j → ¬ ((q l : Int) ∣ r₁) ∧ ¬ ((q l : Int) ∣ r₁ + t) := by
          intro l hl hne
          have hd : (q l : Int) ∣ r₁ - a l := by simpa [a₁, hne] using hr₁ l hl
          have ⟨h1, h2⟩ := ha l
          constructor
          · intro h; exact h1 (by have := Int.dvd_sub h hd; simpa [show r₁ - (r₁ - a l) = a l by omega] using this)
          · intro h; exact h2 (by have := Int.dvd_sub h hd; simpa [show r₁ + t - (r₁ - a l) = a l + t by omega] using this)
        have hr₂_all : ∀ l, l < k → ¬ ((q l : Int) ∣ r₂) ∧ ¬ ((q l : Int) ∣ r₂ + t) := by
          intro l hl
          have hd := hr₂ l hl
          have ⟨h1, h2⟩ := ha l
          constructor
          · intro h; exact h1 (by have := Int.dvd_sub h hd; simpa [show r₂ - (r₂ - a l) = a l by omega] using this)
          · intro h; exact h2 (by have := Int.dvd_sub h hd; simpa [show r₂ + t - (r₂ - a l) = a l + t by omega] using this)
        have d1 : 6 ∣ t - u (σ' j) := by
          have h := shift_of_period (Q k) (Q_mod k) (mark_periodic k σ) ht r₁
          unfold mark at h
          rw [markSum_diff_single k j σ' r₁ t hj hr₁_other hr₁_j hr₁_jt] at h
          exact h
        have d2 : 6 ∣ t := by
          have h := shift_of_period (Q k) (Q_mod k) (mark_periodic k σ) ht r₂
          unfold mark at h
          rw [markSum_diff_zero k σ' r₂ t hr₂_all] at h
          simpa using h
        have hu : (6 : Int) ∣ u (σ' j) := by
          have := Int.dvd_sub d2 d1
          simpa [show t - (t - u (σ' j)) = u (σ' j) by omega] using this
        cases hσ : σ' j <;> simp [u, hσ] at hu <;> omega
    have hQ : (Q k : Int) ∣ t := Q_dvd_of_forall_q_dvd k t hq_all
    have h6 : (6 : Int) ∣ t := by
      have h := shift_of_period (Q k) (Q_mod k) (mark_periodic k σ) ht 0
      have hper : mark k σ (0 + t) = mark k σ 0 :=
        mark_periodic k σ (0 + t) 0 (by simpa using hQ)
      rw [hper] at h
      simpa using h
    have hc : Nat.Coprime (Q k) 6 := by
      rw [Nat.Coprime]
      have h := Q_mod k
      have hd : Nat.gcd (Q k) 6 ∣ 1 := by
        have h1 : Nat.gcd (Q k) 6 ∣ Q k := Nat.gcd_dvd_left _ _
        have h2 : Nat.gcd (Q k) 6 ∣ 6 := Nat.gcd_dvd_right _ _
        have h3 : Nat.gcd (Q k) 6 ∣ 6 * (Q k / 6) := Nat.dvd_mul_right_of_dvd h2 _
        have heq : Q k = 6 * (Q k / 6) + 1 := by omega
        have h1' : Nat.gcd (Q k) 6 ∣ 6 * (Q k / 6) + 1 := by rwa [← heq]
        exact (Nat.dvd_add_right h3).mp h1'
      exact Nat.eq_one_of_dvd_one hd
    have hnat : 6 * Q k ∣ t.natAbs :=
      hc.symm.mul_dvd_of_dvd_of_dvd (Int.ofNat_dvd_left.mp h6) (Int.ofNat_dvd_left.mp hQ)
    exact Int.ofNat_dvd_left.mpr hnat
  · intro h x
    unfold graph
    have hQ : (Q k : Int) ∣ (x + t) - x := by
      have : (Q k : Int) ∣ P k := ⟨6, by unfold P; omega⟩
      have := Int.dvd_trans this h
      simpa [show x + t - x = t by omega] using this
    rw [mark_periodic k σ (x + t) x hQ]
    have h6 : (6 : Int) ∣ t := Int.dvd_trans ⟨(Q k : Int), rfl⟩ h
    constructor
    · intro hx; have := Int.dvd_sub hx h6; simpa [show x + t - mark k σ x - t = x - mark k σ x by omega] using this
    · intro hx; have := Int.dvd_add hx h6; simpa [show x - mark k σ x + t = x + t - mark k σ x by omega] using this

theorem family_works (k : Nat) (σ : Fin k → Bool) :
    ∃ C, Least (P k) C ∧ ∀ j : Fin k, Tiles (Tile k (j, σ j)) C := by
  refine ⟨graph (mark k σ), mark_least k σ, fun j => ?_⟩
  apply decode k j.val j.isLt (σ j) (mark k σ) (mark_periodic k σ)
  intro t i
  let σ' : Nat → Bool := fun n => if h : n < k then σ ⟨n, h⟩ else false
  have hσ : σ' j.val = σ j := by simp [σ', j.isLt]
  have hinv := markSum_inv k j.val σ' (t - shift k j.val (σ j) i) t (by
    intro l hl hne
    have hs : (q l : Int) ∣ shift k j.val (σ j) i := by
      unfold shift
      split
      · exact q_dvd_shiftVal_other j.isLt hl hne
      · exact ⟨0, by omega⟩
    simpa [show t - shift k j.val (σ j) i - t = -shift k j.val (σ j) i by omega] using
      Int.dvd_neg.mpr hs)
  rwa [hσ] at hinv

/-! ### Forced translation: no common complement of period P k for both tiles at the same j -/

private theorem collision {A C : Int → Prop} (h : Tiles A C) {t x y : Int}
    (hx : A x) (hy : A y) (cx : C (t - x)) (cy : C (t - y)) : x = y := by
  obtain ⟨_, _, e⟩ := h t
  exact (e x hx cx).trans (e y hy cy).symm

theorem forced (k j : Nat) (hj : j < k) (C : Int → Prop)
    (h2 : Tiles (Tile k (⟨j, hj⟩, false)) C)
    (h3 : Tiles (Tile k (⟨j, hj⟩, true)) C) :
    ∀ x, C x → C (x + shiftVal k j) := by
  intro x hx
  have hQ := Q_pos k
  have hs := shiftVal_pos hj
  obtain ⟨y, ⟨⟨i, hi, rfl⟩, hc⟩, _⟩ := h3 (x + shiftVal k j + (Q k : Int))
  by_cases d3 : (3 : Int) ∣ i
  · exfalso
    have hi_eq : i = 0 ∨ i = 3 := by unfold inside at hi; omega
    have hsh : shift k j true i = shiftVal k j := by simp [shift, u, d3]
    have hc' : C (x + (Q k : Int) - (Q k : Int) * i) := by
      have : x + shiftVal k j + (Q k : Int) - point k (⟨j, hj⟩, true) i =
          x + (Q k : Int) - (Q k : Int) * i := by
        unfold point
        simp only [hsh]
        omega
      rwa [this] at hc
    have e := collision h3 (t := x + 2 * (Q k : Int))
      (x := point k (⟨j, hj⟩, true) 2) (y := point k (⟨j, hj⟩, true) (i + 1))
      ⟨2, ⟨by omega, by omega⟩, rfl⟩
      ⟨i + 1, ⟨by unfold inside at hi; omega, by omega⟩, rfl⟩
      (by
        have : x + 2 * (Q k : Int) - point k (⟨j, hj⟩, true) 2 = x := by
          simp [point, shift, u]; omega
        rwa [this])
      (by
        have hnd : ¬ ((3 : Int) ∣ i + 1) := by omega
        have : x + 2 * (Q k : Int) - point k (⟨j, hj⟩, true) (i + 1) =
            x + (Q k : Int) - (Q k : Int) * i := by
          unfold point shift u
          simp [hnd]
          rw [Int.mul_add, Int.mul_one]
          omega
        rwa [this])
    have hnd : ¬ ((3 : Int) ∣ i + 1) := by omega
    unfold point shift u at e
    simp [hnd] at e
    rcases hi_eq with rfl | rfl <;> omega
  · have hi_bounds : 1 ≤ i ∧ i ≤ 5 := by unfold inside at hi; omega
    let d := i - 1
    have hd_bounds : 0 ≤ d ∧ d ≤ 4 := by omega
    have hsh : shift k j true i = 0 := by simp [shift, u, d3]
    have hc' : C (x + shiftVal k j - (Q k : Int) * d) := by
      have : x + shiftVal k j + (Q k : Int) - point k (⟨j, hj⟩, true) i =
          x + shiftVal k j - (Q k : Int) * d := by
        unfold point
        simp only [hsh]
        show x + shiftVal k j + (Q k : Int) - ((Q k : Int) * i + 0) =
          x + shiftVal k j - (Q k : Int) * (i - 1)
        rw [Int.mul_sub, Int.mul_one]
        omega
      rwa [this] at hc
    have no_unshifted (a : Bool) (hT : Tiles (Tile k (⟨j, hj⟩, a)) C)
        (hnd : ¬ (u a ∣ d)) : False := by
      have e := collision hT (t := x + shiftVal k j)
        (x := point k (⟨j, hj⟩, a) 0) (y := point k (⟨j, hj⟩, a) d)
        ⟨0, ⟨by omega, by omega⟩, rfl⟩
        ⟨d, ⟨by omega, by omega⟩, rfl⟩
        (by
          have : x + shiftVal k j - point k (⟨j, hj⟩, a) 0 = x := by
            simp [point, shift, u]
          rwa [this])
        (by
          have : x + shiftVal k j - point k (⟨j, hj⟩, a) d =
              x + shiftVal k j - (Q k : Int) * d := by
            simp [point, shift, hnd]
          rwa [this])
      simp [point, shift, hnd] at e
      have hQmul : (Q k : Int) = (q j : Int) * ((Q k / q j : Nat) : Int) := by
        exact_mod_cast (Q_div_q_mul hj).symm
      unfold shiftVal at e
      rw [hQmul] at e
      have hpos : (0 : Int) < ((Q k / q j : Nat) : Int) := by exact_mod_cast Q_div_q_pos hj
      have hq : (7 : Int) ≤ (q j : Int) := by exact_mod_cast q_ge j
      have hmul0 : ((Q k / q j : Nat) : Int) * (6 - (q j : Int) * d) = 0 := by
        calc ((Q k / q j : Nat) : Int) * (6 - (q j : Int) * d)
            = 6 * ((Q k / q j : Nat) : Int) - (q j : Int) * ((Q k / q j : Nat) : Int) * d := by
              simp [Int.mul_sub, Int.mul_left_comm, Int.mul_comm]
          _ = 0 := by omega
      have h6 : (6 : Int) = (q j : Int) * d := by
        rcases Int.mul_eq_zero.mp hmul0 with hz | hz <;> omega
      have hd_pos : 1 ≤ d := by
        by_cases h0 : d = 0
        · rw [h0] at h6; omega
        · omega
      have : (7 : Int) ≤ (q j : Int) * d := by
        calc (7 : Int) = 7 * 1 := by omega
          _ ≤ (q j : Int) * d := Int.mul_le_mul hq hd_pos (by omega) (by omega)
      omega
    have d2 : (2 : Int) ∣ d :=
      Classical.byContradiction fun hnd => no_unshifted false h2 (by simpa [u] using hnd)
    have d3' : (3 : Int) ∣ d :=
      Classical.byContradiction fun hnd => no_unshifted true h3 (by simpa [u] using hnd)
    have hd0 : d = 0 := by omega
    rw [hd0, Int.mul_zero, Int.sub_zero] at hc'
    exact hc'

theorem not_both (k : Nat) (j : Fin k) (C : Int → Prop)
    (hL : Least (P k) C)
    (h2 : Tiles (Tile k (j, false)) C)
    (h3 : Tiles (Tile k (j, true)) C) : False := by
  have fwd := forced k j.val j.isLt C h2 h3
  have iter : ∀ n : Nat, ∀ x, C x → C (x + (n : Int) * shiftVal k j.val) := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      have := fwd _ (ih x hx)
      simpa [Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_assoc] using this
  have hper : ∀ x, C (x + shiftVal k j.val) ↔ C x := by
    intro x
    constructor
    · intro hx
      have hq : 1 ≤ q j.val := Nat.le_trans (by decide) (q_ge j.val)
      have h1 := iter (q j.val - 1) (x + shiftVal k j.val) hx
      have heq : x + shiftVal k j.val + ((q j.val - 1 : Nat) : Int) * shiftVal k j.val =
          x + P k := by
        have hm := shiftVal_mul_q j.isLt
        have hcast : ((q j.val - 1 : Nat) : Int) = (q j.val : Int) - 1 := by omega
        rw [hcast, Int.sub_mul, Int.one_mul]
        omega
      rw [heq] at h1
      exact ((hL (P k)).mpr ⟨1, by omega⟩ x).mp h1
    · exact fwd x
  have hdvd : P k ∣ shiftVal k j.val := (hL (shiftVal k j.val)).mp hper
  have hpos := shiftVal_pos j.isLt
  have hlt := shiftVal_lt_P j.isLt
  obtain ⟨c, hc⟩ := hdvd
  have hPp := P_pos k
  by_cases hc0 : c ≤ 0
  · have : P k * c ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hc0
    omega
  · have : P k ≤ P k * c := by
      calc P k = P k * 1 := by omega
        _ ≤ P k * c := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-! ### Exact classification: 2^k maximal compatible families -/

def Valid (k : Nat) (S : I k → Prop) : Prop :=
  ∀ j : Fin k, ¬ (S (j, false) ∧ S (j, true))

def Maximal (k : Nat) (S : I k → Prop) : Prop :=
  Works k S ∧ ∀ T, Works k T → (∀ p, S p → T p) → ∀ p, T p → S p

def Choice (k : Nat) (σ : Fin k → Bool) (p : I k) : Prop :=
  p.2 = σ p.1

theorem pattern (k : Nat) (S : I k → Prop) :
    Works k S ↔ Valid k S := by
  constructor
  · rintro ⟨C, hL, hT⟩ j ⟨hf, ht⟩
    exact not_both k j C hL (hT _ hf) (hT _ ht)
  · intro hv
    classical
    let σ : Fin k → Bool := fun j => if S (j, true) then true else false
    obtain ⟨C, hL, hT⟩ := family_works k σ
    refine ⟨C, hL, fun p hp => ?_⟩
    cases p with
    | mk j a =>
      have heq : a = σ j := by
        cases a
        · simp only [σ]
          by_cases ht : S (j, true)
          · exact absurd ⟨hp, ht⟩ (hv j)
          · simp [ht]
        · simp [σ, hp]
      rw [heq]
      exact hT j

theorem maximal_iff (k : Nat) (S : I k → Prop) :
    Maximal k S ↔ ∃ σ : Fin k → Bool, ∀ p, S p ↔ Choice k σ p := by
  constructor
  · rintro ⟨hW, hM⟩
    have hV : Valid k S := (pattern k S).mp hW
    classical
    let σ : Fin k → Bool := fun j => if S (j, true) then true else false
    refine ⟨σ, fun p => ?_⟩
    constructor
    · intro hp
      cases p with
      | mk j a =>
        change a = σ j
        cases a
        · simp only [σ]
          by_cases ht : S (j, true)
          · exact absurd ⟨hp, ht⟩ (hV j)
          · simp [ht]
        · simp [σ, hp]
    · intro hc
      have hW' : Works k (Choice k σ) := by
        rw [pattern]
        intro j ⟨hf, ht⟩
        simp [Choice] at hf ht
        rw [hf] at ht
        cases ht
      have hsub : ∀ q, S q → Choice k σ q := by
        intro q hq
        cases q with
        | mk j a =>
          change a = σ j
          cases a
          · simp only [σ]
            by_cases ht : S (j, true)
            · exact absurd ⟨hq, ht⟩ (hV j)
            · simp [ht]
          · simp [σ, hq]
      exact hM (Choice k σ) hW' hsub p hc
  · rintro ⟨σ, hσ⟩
    constructor
    · rw [pattern]
      intro j ⟨hf, ht⟩
      have h1 := (hσ (j, false)).mp hf
      have h2 := (hσ (j, true)).mp ht
      simp [Choice] at h1 h2
      rw [h1] at h2
      cases h2
    · intro T hWT hsub p hp
      have hVT := (pattern k T).mp hWT
      rw [hσ]
      cases p with
      | mk j a =>
        change a = σ j
        have hmem : S (j, σ j) := (hσ (j, σ j)).mpr rfl
        have hT1 : T (j, σ j) := hsub _ hmem
        cases a <;> cases h : σ j
        · rfl
        · exact absurd ⟨hp, by simpa [h] using hT1⟩ (hVT j)
        · exact absurd ⟨by simpa [h] using hT1, hp⟩ (hVT j)
        · rfl

/-- Main theorem: for every k : Nat, there is a period P > 0 and a family of 2k distinct
    size-6 integer tiles (ω(6) = 2) whose maximal compatible subfamilies at least period P
    are in exact bijection with (Fin k → Bool), of cardinality 2^k. -/
theorem unbounded_facets (k : Nat) :
    ∃ (p : Int), 0 < p ∧
    ∃ (T : I k → Int → Prop),
      (∀ i, ∃ f : Fin 6 → Int, (∀ a b, f a = f b → a = b) ∧ ∀ x, T i x ↔ ∃ a, x = f a) ∧
      (∀ i j, (∀ x, T i x ↔ T j x) → i = j) ∧
      (let compatible := fun S : I k → Prop =>
         ∃ C, Least p C ∧ ∀ i, S i → Tiles (T i) C
       let maximal := fun S : I k → Prop =>
         compatible S ∧ ∀ U, compatible U → (∀ i, S i → U i) → ∀ i, U i → S i
       (∀ S, compatible S ↔ ∀ j : Fin k, ¬ (S (j, false) ∧ S (j, true))) ∧
       ∃ M : (Fin k → Bool) → (I k → Prop),
         (∀ σ, maximal (M σ)) ∧
         (∀ σ τ, (∀ i, M σ i ↔ M τ i) → σ = τ) ∧
         (∀ S, maximal S → ∃ σ, ∀ i, S i ↔ M σ i)) := by
  refine ⟨P k, P_pos k, Tile k, size k, @distinct k, pattern k, Choice k, ?_, ?_, ?_⟩
  · intro σ
    exact (maximal_iff k (Choice k σ)).mpr ⟨σ, fun _ => Iff.rfl⟩
  · intro σ τ h
    funext j
    have := (h (j, σ j)).mp rfl
    simpa [Choice] using this
  · intro S hS
    exact (maximal_iff k S).mp hS


/-- The tiles stay fixed. At period P n only the first n pairs conflict. -/
theorem ladder {n k : Nat} (hn : n ≤ k) (S : I k → Prop) :
    (∃ C, Least (P n) C ∧ ∀ p, S p → Tiles (Tile k p) C) ↔
      ∀ j : Fin k, j.val < n → ¬ (S (j, false) ∧ S (j, true)) := by
  have hQ : (Q n : Int) ∣ (Q k : Int) := Int.ofNat_dvd.mpr (Q_dvd_mono hn)
  constructor
  · rintro ⟨C, hL, hT⟩ j hj ⟨hf, ht⟩
    have fwd := forced k j.val j.isLt C (hT _ hf) (hT _ ht)
    have iter : ∀ n : Nat, ∀ x, C x → C (x + (n : Int) * shiftVal k j.val) := by
      intro n
      induction n with
      | zero => intro x hx; simpa using hx
      | succ n ih =>
        intro x hx
        have := fwd _ (ih x hx)
        simpa [Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_assoc] using this
    have hper : ∀ x, C (x + shiftVal k j.val) ↔ C x := by
      intro x
      constructor
      · intro hx
        have hq : 1 ≤ q j.val := Nat.le_trans (by decide) (q_ge j.val)
        have h1 := iter (q j.val - 1) (x + shiftVal k j.val) hx
        have heq : x + shiftVal k j.val + ((q j.val - 1 : Nat) : Int) * shiftVal k j.val =
            x + P k := by
          have hm := shiftVal_mul_q j.isLt
          have hcast : ((q j.val - 1 : Nat) : Int) = (q j.val : Int) - 1 := by omega
          rw [hcast, Int.sub_mul, Int.one_mul]
          omega
        rw [heq] at h1
        exact ((hL (P k)).mpr (Int.mul_dvd_mul_left 6 hQ) x).mp h1
      · exact fwd x
    have hd := (hL _).mp hper
    apply q_not_dvd_shiftVal j.isLt
    exact Int.dvd_trans (Int.ofNat_dvd.mpr (q_dvd_Q hj))
      (Int.dvd_trans (Int.dvd_mul_left 6 (Q n : Int)) hd)
  · intro hv
    classical
    let σ : Fin n → Bool := fun j => decide (S (⟨j.val, by omega⟩, true))
    let τ : Nat → Bool := fun l => if h : l < n then σ ⟨l,h⟩ else false
    refine ⟨graph (mark n σ), mark_least n σ, ?_⟩
    rintro ⟨j,a⟩ ha
    apply decode k j.val j.isLt a (mark n σ)
    · intro x y h
      exact mark_periodic n σ x y (Int.dvd_trans hQ h)
    intro t i
    have other (l : Nat) (hl : l < n) (hne : l ≠ j.val) :
        (q l : Int) ∣ t - shift k j.val a i - t := by
      rw [show t - shift k j.val a i - t = -shift k j.val a i by omega]
      apply Int.dvd_neg.mpr
      unfold shift
      split
      · exact q_dvd_shiftVal_other j.isLt (by omega) hne
      · simp
    by_cases hj : j.val < n
    · have eq : τ j.val = a := by
        cases a
        · have h : ¬ S (j,true) := fun ht => hv j hj ⟨ha, ht⟩
          simp [τ, hj, σ, h]
        · simp [τ, hj, σ, ha]
      have inv := markSum_inv n j.val τ _ _ other
      rwa [eq] at inv
    · have eq := markSum_periodic n τ (t - shift k j.val a i) t
        (fun l hl => other l hl (by omega))
      change u a ∣ markSum n τ _ - markSum n τ _
      rw [eq, Int.sub_self]
      simp
end UnboundedSix
