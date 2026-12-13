/- Zaremba bound 5 for 11^n: unconditional reduction, core Lean.

   (1) Odd-exponent reduction: a doubling step P c -> P (2c) plus
       every odd exponent gives every positive exponent.  With the
       merged seed table (odd c <= 55) and merged doubling fold, the
       residual is exactly odd c >= 57 -- one finite seed search
       per odd c, no even exponent ever needs a seed.
   (2) Seed-offset necessity: an extraction concatenation landing
       exactly on 11^(2n+1) forces the offset u*r + r' to be exactly
       11^n * (11 - m*u); in particular it is divisible by 11^n and
       m*u < 11.  A proposed invariant whose offset is not so
       divisible cannot close.
   (3) Fold wall: the classical fold middle digit z - 1 preserves
       bound 5 iff z <= 6; at z = 11 it is 10 > 5.
   Bound 5 for all 11^n is NOT proved. -/

/-- (1) Odd-exponent reduction schema.  `P c` is any property of
    exponents (instantiated in writing by: bound-5 word of
    denominator 11^c with stable endpoints).  Doubling closure plus
    all odd exponents gives all positive exponents. -/
theorem odd_reduction (P : Nat → Prop)
    (hodd : ∀ c, c % 2 = 1 → P c)
    (hdouble : ∀ c, P c → P (2 * c)) :
    ∀ n, 1 ≤ n → P n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases hpar : n % 2 = 1
    · exact hodd n hpar
    · have h2 : 2 ∣ n := by omega
      obtain ⟨m, hm⟩ := h2
      have hmpos : 1 ≤ m := by omega
      have hmlt : m < n := by omega
      have hPm := hdouble m (ih m hmlt hmpos)
      rw [hm]; exact hPm

/-- Finite-frontier form: odd seeds up to a frontier plus doubling
    settle every exponent whose odd part is at most the frontier.
    Stated as: if P holds at every odd `c ≤ F` and doubling holds,
    then P holds at `c * 2^j` for every odd `c ≤ F` and every `j`. -/
theorem frontier_tower (P : Nat → Prop)
    (hdouble : ∀ c, P c → P (2 * c))
    (c : Nat) (hc : P c) (j : Nat) :
    P (c * 2 ^ j) := by
  induction j with
  | zero => simpa using hc
  | succ j ih =>
    have h := hdouble (c * 2 ^ j) ih
    have heq : c * 2 ^ (j + 1) = 2 * (c * 2 ^ j) := by
      rw [Nat.pow_succ]; ac_rfl
    rwa [heq]

/-- (2) Seed-offset necessity.  Concatenation denominator
    `11^n * (m*u*11^n + (u*r + r'))` equals `11^(2n+1)` only if the
    offset `u*r + r'` is exactly `11^n * (11 - m*u)` (so `m*u < 11`
    unless the offset is 0, and `11^n ∣ u*r + r'`). -/
theorem seed_offset_exact (n m u r r' : Nat)
    (h : 11 ^ n * (m * u * 11 ^ n + (u * r + r')) = 11 ^ (2 * n + 1)) :
    u * r + r' = 11 ^ n * (11 - m * u) ∧ 11 ^ n ∣ u * r + r' := by
  have hpow : (11 : Nat) ^ (2 * n + 1) = 11 ^ n * (11 ^ (n + 1)) := by
    have hexp : 2 * n + 1 = n + (n + 1) := by omega
    rw [hexp, Nat.pow_add]
  rw [hpow] at h
  have hpos : 0 < 11 ^ n := Nat.pow_pos (show 0 < 11 by omega)
  have hcancel : m * u * 11 ^ n + (u * r + r') = 11 ^ (n + 1) :=
    Nat.eq_of_mul_eq_mul_left hpos h
  have h11 : (11 : Nat) ^ (n + 1) = 11 * 11 ^ n := by
    rw [Nat.pow_succ]; ac_rfl
  constructor
  · -- u*r + r' = 11*11^n - m*u*11^n = 11^n * (11 - m*u)
    have hle : m * u * 11 ^ n ≤ 11 * 11 ^ n := by omega
    have hmu : m * u ≤ 11 :=
      Nat.le_of_mul_le_mul_right hle hpos
    have : u * r + r' = 11 * 11 ^ n - m * u * 11 ^ n := by omega
    rw [this, Nat.mul_sub_left_distrib, Nat.mul_comm (11 ^ n) 11,
      Nat.mul_comm (11 ^ n) (m * u)]
  · exact ⟨11 - m * u, by
      have hle : m * u * 11 ^ n ≤ 11 * 11 ^ n := by omega
      have hmu : m * u ≤ 11 :=
        Nat.le_of_mul_le_mul_right hle hpos
      have h1 : u * r + r' = 11 * 11 ^ n - m * u * 11 ^ n := by omega
      rw [h1, Nat.mul_sub_left_distrib, Nat.mul_comm (11 ^ n) 11,
        Nat.mul_comm (11 ^ n) (m * u)]⟩

/-- Offset falsifier: if `m * u ≥ 11` and the offset is positive,
    the concatenation overshoots `11^(2n+1)` -- no landing. -/
theorem seed_offset_overshoot (n m u r r' : Nat)
    (hmu : 11 ≤ m * u) (hoff : 0 < u * r + r') :
    11 ^ (2 * n + 1) < 11 ^ n * (m * u * 11 ^ n + (u * r + r')) := by
  have hpos : 0 < 11 ^ n := Nat.pow_pos (show 0 < 11 by omega)
  have hpow : (11 : Nat) ^ (2 * n + 1) = 11 ^ n * (11 * 11 ^ n) := by
    have hexp : 2 * n + 1 = n + (n + 1) := by omega
    rw [hexp, Nat.pow_add, Nat.pow_succ]; ac_rfl
  rw [hpow]
  apply Nat.mul_lt_mul_of_pos_left _ hpos
  have hle : 11 * 11 ^ n ≤ m * u * 11 ^ n :=
    Nat.mul_le_mul_right _ hmu
  omega

/-- (3) Fold wall, exact boundary: middle digit `z - 1 ≤ 5` iff
    `z ≤ 6`.  At `z = 11` the digit is 10. -/
theorem fold_wall (z : Nat) (hz : 1 ≤ z) : z - 1 ≤ 5 ↔ z ≤ 6 := by
  omega

example : 11 - 1 = 10 ∧ ¬ (10 ≤ 5) := by decide
example : 6 - 1 ≤ 5 ∧ ¬ (7 - 1 ≤ 5) := by decide

#print axioms odd_reduction
#print axioms frontier_tower
#print axioms seed_offset_exact
#print axioms seed_offset_overshoot
#print axioms fold_wall
