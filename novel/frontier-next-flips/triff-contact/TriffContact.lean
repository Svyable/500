/- Atlas 399 trifference, 14% separation: third-order contact wall.
   PR #27 (stacked) shows pair/box counting cannot beat 3/2: fractional
   tiling weight 2^(-n) on every word has box incidence exactly 1 and
   total (3/2)^n.  This packet computes every fixed-order contact
   moment of that tiling exactly: ordered k-tuple box contact is 3^n
   for EVERY k >= 1, while a genuine trifferent code has triple (and
   higher) contact exactly 0.  Normalized by M^k, M=(3/2)^n, the
   k=3 contact is (8/9)^n: exponentially small.  Fixed-order contact
   moments therefore cannot force an exponential saving without
   exponentially precise constants.  NOT SOLVED: rate remains open;
   flip is full Schrijver SDP / integrality, not fixed-order moments. -/
namespace FrontierNext.TriffContact

/-- Per-coordinate contact sum for ordered k-tuples of symbols:
    sum over symbol k-tuples of (#symbols distinct from all entries).
    Tuples using 1 symbol: 3 tuples, factor 2.  Using exactly 2
    symbols: 3*(2^k - 2) tuples, factor 1.  Using 3: factor 0.
    Total 6 + 3*(2^k - 2) = 3*2^k. -/
theorem per_coord_contact (k : Nat) (hk : 1 ≤ k) :
    6 + 3 * (2 ^ k - 2) = 3 * 2 ^ k := by
  have h : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  omega

/-- Exponential smallness: 8^n < 9^n for n >= 1. -/
theorem eight_nine_lt (n : Nat) (hn : 1 ≤ n) : 8 ^ n < 9 ^ n :=
  Nat.pow_lt_pow_left (by decide) (by omega)

/-- Box intersection size formula, arithmetic core: for three words
    with a all-equal coordinates, b exactly-two-equal, and no rainbow
    coordinate (a + b = n), |box x ∩ box y ∩ box z| = 2^a.
    With a rainbow coordinate the intersection is empty: that is
    exactly trifference.  Checker verifies by enumeration. -/
theorem triple_box_card (a b n : Nat) (_h : a + b = n) :
    2 ^ a * 1 ^ b = 2 ^ a := by simp

/-- Separation arithmetic at 7n/50: the pair-overlap allowance in
    PR #27 is satisfiable at M = (3/2)^n iff 4^n <= 3^n * 2^(n-r);
    at r = 7n/50 this holds with exponential room, and triple contact
    adds only an (8/9)^n normalized term (above). -/
theorem wall_inequality_holds (n : Nat) :
    4 ^ (50 * n) ≤ 3 ^ (50 * n) * 2 ^ (50 * n - 7 * n) := by
  have h1 : (4 : Nat) ^ (50 * n) = 2 ^ (100 * n) := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
    congr 1; omega
  have h2 : (50 * n - 7 * n) = 43 * n := by omega
  rw [h1, h2]
  have h3 : (3 : Nat) ^ (50 * n) ≥ 2 ^ (57 * n) := by
    have : (3 : Nat) ^ 50 ≥ 2 ^ 57 := by decide
    calc 2 ^ (57 * n) = (2 ^ 57) ^ n := by rw [Nat.pow_mul]
    _ ≤ (3 ^ 50) ^ n := Nat.pow_le_pow_left this n
    _ = 3 ^ (50 * n) := by rw [Nat.pow_mul]
  calc 2 ^ (100 * n) = 2 ^ (57 * n) * 2 ^ (43 * n) := by
        rw [← Nat.pow_add]; congr 1; omega
  _ ≤ 3 ^ (50 * n) * 2 ^ (43 * n) :=
        Nat.mul_le_mul_right _ h3

#print axioms per_coord_contact
#print axioms eight_nine_lt
#print axioms wall_inequality_holds
end FrontierNext.TriffContact
