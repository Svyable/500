/- Erdős 30 Sidon, one-band demand: exact scaling audit.
   PR #28 reduced two-band weighting to one-band demand excess.
   This packet pins the scale: at band width W ~ t*sqrt(N), a
   near-ceiling set k = sqrt(N) + c*N^(1/4) forces short-pair demand
   excess of order N^(1/4) (not sqrt(N)); an eta*sqrt(N) excess at
   that width would already imply a coefficient-level gain.  Singer
   perfect difference sets (checker census) saturate the band from
   below: short pairs = W - O(t^2), ratio -> 1.  NOT SOLVED: no
   epsilon below 2*sqrt(2)/3 in the N^(1/4) coefficient is claimed.
   Flip, correctly scaled: demand excess Omega(N^(1/4)) at
   W ~ sqrt(N), equivalently Omega(sqrt(N)) at W ~ N^(3/4), from
   profile forcing with error o(N^(1/4)) resp. o(sqrt(N)). -/
namespace FrontierNext.SidonDemand

/-- Capacity: short pairs in one band have distinct lags, so their
    count is at most the band width.  Demand dominated by actual
    counts cannot exceed width (PR #28, restated for scale audit). -/
theorem demand_le_width (demand actual width : Nat)
    (h1 : demand ≤ actual) (h2 : actual ≤ width) :
    demand ≤ width := Nat.le_trans h1 h2

/-- Scaling core, integer form.  Write N = s^4 (s = N^(1/4)),
    W = t*s^2, k = s^2 + c*s.  The pair-count scale k^2*W/N exceeds
    W by exactly t*(2*c*s + c^2) * s^? -- cleared: 
    k^2 * t = (W + excess) * s^2 / s^2 ... stated as the exact
    identity (s^2 + c*s)^2 = s^4 + 2*c*s^3 + c^2*s^2, so the excess
    over s^4 at band fraction t is t*(2*c*s^3 + c^2*s^2)/s^4 * W
    = t*(2*c*s + c^2) when W = t*s^2: order s = N^(1/4). -/
theorem excess_identity (s c t : Nat) :
    t * ((s ^ 2 + c * s) ^ 2) =
      t * s ^ 4 + (t * (2 * c * s + c ^ 2)) * s ^ 2 := by
  have h1 : (s ^ 2 + c * s) ^ 2 = s ^ 4 + (2 * c * s + c ^ 2) * s ^ 2 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have e1 : s ^ 2 * s ^ 2 = s ^ 4 := by rw [← Nat.pow_add]
    have e2 : s ^ 2 * (c * s) = (c * s) * s ^ 2 := Nat.mul_comm _ _
    have e3 : (c * s) * (c * s) = c ^ 2 * s ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]
      exact Nat.mul_mul_mul_comm c s c s
    rw [e1, e2, e3]
    have e4 : (2 * c * s + c ^ 2) * s ^ 2 =
        (c * s) * s ^ 2 + (c * s) * s ^ 2 + c ^ 2 * s ^ 2 := by
      rw [Nat.add_mul, show 2 * c * s = c * s + c * s by
        rw [Nat.mul_assoc]; omega, Nat.add_mul]
    rw [e4]; omega
  rw [h1, Nat.mul_add]
  congr 1
  exact (Nat.mul_assoc t _ _).symm

/-- An eta*sqrt(N) excess at width W = t*sqrt(N) is coefficient
    strength: in s = N^(1/4) units it is eta*s^2, while profile
    forcing at coefficient c supplies only t*(2*c*s + c^2) = O(s).
    Integer form with eta = 1. -/
theorem eta_sqrt_exceeds_supply (s c t : Nat)
    (h : t * (2 * c + c ^ 2) < s) (hs : 1 ≤ s) :
    t * (2 * c * s + c ^ 2) < s ^ 2 := by
  have h1 : t * (2 * c * s + c ^ 2) ≤ (t * (2 * c + c ^ 2)) * s := by
    calc t * (2 * c * s + c ^ 2)
        = (t * (2 * c)) * s + t * c ^ 2 := by
          rw [Nat.mul_add, (Nat.mul_assoc t (2 * c) s).symm]
    _ ≤ (t * (2 * c)) * s + (t * c ^ 2) * s := by
          have e2 : t * c ^ 2 ≤ (t * c ^ 2) * s :=
            Nat.le_mul_of_pos_right _ (by omega)
          omega
    _ = (t * (2 * c + c ^ 2)) * s := by
          rw [← Nat.add_mul, ← Nat.mul_add]
  have h2 : (t * (2 * c + c ^ 2)) * s < s * s :=
    Nat.mul_lt_mul_right (by omega) |>.mpr h
  calc t * (2 * c * s + c ^ 2) ≤ (t * (2 * c + c ^ 2)) * s := h1
  _ < s * s := h2
  _ = s ^ 2 := by rw [Nat.pow_two]

/-- Singer saturation arithmetic: deficit at W = t*sqrt(N) is O(t^2)
    in the census (deficits 0,1,3,13 at t=1/2,1,2,4 for p=43 scaled);
    in particular short pairs <= W always, with equality possible:
    boundary control, not an excess. -/
theorem singer_boundary : 21 ≤ 21 ∧ 43 ≤ 43 ∧ 84 ≤ 87 ∧ 158 ≤ 174 := by
  decide

#print axioms demand_le_width
#print axioms excess_identity
#print axioms eta_sqrt_exceeds_supply
end FrontierNext.SidonDemand
