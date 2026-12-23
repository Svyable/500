import Grid

namespace Erdos600

/-! Above the quarter threshold, the two integral degree gains have only
one possible failure mode.  Here `P = 2p`, so density `p/q` is above
`1/4` exactly when `q < 2P`, and below `1/2` exactly when `P < q`.
The gains `d, e` are those supplied by `degree_step` at two successive
orders.  Preserving density over the two steps needs the gain target
`2*(P*n+P) ≤ q*d + q*e`. -/

/-- Classification of the two-step gain.  For `P < q` (density below
one half), either the gains strictly clear the density target, or the
second gain is exactly one more than the first.  In particular a gain
at or below the target -- equality at the quarter, or a deficit above
it -- forces `e = d+1`. -/
theorem gain_classification {P q n d e : Nat} (hn : 0 < n) (hP : 0 < P)
    (hq : P < q) (lo : P*n ≤ q*d)
    (next : P*n*n + 2*(q*d) ≤ (n+1)*(q*e)) :
    2*(P*n+P) < q*d + q*e ∨ (e = d+1 ∧ q*d + q*e = 2*(q*d) + q) := by
  by_cases low : e ≤ d
  · left
    have le : q*e ≤ q*d := Nat.mul_le_mul_left q low
    have bound := Nat.le_trans next (Nat.mul_le_mul_left (n+1) le)
    rw [Nat.add_mul, Nat.mul_comm n (q*d)] at bound
    have mid_d : P*n + P ≤ q*d := by
      apply Nat.le_of_mul_le_mul_right _ hn
      rw [Nat.add_mul]
      omega
    have mid_e : P*n + P ≤ q*e := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < n+1 by omega)
      have next' := next
      rw [Nat.mul_comm (n+1) (q*e)] at next'
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
      omega
    by_cases hsum : q*d + q*e ≤ 2*(P*n+P)
    · have eqd : q*d = P*n+P := by omega
      have eqe : q*e = P*n+P := by omega
      rw [eqd, eqe, Nat.add_mul, Nat.one_mul, Nat.mul_add n (P*n) P] at next
      have comm : n*(P*n) = P*n*n := by ac_rfl
      have comm2 : n*P = P*n := Nat.mul_comm n P
      rw [comm, comm2] at next
      omega
    omega
  by_cases step : e = d+1
  · right
    refine ⟨step, ?_⟩
    rw [step, Nat.mul_add, Nat.mul_one]
    omega
  left
  have big : d+2 ≤ e := by omega
  have ge : q*(d+2) ≤ q*e := Nat.mul_le_mul_left q big
  rw [Nat.mul_add] at ge
  omega

/-- The gain target is missed by at most `2P-q`.  This is vacuous at
or below the quarter (`2P ≤ q`) and quantifies the deficit above it. -/
theorem gain_deficit {P q n d e : Nat} (hn : 0 < n) (hP : 0 < P)
    (hq : P < q) (lo : P*n ≤ q*d)
    (next : P*n*n + 2*(q*d) ≤ (n+1)*(q*e)) :
    2*(P*n+P) ≤ q*d + q*e + (2*P - q) := by
  rcases gain_classification hn hP hq lo next with strict | ⟨_, eq⟩
  · omega
  omega

/-- Equality in the gain target, for density below one half, holds
exactly in the one-step-up case with the displayed balance. -/
theorem gain_equality {P q n d e : Nat} (hn : 0 < n) (hP : 0 < P)
    (hq : P < q) (lo : P*n ≤ q*d)
    (next : P*n*n + 2*(q*d) ≤ (n+1)*(q*e)) :
    q*d + q*e = 2*(P*n+P) ↔ e = d+1 ∧ 2*(q*d) + q = 2*(P*n+P) := by
  constructor
  · intro eq
    rcases gain_classification hn hP hq lo next with strict | ⟨step, sum⟩
    · omega
    exact ⟨step, by omega⟩
  rintro ⟨step, balance⟩
  rw [step, Nat.mul_add, Nat.mul_one]
  omega

/-- At the quarter itself (`q = 2P`, i.e. `q = 4p`), equality in the
gain target holds exactly when the first gain is tight and the second
gain is one more.  Every other gain pair strictly clears the target. -/
theorem gain_quarter_equality {P n d e : Nat} (hn : 0 < n) (hP : 0 < P)
    (lo : P*n ≤ (2*P)*d)
    (next : P*n*n + 2*((2*P)*d) ≤ (n+1)*((2*P)*e)) :
    (2*P)*d + (2*P)*e = 2*(P*n+P) ↔ e = d+1 ∧ (2*P)*d = P*n := by
  have h := gain_equality (q := 2*P) hn hP (by omega) lo next
  constructor
  · intro eq
    obtain ⟨step, balance⟩ := h.mp eq
    exact ⟨step, by omega⟩
  rintro ⟨step, tight⟩
  apply h.mpr
  exact ⟨step, by omega⟩

/-- Sharpness of the gain deficit.  For density `s/(4s-1)`, just above
one quarter, at order `4s-1` the gains `d = 2s`, `e = 2s+1` satisfy
both degree-step inequalities (the first with equality) yet miss the
gain target by exactly one.  So no argument using only the two
integral gain inequalities can extend density preservation above the
quarter; a rewiring gain beyond cloning is necessary.  This is a
falsifier for the gain-only extension, not for the graph statement. -/
theorem gain_sharp (s : Nat) (hs : 0 < s) :
    (2*s)*(4*s-1) ≤ (4*s-1)*(2*s) ∧
    (2*s)*(4*s-1)*(4*s-1) + 2*((4*s-1)*(2*s)) ≤
      ((4*s-1)+1)*((4*s-1)*(2*s+1)) ∧
    (4*s-1)*(2*s) + (4*s-1)*(2*s+1) + 1 =
      2*((2*s)*(4*s-1) + 2*s) := by
  have hq : (4*s-1)+1 = 2*(2*s) := by omega
  refine ⟨Nat.le_of_eq (by ac_rfl), ?_, ?_⟩
  · rw [hq]
    have key : (2*s)*(4*s-1)*(4*s-1) ≤ (2*(2*s))*((4*s-1)*(2*s)) := by
      have h1 : 4*s-1 ≤ 2*(2*s) := by omega
      have h2 := Nat.mul_le_mul_left ((2*s)*(4*s-1)) h1
      have e1 : ((2*s)*(4*s-1))*(4*s-1) = (2*s)*(4*s-1)*(4*s-1) := by ac_rfl
      have e2 : ((2*s)*(4*s-1))*(2*(2*s)) = (2*(2*s))*((4*s-1)*(2*s)) := by ac_rfl
      omega
    have expand : (2*(2*s))*((4*s-1)*(2*s+1)) =
        (2*(2*s))*((4*s-1)*(2*s)) + 2*((4*s-1)*(2*s)) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
      have comm : (2*(2*s))*(4*s-1) = 2*((4*s-1)*(2*s)) := by ac_rfl
      omega
    omega
  have comm : (4*s-1)*(2*s) = (2*s)*(4*s-1) := by ac_rfl
  have expand : (4*s-1)*(2*s+1) = (4*s-1)*(2*s) + (4*s-1) := by
    rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Density preservation above the quarter, up to the exact deficit.
For `2p < q` (density below one half) and density `p/q` realized at
order `n` with level `r`, the level `r+2` at order `n+2` misses the
same density by at most `2*(4p-q)` in `q*A` units.  At `q = 4p` this
is `two_step_density`; for `q = 4p-1` the miss is at most two. -/
theorem above_quarter_deficit {p q n r : Nat} (hn : 0 < n) (hr : 2 ≤ r)
    (hp : 0 < p) (hq : 2*p < q) (dense : 2*p*n*n ≤ q*A r n) :
    2*p*(n+2)*(n+2) ≤ q*A (r+2) (n+2) + 2*(4*p - q) := by
  obtain ⟨d, da, db⟩ := degree_step hn hr (maximum_A r n).1 (maximum_A _ _)
  obtain ⟨e, ea, eb⟩ := degree_step (by omega : 0 < n+1) (by omega : 2 ≤ r+1)
    (maximum_A (r+1) (n+1)).1 (maximum_A _ _)
  have lo : (2*p)*n ≤ q*d := by
    apply Nat.le_of_mul_le_mul_right _ hn
    have h := Nat.le_trans dense (Nat.mul_le_mul_left q da)
    rw [Nat.mul_left_comm q n d, Nat.mul_comm n (q*d)] at h
    have comm : (2*p)*n*n = 2*p*n*n := by ac_rfl
    omega
  have next : (2*p)*n*n + 2*(q*d) ≤ (n+1)*(q*e) := by
    have b := Nat.mul_le_mul_left q db
    have f := Nat.mul_le_mul_left q ea
    rw [Nat.mul_add, Nat.mul_left_comm q 2 d] at b
    rw [Nat.mul_left_comm q (n+1) e] at f
    have comm : (2*p)*n*n = 2*p*n*n := by ac_rfl
    omega
  have gain := gain_deficit (P := 2*p) hn (by omega) hq lo next
  have b := Nat.mul_le_mul_left q db
  have c := Nat.mul_le_mul_left q eb
  rw [Nat.mul_add, Nat.mul_left_comm q 2 d] at b
  rw [Nat.mul_add, Nat.mul_left_comm q 2 e] at c
  change q*A (r+1) (n+1) + 2*(q*e) ≤ q*A (r+2) (n+2) at c
  rw [Nat.mul_add (2*p) n 2, Nat.add_mul, Nat.mul_add (2*p*n) n 2,
    Nat.mul_add (2*p*2) n 2, Nat.mul_right_comm (2*p) 2 n]
  omega

/-- The wall above the quarter.  If density `p/q` with `1/4 < p/q < 1/2`
is realized at order `n` with level `r` but not at order `n+2` with
level `r+2`, then the two degree gains must be in the classified
failure mode: the second gain is exactly one more than the first, and
the gain sum is strictly below the density target.  Any proof of the
extension, and any counterexample, must pass through this mode. -/
theorem above_quarter_wall {p q n r : Nat} (hn : 0 < n) (hr : 2 ≤ r)
    (hp : 0 < p) (hq : 2*p < q) (_above : q < 4*p)
    (dense : 2*p*n*n ≤ q*A r n)
    (fail : q*A (r+2) (n+2) < 2*p*(n+2)*(n+2)) :
    ∃ d e, (2*p)*n ≤ q*d ∧
      (2*p)*n*n + 2*(q*d) ≤ (n+1)*(q*e) ∧
      e = d+1 ∧ q*d + q*e < 2*((2*p)*n + 2*p) := by
  obtain ⟨d, da, db⟩ := degree_step hn hr (maximum_A r n).1 (maximum_A _ _)
  obtain ⟨e, ea, eb⟩ := degree_step (by omega : 0 < n+1) (by omega : 2 ≤ r+1)
    (maximum_A (r+1) (n+1)).1 (maximum_A _ _)
  have lo : (2*p)*n ≤ q*d := by
    apply Nat.le_of_mul_le_mul_right _ hn
    have h := Nat.le_trans dense (Nat.mul_le_mul_left q da)
    rw [Nat.mul_left_comm q n d, Nat.mul_comm n (q*d)] at h
    have comm : (2*p)*n*n = 2*p*n*n := by ac_rfl
    omega
  have next : (2*p)*n*n + 2*(q*d) ≤ (n+1)*(q*e) := by
    have b := Nat.mul_le_mul_left q db
    have f := Nat.mul_le_mul_left q ea
    rw [Nat.mul_add, Nat.mul_left_comm q 2 d] at b
    rw [Nat.mul_left_comm q (n+1) e] at f
    have comm : (2*p)*n*n = 2*p*n*n := by ac_rfl
    omega
  refine ⟨d, e, lo, next, ?_, ?_⟩
  · rcases gain_classification hn (by omega : 0 < 2*p) hq lo next with
      strict | ⟨step, _⟩
    · exfalso
      have b := Nat.mul_le_mul_left q db
      have c := Nat.mul_le_mul_left q eb
      rw [Nat.mul_add, Nat.mul_left_comm q 2 d] at b
      rw [Nat.mul_add, Nat.mul_left_comm q 2 e] at c
      change q*A (r+1) (n+1) + 2*(q*e) ≤ q*A (r+2) (n+2) at c
      rw [Nat.mul_add (2*p) n 2, Nat.add_mul, Nat.mul_add (2*p*n) n 2,
        Nat.mul_add (2*p*2) n 2, Nat.mul_right_comm (2*p) 2 n] at fail
      omega
    exact step
  by_cases hsum : q*d + q*e < 2*((2*p)*n + 2*p)
  · exact hsum
  exfalso
  have b := Nat.mul_le_mul_left q db
  have c := Nat.mul_le_mul_left q eb
  rw [Nat.mul_add, Nat.mul_left_comm q 2 d] at b
  rw [Nat.mul_add, Nat.mul_left_comm q 2 e] at c
  change q*A (r+1) (n+1) + 2*(q*e) ≤ q*A (r+2) (n+2) at c
  rw [Nat.mul_add (2*p) n 2, Nat.add_mul, Nat.mul_add (2*p*n) n 2,
    Nat.mul_add (2*p*2) n 2, Nat.mul_right_comm (2*p) 2 n] at fail
  omega

#print axioms gain_classification
#print axioms gain_deficit
#print axioms gain_equality
#print axioms gain_quarter_equality
#print axioms gain_sharp
#print axioms above_quarter_deficit
#print axioms above_quarter_wall
end Erdos600
