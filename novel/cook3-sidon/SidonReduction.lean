/- Sidon (Erdos 30) pair-location reduction, core Lean, no Mathlib.

   Unconditional reduction of the two-band owner-block budget:
   (1) band weighting is retired -- a nonnegative weighting detects an
       excess iff one single band already has an excess;
   (2) a lag-filled control (pooled occupied lags unchanged, duplicate
       pairs piled on owners) is rejected iff its collision excess
       exceeds the band slack, with equality as the exact boundary;
   (3) block-resolved demand excess in one band is the whole residual:
       demands below actual block counts cannot exceed capacity unless
       their block sum already exceeds the band width.
   No coefficient below 2*sqrt(2)/3 is claimed.  The open flip is a
   uniform block-summed demand excess eta*sqrt(N) in one band. -/

/-- (1) Weighting retirement.  For integer band excesses `E1 E2`
    (demand minus width), some nonnegative weighting is positive
    iff a single band excess is positive.  Two-band weights
    `(theta, phi)` therefore add no detection power. -/
theorem weight_retirement (E1 E2 : Int) :
    (∃ θ φ : Nat, 0 < (θ : Int) * E1 + (φ : Int) * E2) ↔
    0 < E1 ∨ 0 < E2 := by
  constructor
  · rintro ⟨θ, φ, h⟩
    by_cases hE1 : 0 < E1
    · exact Or.inl hE1
    · by_cases hE2 : 0 < E2
      · exact Or.inr hE2
      · have h1 : (θ : Int) * E1 ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg θ) (by omega)
        have h2 : (φ : Int) * E2 ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg φ) (by omega)
        omega
  · rintro (h | h)
    · exact ⟨1, 0, by simpa using h⟩
    · exact ⟨0, 1, by simpa using h⟩

/-- (2) Lag-filled rejection, exact boundary.  Pooled occupied lags
    `o` pass (`o ≤ w`); actual pairs are `o + e` with collision
    excess `e`.  Pair-location rejects iff `e` exceeds slack `w - o`.
    Equality `e = w - o` passes: the boundary is sharp. -/
theorem lagfilled_rejects_iff (o e w : Nat) (ho : o ≤ w) :
    w < o + e ↔ w - o < e := by omega

/-- Pooled counts unchanged do not save the control: same occupied
    count `o` as a Sidon set, excess beyond slack, still rejected,
    while the pooled test `o ≤ w` passes. -/
theorem pooled_unchanged_still_rejected (o e w : Nat)
    (ho : o ≤ w) (he : w - o < e) : o ≤ w ∧ w < o + e := by
  exact ⟨ho, by omega⟩

/-- (3) One-band block demand is the residual.  Actual owner-block
    counts `a b c` in one lag band satisfy the Sidon capacity
    `a + b + c ≤ w` (distinct lags).  Any block demands dominated by
    the actual counts have block sum `≤ w`; hence a demand excess
    certificate is exactly one finite inequality
    `w < da + db + dc` in one band -- no weighting, no pooling. -/
theorem block_demand_within_capacity
    (a b c da db dc w : Nat)
    (hcap : a + b + c ≤ w)
    (ha : da ≤ a) (hb : db ≤ b) (hc : dc ≤ c) :
    da + db + dc ≤ w := by omega

/-- Contrapositive form used as the flip test: a certified demand
    excess in one band refutes the capacity, i.e. refutes Sidon. -/
theorem demand_excess_refutes_capacity
    (a b c da db dc w : Nat)
    (ha : da ≤ a) (hb : db ≤ b) (hc : dc ≤ c)
    (hexcess : w < da + db + dc) :
    ¬ a + b + c ≤ w := by omega

/-- Pair lags of an explicit finite set, owner = left endpoint. -/
def pairLags : List Nat → List Nat
  | [] => []
  | x :: xs => (xs.map fun y => y - x) ++ pairLags xs

/-- Structural insertion sort (kernel-reducible). -/
def isort : List Nat → List Nat
  | [] => []
  | x :: xs => insert x (isort xs)
where
  insert : Nat → List Nat → List Nat
    | a, [] => [a]
    | a, b :: bs => if a ≤ b then a :: b :: bs else b :: insert a bs

/-- Short-pair count with owner in `[lo, hi)` and lag in `(0, W]`. -/
def ownerShortCount (A : List Nat) (lo hi W : Nat) : Nat :=
  (A.filter fun x => lo ≤ x && x < hi).foldl
    (fun acc x => acc + (A.filter fun y => x < y && y - x ≤ W).length) 0

/-- Homometric Sidon pair: identical lag multisets, so every pooled
    lag test agrees ... -/
example : isort (pairLags [0, 1, 4, 10, 12, 17])
        = isort (pairLags [0, 1, 8, 11, 13, 17]) := by decide

/-- ... but owner-location counts differ (4 vs 1 at owners `[0,6)`,
    lag `≤ 6`): pair-location sees what pooled lags cannot. -/
example : ownerShortCount [0, 1, 4, 10, 12, 17] 0 6 6 = 4 := by decide
example : ownerShortCount [0, 1, 8, 11, 13, 17] 0 6 6 = 1 := by decide

/-- Lag-filled control at `W = 3`: pooled occupied short lags are
    `{1,2,3}` (count 3 = W, pooled passes) but actual short pairs
    number 12 > 3: rejected.  Sidon `{0,1,3}` has 3 pairs = W:
    boundary equality passes. -/
example : ((pairLags [0, 1, 2, 3, 20, 21, 22, 23]).filter
    fun d => d ≤ 3).length = 12 := by decide
example : ((pairLags [0, 1, 3]).filter fun d => d ≤ 3).length = 3 := by
  decide

#print axioms weight_retirement
#print axioms lagfilled_rejects_iff
#print axioms pooled_unchanged_still_rejected
#print axioms block_demand_within_capacity
#print axioms demand_excess_refutes_capacity
