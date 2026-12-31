/-
Load-bearing mutation: replace the written Formal Conjectures threshold
`2 * k + 1 ≥ 5` by the ceiling threshold `k ≥ 3`. Under that mutation the
independent pair `{0, 2}` no longer meets the threshold, so the claim that
the 5-cycle fails the hypothesis becomes false. This file is expected to
fail to compile. It repeats the definitions it needs so the failure is the
false threshold, not a missing import.
-/

def bit (m : Nat) (i : Nat) : Bool :=
  (m / (2 ^ i)) % 2 == 1

def pop (m : Nat) : Nat :=
  (if bit m 0 then 1 else 0) +
  (if bit m 1 then 1 else 0) +
  (if bit m 2 then 1 else 0) +
  (if bit m 3 then 1 else 0) +
  (if bit m 4 then 1 else 0)

def independentPair : Nat := 5

def mutatedThreshold (k : Nat) : Bool :=
  decide (k ≥ 3)

theorem mutated_pair_meets_threshold :
    mutatedThreshold (pop independentPair) = true := by
  decide
