/-
Double-check of the round-1 claim that the 5-cycle refutes the Formal
Conjectures statement of Erdős Problem 128.

The current declaration in FormalConjectures/ErdosProblems/128.lean is

  ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
    50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2

For a natural number k, `2 * k + 1 ≥ n` is equivalent to `k ≥ n / 2`
(floor division). On five vertices that threshold is 2, not 3.

The 5-cycle has independent pairs. Those pairs have size 2 and induce
zero edges, and `50 * 0 > 25` is false. So the 5-cycle fails the
hypothesis of the written Formal Conjectures statement, and it does not
refute that statement.

The 5-cycle does refute the different ceiling statement, in which the
half-set threshold is `|V'| ≥ 3` on five vertices. That ceiling statement
is not the inequality currently written in the Formal Conjectures file.

This file is self-contained Lean 4. It does not import Mathlib. The
graph, the floor threshold, and the edge counts are the concrete data
needed for the two claims above. Every finite check is `decide`.
-/

namespace Erdos128DoubleCheck

abbrev Mask := Nat

def bit (m : Mask) (i : Nat) : Bool :=
  (m / (2 ^ i)) % 2 == 1

def c5Adj (i j : Nat) : Bool :=
  let d := (i + 5 - j) % 5
  d == 1 || d == 4

def pop (m : Mask) : Nat :=
  (if bit m 0 then 1 else 0) +
  (if bit m 1 then 1 else 0) +
  (if bit m 2 then 1 else 0) +
  (if bit m 3 then 1 else 0) +
  (if bit m 4 then 1 else 0)

def edgeBit (m : Mask) (i j : Nat) : Nat :=
  if bit m i && bit m j && c5Adj i j then 1 else 0

def edges (m : Mask) : Nat :=
  edgeBit m 0 1 + edgeBit m 0 2 + edgeBit m 0 3 + edgeBit m 0 4 +
  edgeBit m 1 2 + edgeBit m 1 3 + edgeBit m 1 4 +
  edgeBit m 2 3 + edgeBit m 2 4 +
  edgeBit m 3 4

/-- The Formal Conjectures threshold `2 * |V'| + 1 ≥ n` on `n = 5`. -/
def fcThreshold (k : Nat) : Bool :=
  decide (2 * k + 1 ≥ 5)

/-- The ceiling threshold `|V'| ≥ ceil(n/2)` on `n = 5`. -/
def ceilThreshold (k : Nat) : Bool :=
  decide (k ≥ 3)

/-- The density conclusion `50 * e > n^2` on `n = 5`. -/
def denseEnough (e : Nat) : Bool :=
  decide (50 * e > 25)

/-- Mask of the nonadjacent pair `{0, 2}`. -/
def independentPair : Mask := 5

theorem independent_pair_size : pop independentPair = 2 := by
  decide

theorem independent_pair_meets_fc_threshold :
    fcThreshold (pop independentPair) = true := by
  decide

theorem independent_pair_has_no_edge : edges independentPair = 0 := by
  decide

theorem zero_edges_not_dense : denseEnough 0 = false := by
  decide

/--
The 5-cycle fails the Formal Conjectures hypothesis: the set `{0, 2}`
meets `2 * |V'| + 1 ≥ 5` and induces zero edges.
-/
theorem c5_fails_fc_hypothesis :
    fcThreshold (pop independentPair) = true ∧
    denseEnough (edges independentPair) = false := by
  decide

def masks : List Nat := List.range 32

def triplesHaveEdge : Bool :=
  masks.all fun m => if pop m == 3 then decide (edges m ≥ 1) else true

def triplesAreNotTriangles : Bool :=
  masks.all fun m => if pop m == 3 then decide (edges m < 3) else true

def ceilingSetsAreDense : Bool :=
  masks.all fun m =>
    if ceilThreshold (pop m) then denseEnough (edges m) else true

theorem c5_triples_have_edge : triplesHaveEdge = true := by
  decide

theorem c5_triangle_free : triplesAreNotTriangles = true := by
  decide

/--
Under the ceiling threshold `|V'| ≥ 3`, every relevant subset of the
5-cycle induces more than `25/50` edges. Combined with triangle-freeness,
this refutes the ceiling variant. It does not refute the written Formal
Conjectures inequality, whose threshold on five vertices is 2.
-/
theorem c5_meets_ceiling_hypothesis : ceilingSetsAreDense = true := by
  decide

/-- `2 * k + 1 ≥ 5` holds for `k = 2` and fails for `k = 1`. -/
theorem fc_threshold_is_floor :
    fcThreshold 1 = false ∧ fcThreshold 2 = true ∧ ceilThreshold 2 = false := by
  decide

end Erdos128DoubleCheck

#print axioms Erdos128DoubleCheck.c5_fails_fc_hypothesis
#print axioms Erdos128DoubleCheck.c5_meets_ceiling_hypothesis
#print axioms Erdos128DoubleCheck.c5_triangle_free
#print axioms Erdos128DoubleCheck.fc_threshold_is_floor
