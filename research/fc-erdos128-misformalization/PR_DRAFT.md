# Draft note: Erdős 128 Formal Conjectures threshold, double-checked

This note is a draft for the owner. It is not a pull request, and nothing has been opened on `google-deepmind/formal-conjectures`.

## What round 1 claimed

Round 1 recorded that the Formal Conjectures declaration `erdos_128` uses the ceiling half-set threshold, and that the 5-cycle refutes that declaration.

## What the written declaration actually says

The current file `FormalConjectures/ErdosProblems/128.lean` states the hypothesis as

```lean
∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
  50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2
```

For natural numbers, `2 * k + 1 ≥ n` holds exactly when `k ≥ n / 2` with floor division. On five vertices the threshold is therefore `2`, which is `⌊5/2⌋`, not `⌈5/2⌉ = 3`.

The source statement on erdosproblems.com/128, checked on 2026-12-28, asks for every induced subgraph on at least `⌊n/2⌋` vertices. The written inequality matches that floor convention.

## What the 5-cycle does

`DoubleCheck.lean` checks the following finite facts with `decide`. The file imports no Mathlib. `#print axioms` reports no axioms.

- `{0, 2}` is a nonadjacent pair of the cycle `0—1—2—3—4—0`.
- That pair has size `2`, so it meets `2 * |V'| + 1 ≥ 5`.
- It induces `0` edges, and `50 * 0 > 25` is false.
- Therefore the 5-cycle fails the hypothesis of the written Formal Conjectures statement. A graph that fails the hypothesis does not refute the implication.
- Every 3-vertex subset of the 5-cycle induces at least one edge, and no 3-vertex subset induces a triangle. So the 5-cycle would refute the different ceiling statement, whose threshold on five vertices is `3`.

`Mutation.lean` replaces the written threshold by `k ≥ 3`. That mutation is load-bearing: the independent pair no longer meets the threshold, and the file fails to compile.

## Proposed upstream change

No change to the formal inequality is proposed. The inequality already encodes `⌊n/2⌋`.

The docstring currently says "every induced subgraph on ≥ $n/2$ vertices". A clarifying docstring patch is in `clarify-docstring.patch`. It changes only the prose, from `n/2` to `⌊n/2⌋`. The owner decides whether to open anything upstream.

## Build

```sh
lean -DwarningAsError=true DoubleCheck.lean
# Mutation.lean is expected to fail:
lean Mutation.lean
```

On 2026-12-28, Lean 4.36.0 compiled `DoubleCheck.lean` with `-DwarningAsError=true`. `#print axioms` reported no axioms for the four printed theorems. `Mutation.lean` failed because `decide` proved the mutated threshold claim false. `leanchecker` was present, but this standalone file was not on its module search path, so no separate kernel replay was obtained.
