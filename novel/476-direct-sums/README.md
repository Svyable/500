# Rota's basis conjecture for direct sums of rank-three matroids

**In a sum of two arbitrary rank-three matroids, six disjoint input bases
admit twelve partitions into transversal bases. No two partitions share
a block.** This gives 72 distinct bases. Each meets every input basis in
exactly one element. All twelve partitions cover the same 36 points.

The hypothesis is a structural restriction. The result leaves arbitrary
rank-six matroids open. The summands may contain parallel elements and
need no representation or finite ground set. No claim of priority or
optimality of twelve is made.

## The general theorem

[RotaSum.lean](RotaSum.lean) proves `RotaSum.direct_sum` for any positive
number $m$ of rank-three matroids on possibly different types. It uses
Mathlib's `Matroid.sigma` and the
[rank-three two-partition theorem](https://github.com/Svyable/formal-conjectures-proofs/blob/e2a6bc6fe6ab1f2eab850a5c6bf8a1e94f94cc4a/rota-rank-three/Solution.lean)
from the [companion project](https://github.com/Svyable/formal-conjectures-proofs/pull/7).
The latter chooses two resolutions with no common block for any three
disjoint bases of a rank-three matroid.

Index the input rows by $(t,k)$ with $t$ cyclic modulo $m$ and $k$ cyclic
modulo three. In each summand $i$, restrict the three rows of each group
$t$ to obtain three disjoint bases. Fix two resolutions of these local
bases, denoting their blocks by $T(i,t,b,j)$ for a bit $b$ and a column
$j$ modulo three.

Each plan consists of a permutation $p$ of the summands fixing zero, a
choice of bit $b_i$ in every summand and a column shift $s_i$ in every
summand with $s_0=0$. Form output block $(r,j)$ by taking in summand $i$
the local block

$$T(i, r+p(i), b_i, j+s_i).$$

For each input group $t$ there is exactly one $i$ satisfying
$r+p(i)=t$, so this block meets every input row exactly once. Within a
plan distinct blocks are disjoint. Given just one output block, restrict
it to the summands. The restriction in summand zero determines $r$ and
$j$. In every summand the local block determines the input group, the
bit and the shifted column, hence recovers the whole plan. Two different
plans therefore share no block.

The Lean theorem gives one resolution per plan with this separation
property. Counting the parameters gives $(m-1)!$ permutations, $2^m$
bit strings and $3^{m-1}$ shifts. This general counting observation is
informal. The specialization `RotaSum.twelve` explicitly injects
`Fin 12` into the plans for $m=2$ and reindexes the rows and columns by
`Fin 6`. It verifies the twelve-way bound directly.

## Replay

Install Elan and use a clean checkout of the pinned dependency. From the
root of this repository run

```bash
git clone https://github.com/Svyable/formal-conjectures-proofs.git /tmp/rota-dependency
git -C /tmp/rota-dependency checkout --detach e2a6bc6fe6ab1f2eab850a5c6bf8a1e94f94cc4a
bash novel/476-direct-sums/check.sh /tmp/rota-dependency
```

The script checks the pin, builds the proof dependency without the
statement-only Challenge, compiles the companion with warnings as errors,
checks both axiom reports and replays the exported dependencies with
Lean and Lean4Lean. The selected Lean and Mathlib versions are those
of the pinned rank-three project.
