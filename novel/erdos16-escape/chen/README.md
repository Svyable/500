# Which sets of exponents permit a finite progression description?

For an arbitrary set A of natural numbers, let U(A) be the odd natural
numbers that cannot be written as p + 2^k with p prime and k in A.
Zero is an allowed exponent exactly when it belongs to A.

**Exponent-set dichotomy.** [Classification.lean](Classification.lean),
`Escape.exponentDichotomy`, proves that the following conditions are equivalent.

1. There are density-zero sets S and W and a finite union P of infinite
   arithmetic progressions such that U(A) ∪ S = P ∪ W.
2. A has asymptotic density zero.

No density assumption is made on A. The progressions have arbitrary
natural starts, strictly positive natural steps and indices starting at
zero. The empty family is permitted. The two error sets are independent.
[Definitions and proof](Dichotomy.lean) use counts on [0,N) divided by N.

[Chen.lean](Chen.lean) separately proves Yong-Gao Chen's
[Theorem 1.1](https://arxiv.org/abs/2312.04120v3) for positive exponents
and the Formal Conjectures variant allowing exponent zero. Those results
are known. The arbitrary-set converse and the uniform estimate below
are the research contributions proposed here. Priority has not been established.

## A quantitative statement

Fix any positive step d. There is a constant c(d) > 0 such that for all
sufficiently large natural X and **every** set A, write J = floor(log₂ X)
and let η be the number of exponents of A in [1,J) divided by J. Then

$$
\#\{X/2 < n \le 2X : n\in U(A),\ n+d\notin U(A)\}
\ge c(d)\,\eta^2 X.
$$

The exponent set may change with X. The theorem `oscillation` allows
any smaller nonnegative η too. For even d, both endpoints are odd.
For odd d the second endpoint is even, so its absence from U(A) alone
does not certify a representation.

The more general `uniformThinning` allows a label on every integer,
chosen after the exponents. It charges a point when a full exception
is rejected, a retained representation is accepted, or the label drops
from true to false over step d. The same quadratic lower bound holds.
No effectiveness or sharpness claim is made for c(d).

### Linear in η

`uniformThinningLinear` and `oscillationLinear` improve η² to η:

$$
\#\{X/2 < n \le 2X : n\in U(A),\ n+d\notin U(A)\} \ge c'(d)\,\eta X.
$$

The η² came from Cauchy–Schwarz against the *global* second moment.
Here each exponent k gets its own overlap row. Fixing k in the #851
second moment and summing the two-shift sieve counts over the partner
exponent costs a factor J less, because Romanoff's average of the
singular factor of 2^k − 2^l over the gaps is bounded (Romanoff;
Erdős–Turán). This is `rowEnergy`: uniformly in k < J,
J · Σ_{k ∈ powers(n)} |powers(n)| ≤ C X. The classical second-moment
(Cauchy–Schwarz) inequality for a finite union, applied with these row
budgets, then gives |K|·(bX)² ≤ |targets|·J·C X, linear in |K|.
[OverlapBudget.lean](OverlapBudget.lean) states that inequality in
row form and adds two controls: identical events attain equality, and
two copies of one event defeat additive (independence-style) coverage.
No new probability inequality is claimed; the row budget is the
classical second moment restricted to one index. [Row.lean](Row.lean)
holds the row estimate from the #851 one- and two-shift bounds.

## Proof in brief

1. **Start with a complete progression of exceptions.** For each d the
   [elementary construction](../Escape.lean) gives r + sℕ inside U(ℕ)
   at −1 modulo d. In particular d divides s.
2. **Rotate its odd part.** Write s = 2^e q with q odd. For each k ≥ 1,
   impose n ≡ 2^k r modulo q and n ≡ −1 modulo 2^(s+2). These conditions
   still force an exception. A putative prime p ≤ s is excluded by the
   binary congruence. For p > s, undo the rotation by a power of two
   modulo q. The resulting difference from a power of two is coprime
   to q and odd. Dirichlet then gives a representation in the original
   progression, a contradiction.
3. **Give every exponent a prime class.** The rotated residue minus
   2^k is odd and coprime to d. Any common odd prime factor would
   divide both r + 1 and r − 1. Thus for each k there is a reduced
   class a(k) modulo d for which every sufficiently large p in that
   class makes p + 2^k follow a full exception by fewer than L steps
   of length d. The same L works for every k. See [Twist.lean](Twist.lean).
4. **Count distinct endpoints.** Fixed-modulus prime distribution on
   (X, X + floor(X/2)] gives at least a constant times ηX pairs.
   To control collisions we expose the second moment from the #851
   sieve before the support estimate. Mertens bounds the rough mean
   from above. The prime counts are dominated by the rough counts.
   Cauchy–Schwarz gives at least a constant times η²X distinct endpoints.
5. **Walk backwards.** Each endpoint requires a failed prediction or a
   transition on its path from the preceding exception. Each charge
   serves at most L endpoints. This proves the uniform estimate in
   [Thin.lean](Thin.lean).
6. **Close both directions.** A finite union is closed under addition
   of the product of its steps. Its perturbation has o(X) downward
   transitions. Set X = 2^J in the estimate to force density zero
   of A, including when the density was not known to exist.
   Conversely, Chebyshev and a union bound give o(X) represented
   integers if A is sparse. Filling those odd holes yields 1 + 2ℕ.

## Provenance and replay

The analytic inputs come from
[plby/lean-proofs at 8822f7d](https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest).
The #851 formalization credits Lisa Price and GPT-5.2 Pro for the
informal argument and Codex and GPT-5.6 Sol for formalization.
The #387 development supplies the fixed-modulus PNT through
PrimeNumberTheoremAnd. [extract.py](extract.py) selects two proof
prefixes from #851 FinalAssembly, changes the conclusions and leaves
Lean to check every proof. The row estimate reuses the same prefix
with a new conclusion. No donor binary is copied from the source tree.

Use a clean checkout with elan, Git, Bash and Python 3. From this directory run

```sh
bash prepare.sh
lake exe cache get
LEAN_NUM_THREADS=3 lake build ErdosProblems.Erdos851.UniformBetaEstimates
lake env bash verify.sh
```

The separate Lean 4.33 project matches the pinned analytic sources.
The parent project also checks the elementary construction on 4.35.
The verification script audits the final declarations, replays the
new modules with leanchecker and requires a displaced rotation exponent
to fail with a type mismatch. This is separate from a publication
Comparator run or registry acceptance.

### Sparse exponent sets (`SparseRomanoff.lean`)

- `sparseRomanoff`: for any set `K` of exponents below `log₂ X`, at least `c·(|K|/log₂ X)·X` integers in `(X, 2X]` are `2^k + p` with `k ∈ K` and `p` prime. `c` does not depend on `K`.
- `sparseDensity`: if the exponent set `A` has lower density at least `δ`, then `{2^k + p : k ∈ A}` has lower density at least `c₀·δ`.
- `rootPowerRomanoff`: Erdős Problem 244 for `C = 2^(r/m)`. It is stated with the Formal Conjectures lower density, copied into the file.

The substance is classical: it is Romanoff's restricted second moment, and for `C = 2^(r/m)` the result already follows from Romanoff in base `2^r`. What is new here is the Lean proof, built on the row bound above.
