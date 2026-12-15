# Integer tilings from a prescribed finite patch

[ProofAtlas #404](https://www.proofatlas.ai/open-problems/) in the December 13, 2026 edition was #426 in the preceding list. The ranked problem asks for the Coven–Meyerowitz T2 divisibilities from a tiling of all the integers. The new hypothesis below examines just one finite interval.

## A quadratic extension theorem

Let $F$ be any nonempty finite subset of $\mathbb Z$, let $m=\min F$, $M=\max F$, $D=M-m$ and write

$$
W(D)=1+\binom{D+1}{2}.
$$

Suppose that each integer in $[s,s+n)$ has exactly one representation in $F+C$, with $n\ge W(D)$. Translates are free to protrude at both ends. Then **there exists exactly one** $B\subseteq\mathbb Z$ with $F\oplus B=\mathbb Z$ agreeing with $C$ throughout $[s-M,s+n-m)$. This includes every center consulted and all entries on the boundary strips. The supplied $C$ may be completely wrong outside the patch.

[IntegerWindow.lean](IntegerWindow.lean) proves this as `Atlas426.Window.unique_patch_extension`. The proof is independent of any cyclotomic characterization, finiteness of a period, and the number of primes dividing the size of the tile.

1. **Solve the linear recurrence.** Continue the prescribed zero-one word in both directions over the rationals. To the right, solve for the term with offset $m$. To the left, solve for the term with offset $M$. Each new value uses only closer values. The resulting sequence $x$ satisfies $\sum_{a\in F}x(t-a)=1$ everywhere. Two solutions agreeing at $D$ consecutive sites agree everywhere, including the singleton case $D=0$.
2. **Bound the dimension.** All translates of $x$ lie in the span of $1$ and $D$ consecutive translates by the same recurrence. Every translate of $y=x(x-1)$ therefore lies in the span of the unordered pair products of those $D+1$ generators. This needs at most $R=\binom{D+2}{2}$ generators, even if the underlying recurrence has repeated roots.
3. **Rule out a first failure.** Suppose $y(t)\ne0$ immediately after $R$ zeros. Evaluate $y(\cdot+j)$ at $t-i$ for $0\le i,j\le R$. The matrix is triangular with constant nonzero diagonal, so the $R+1$ translates are independent, a contradiction. Reflection handles the other endpoint. Our known word supplies $n+D\ge R$ consecutive zeros. Thus $x$ stays Boolean, and its ones give the required complement.

The symmetric-square dimension count is a standard idea for products of recurrent sequences. See [Rowland and Sistos Barrón](https://ericrowland.github.io/papers/Complexity_of_powers_of_a_constant-recursive_sequence.pdf). The result proved here concerns extension with specified boundary data. A shortest-period bound or existence of a different tiling does not give that conclusion.

## Why the quadratic scale is necessary

[WindowLower.lean](WindowLower.lean) proves `Atlas426.WindowLower.quadratic_obstruction`. For every integer $k\ge1$ set

$$
p=4k+1,\qquad q=3k+1,\qquad
F=\{0,3p\}+\{0,2q,4q\}.
$$

This six-point tile has diameter $D=24k+7$ and tiles with $6\mathbb Z$. Yet there is a prescribed patch of

$$
L=6pq-1-D=\frac{D^2-8D-9}{8}
$$

consecutive valid equations for which no global tiling can even retain all the occupied centers.

Write $\delta_r(t)=1$ if $r\mid t$ and $0$ otherwise. Consider the signed sequence

$$
x(t)=\delta_6(t)+\delta_{6p}(t-3p)-\delta_{6p}(t)
                 +\delta_{6q}(t-2q)-\delta_{6q}(t).
$$

The corrections telescope separately over the two factors of $F$. The positive pulses occur in residue classes 3 and 2 modulo 6. The negative pulses both occur at multiples of 6, coinciding exactly at multiples of $6pq$ because $4q-3p=1$. Thus $x$ is Boolean on $[1,6pq)$ and gives exact coverage on $[D+1,6pq)$. At $D$, the occupied centers $3p$ and $2q$ already give distinct representations with offsets $4q$ and $3p+2q$. No extension can remove this collision while preserving those centers.

For example, $k=1$ gives $F=\{0,8,15,16,23,31\}$ and 88 consecutive correct equations. This proves that no subquadratic test works uniformly for prescribed patches. The optimal leading constant is unresolved. The obstruction concerns the given centers. The same tile has a global tiling using other centers, so it provides no lower bound for deciding whether a tile admits *some* complement.

## An exact linear test for all additional tiles

Once $F\oplus B=\mathbb Z$, a finite set $G$ also tiles with $B$ if it gives unique coverage on **any $D+1$ consecutive integers**. The error $\sum_{a\in G}1_B(t-a)-1$ lives in the original span with at most $D+1$ generators. The triangular argument applies directly. This is sharp for each $D$, as witnessed by $F=\{0,\ldots,D\}$, $B=(D+1)\mathbb Z$ and $G=F\setminus\{0\}$. Coverage for $G$ holds on $1,\ldots,D$ and fails at zero.

The declarations `linear_test`, `linear_test_sharp` and `simultaneous` permit arbitrarily many secondary tiles, each with its own test interval. When testing against a finite patch, every center consulted in each secondary test must lie in the data that will be preserved.

## Connection to the ranked question

[Atlas404.lean](Atlas404.lean) combines the extension with the [existing global T2 proof](Atlas426.lean). Its `finite_window_T2` returns the unique agreeing completion and every mixed cyclotomic divisor required by T2, for all finite nonempty collections of different prime labels and all positive exponents. Restricting any global tiling to the first $W(D)$ sites recovers the literal ranked statement in `atlas404`.

The global implication is due to [Jitendra Prajapati](https://arxiv.org/abs/2609.22280). The [earlier successful replay](https://github.com/Svyable/500/actions/runs/49146734059) predates these extensions. The local theorem does not give an independent proof of the global cyclotomic step. No historical priority claim is made.

## Verification

Run `bash novel/426-coven-meyerowitz/check.sh /path/to/fresh/pinned/donor` with the [pinned source and Mathlib cache](README.md). It rebuilds the T2 closure, the finite results and both T2 endpoints, checks their axiom reports, and runs [check_window.py](check_window.py). The Python program separately tests all 174,762 normalized positive-diameter masks paired with binary initial words through diameter 9, and verifies thirteen instances of the obstruction. These computations are independent checks. Neither is used as a proof premise.

## Exact Atlas endpoint and optimal equal-size test

[ProofAtlas #404](https://www.proofatlas.ai/open-problems/) asks for T2 necessity.
In Sharp.lean, `atlas404_indexed` quantifies over every positive length m,
every injective list of primes and every list of positive exponents.
It uses the actual integer representation relation. A family of length
zero is excluded, as its product would give Φ₁ = X − 1, which cannot
divide a nonempty mask with positive value at 1. The proof transports
Jitendra Prajapati's unrestricted necessity theorem through the finite
window argument. This is a verification of prior work.

For a fixed tiling F ⊕ B = ℤ, put D = max F − min F. For any finite
signed set G, write c(t) for the number of pairs in G × B summing to t.
Double counting gives

    ∑_{a ∈ F} c(t − a) = |G|.

Indeed, each b in G contributes the unique representation of t − b by
F and B. Hence c is identically r if and only if |G| = r|F| and c
equals r on any one run of D consecutive sites. Subtract r from c.
The resulting homogeneous equation propagates the run of zeros at
both endpoints, since the coefficients at min F and max F are one.
The statement includes D = 0. No period or diameter of G enters.

For r = 1 this tests the same complement exactly. At every D ≥ 1,
take F = {0,…,D}, B = (D+1)ℤ, and G = {−1,1,…,D}. The cardinalities
agree, and 1 through D−1 have unique representations. Zero has none.
Thus D is optimal for consecutive samples with known cardinality.
The counting and sharpness arguments use no global T2 theorem.
