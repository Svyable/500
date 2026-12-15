# The exact fixed-spacing cutoff for {0,d,3d}

Let $d>0$ be even. Let $\ell$ be the smallest prime **not** dividing $d$ and put $k=\lfloor(\ell-3)/5\rfloor$. With the strict missed-fraction convention in [the universal test definition](CUTOFF.md), the answer is

$$
\boxed{\quad\theta(d)=\frac{2k+1}{5k+3}=\frac25-\frac1{5(5k+3)}.\quad}
$$

[Skew.fixed_iff](SkewFormula.lean) proves that $p/q$ is achievable exactly when $(5k+3)p<(2k+1)q$, for all positive $p,q$ and every permitted exponent schedule. This includes every $6\mid d$. No positive tolerance works at an odd spacing. The underlying finite hosts must omit at least one residue modulo each prime. The conclusion concerns forcing translates in arbitrary target sets. It does not assert that the primes supply the required shifts.

| Example spacing | First missing prime | Level | Strict cutoff | Smallest host attaining that deletion fraction |
|---:|---:|---:|---:|---:|
| 6 | 5 | 0 | 1/3 | 3 |
| 30 | 7 | 0 | 1/3 | 3 |
| 210 | 11 | 1 | 3/8 | 8 |
| 2310 | 13 | 2 | 5/13 | 13 |
| 30030 | 17 | 2 | 5/13 | 13 |
| 510510 | 19 | 3 | 7/18 | 18 |
| 9699690 | 23 | 4 | 9/23 | 23 |

In particular, the earlier 11-point construction at $d=2310$ gave $4/11$. The exact answer is $5/13$. A 13-point witness fits because the last point repeats residue zero modulo 13.

## The direct argument

Write $H_d=\{0,d,3d\}$. Let $\tau_d(W)$ be the fewest points whose deletion destroys every translate of $H_d$ inside $W$. The [finite criterion](Transfer.lean) requires a finite admissible $W$ with $q\tau_d(W)>p|W|$.

**Construction.** For $j\ge0$ write

$$
K_j(d)=d\big(\{0,1,\ldots,5j+1\}\cup\{5j+3\}\big).
$$

The code calls this set a hook. With $j=k$, primes up to $5k+2$ divide $d$. At a prime equal to the size $5k+3$, the first and last points coincide modulo that prime. Larger primes are automatic. Thus $K_k(d)$ is admissible.

For any indicator $f$ of deleted or absent sites meeting every triple of indices $i,i+1,i+3$, [hooked_bound](SkewLower.lean) gives

$$
2n\le 5\left(\sum_{i<n} f(i)+f(n+1)\right)+3.
$$

Discard two sites if at least one is marked. Otherwise the first two triple constraints force at least two marks in the first five sites. The final extra site stays in the shorter problem. Taking $n=5k+2$ forces at least $2k+1$ deletions. [optimal_hook](SkewFormula.lean) proves equality.

**Obstruction.** The first $\ell$ sites of any progression of step $d$ run through all residues modulo $\ell$. An admissible host therefore has no run longer than $\ell-1\le 5k+6$. Start at its least point and take the full run of $r$ sites, numbered from zero. Site $r$ is missing. Only the triple starting at $r-2$ can cross the missing site.

[SkewRun.lean](SkewRun.lean) selects the following deletions. The last column tells when to include the point after the gap in both the block and its deletion set.

| $r$ modulo 5 | Indices to delete inside the run, modulo 5 | Also delete site $r+1$ if present |
|---:|---|---|
| 0 | 0 and 1, except the initial site | Yes |
| 1 | 3 and 4 | No |
| 2 | 3 and 4 | Yes |
| 3 | 2 and 3 | No |
| 4 | 3 and 4 | No |

For $m$ deletions in a block of size $n$, one has $5m+1\le 2n$ and $n\le5k+6$. Rounding gives $(5k+3)m\le(2k+1)n$. Removing the entire block and iterating proves the upper bound on every finite host with this run bound, even if several residue classes modulo $d$ are occupied.

## The inverse and the forced witness

Fix $0<p/q<2/5$. Define

$$
j=\begin{cases}
0 & 3p<q,\\
1+\left\lfloor\dfrac{3p-q}{2q-5p}\right\rfloor & 3p\ge q.
\end{cases}
$$

[Skew.inverse](SkewInverse.lean) says **every prime up to $5j+2$ must divide $d$, and that suffices**. This describes all positive spacings. At exactly $1/3$ the minimum spacing is $210$. At exactly $3/8$ it is $2310$. At $2/5$ and above there are no spacings.

[Skew.finite_iff_hook](SkewRigidity.lean) proves a stronger statement with no admissibility assumption. For every finite $W$,

$$
\exists A\subseteq W,\quad q\tau_d(A)>p|A|
\quad\Longleftrightarrow\quad
W\text{ contains a translate of }K_j(d).
$$

The left side allows a subset because extra isolated points can dilute the ratio. In particular, every successful host contains this specific configuration. Every smallest successful host is a translate of it.

To see the extra step in the upper bound, suppose $K_{k+1}(d)$ is absent. A run has length at most $5k+8$. In the two extra lengths $5k+7,5k+8$, site $r+1$ must be absent too, or the last $5k+7$ points of the run together with it would form the forbidden set. Deleting residues 3 and 4 suffices. [without_hook](SkewUpper.lean) therefore gives the previous level's upper bound throughout. The construction supplies the reverse implication.

## Priority and replay

The ordinary covering density $2/5$ is classical. See Frankl, Kupavskii and Sagdeev, [Solution to a conjecture of Schmidt and Tuller on one-dimensional packings and coverings](https://arxiv.org/abs/2203.03873), Theorem 1, and the credits in [TRIPLES.md](TRIPLES.md). [FIXED.md](FIXED.md) gives the earlier general finite search. This argument uses the single missing prime and the shape of copies crossing one gap.

Searches covered three-point translate coverings, admissible prime tuples, bounded runs, induced-subset deletion ratios and indexed Lean sources. I found no matching least-omitted-prime formula or forced-witness theorem. These searches cannot establish priority.

Run `bash check.sh` for the Lean audit and independent replays. [check_skew.py](check_skew.py) separately computes the least hitting number by branching on a surviving triple and maximizes the resulting ratio over subsets. It tests all 1,048,575 nonempty subsets of 20 sites at unit spacing, plus 166,650 direct and inverse arithmetic comparisons. The experiment supplies no Lean proof dependency.
