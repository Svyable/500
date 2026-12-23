See [Freedom.md](Freedom.md) for the extension to arbitrary probabilities on both parity branches.

See [Joint.md](Joint.md) for the combined comparison with arbitrary position-dependent probabilities and phases.

See [TwoLabels.md](TwoLabels.md) for the two-label Lean bound and the separate four-table comparison.

See [EdgeMeans.md](EdgeMeans.md) for the joint comparison with 256 probabilities and arbitrary u-dependent phases.

See [Refined.md](Refined.md) for the later end-to-end bound and [UPhase.md](UPhase.md) for the separate phase comparison.

# C89c · Optimizing the sign-split family for monochromatic K₆

A small parameter improvement for [Tao’s C89c](https://teorth.github.io/optimizationproblems/constants/89c.html) gives

$$
C_{89c}\le f(1602777017/3696014295)
<0.740687762935215567873273\cdot 2^{-14}.
$$

In units of the random-coloring density $2^{-14}$, the improvement over G. Du’s exact bound is $4.87764735596957\ldots\times 10^{-14}$. The construction is unchanged. The new parameter **minimizes this family’s density among all rational probabilities with denominator at most $2^{32}-1$**. Its normalized loss against the real minimum is less than $2.21\times 10^{-43}$. Other graphons remain unrestricted by the optimality calculation.

**Verification scope.** [Bound.lean](Bound.lean) verifies the polynomial comparison, rounded bound and 32-bit optimality. [count.cpp](count.cpp) supplies the polynomial by an exact enumeration, and [verify.py](verify.py) checks the handoff and the continuous error estimate with rational arithmetic. The enumeration, the calculus argument and the passage to Ramsey multiplicity are external to Lean. This is a computer-assisted bound with a formal optimization step. Historical priority has not been established.

## Construction and attribution

The 32-direction cut comes from [Jacob](https://github.com/Jac0xb/c89c-ramsey-k6-lean/tree/7fbd2cd272f753e1a41c5f5f7a98fe24b89738ce). We use [A. V. Parmar’s sign split](https://github.com/avp1598/c89c-ramsey-k6/tree/cd0b303dc2371606359651f13a026dac4ee12cb5) with variable edge probability $q$. Parmar used $49/113$ and [G. Du](https://github.com/math-optimization-problems/c89c-ramsey-multiplicity-k6/tree/834b98b2b97ec83816a40ba15d0d753ff7e23a72/upper-bound-lean) used $183/422$. Both exact values are reproduced by the checks. The orbit reduction is related to Parmar’s verifier. Here Gaussian elimination counts the compatible labels directly, followed by a histogram of all split-bit assignments. Prepared with OpenAI Codex.

Choose each vertex label $(u,v,w,a)$ independently and uniformly in $\mathbb F_2^3\times\mathbb F_2^4\times\mathbb F_2^3\times\mathbb F_2$. For an edge let $du,dv,dw,da$ be the coordinate differences, interpreted as bitwise XOR. Write $v=\sum_{i=0}^3 2^i v_i$. Define

$$
 Q(v)=(v_0\lor v_1)\oplus(v_3\land\neg v_2),\qquad F=\{1,3,6,14\}.
$$

For $d\in F$ use this phase table.

| $d$ | $1$ | $3$ | $6$ | $14$ |
|---|---|---|---|---|
| $\psi(v,d)$ | $v_1$ | $0$ | $v_1\oplus v_2\oplus v_3$ | $v_1\oplus v_2$ |

Each functional annihilates its direction, so either endpoint may be used for $v$. Color edges independently conditional on the labels. The red probabilities are as follows.

* If $dw\ne0$, use $Q(dv)\oplus\langle du,dw\rangle$.
* If $dw=0$ and $dv\notin F$, use $Q(dv)$.
* If $dw=0$ and $dv\in F$, use $q$ for $da\oplus\psi(v,dv)=1$, and $1$ otherwise.

Call the probability that six independent labels yield a monochromatic clique $f(q)$. For every $N\ge6$ the expected monochromatic density in the resulting coloring of $K_N$ equals $f(q)$ by linearity of expectation. Some coloring has density at most the expectation. Taking the limit gives the upper bound, including the contributions of repeated block labels.

## Exact count

Simultaneous translations set the first $u,w,a$ labels to zero. To translate all $v$ labels by $z$, also add $\ell_z(v)$ to the split bit at each vertex, where the linear functional $\ell_z$ takes value $\psi(z,d)$ on each $d\in F$. This exists since $F$ is a basis. The extra bit difference cancels the phase change. Consequently the first full label may be fixed to zero. The sample space has $2^{55}$ ordered tuples.

1. Group the $8^5$ remaining $w$ assignments by the linear automorphisms of $\mathbb F_2^3$ and permutations of the last five vertices. An inverse-transpose change to all $u$ labels preserves pairings. There are 26 groups. Count the multiplicity of every representative during enumeration.
2. On the $t$ edges with $dw\ne0$, a prescribed color $c$ requires $\langle du,dw\rangle=c\oplus Q(dv)$. Row reduction depends only on the $w$ assignment. If there are $h$ independent row dependencies, a compatible right-hand side has $2^{15-t+h}$ solutions with the first $u$ fixed. The code row-reduces with all 18 columns. Removing the first three columns leaves the rank unchanged since each removed column is the sum of its five counterparts.
3. Loop over the $16^5$ remaining $v$ assignments. Reject incompatible colors on the hard edges and try each of the 32 remaining choices of split bits. For red, a compatible assignment contributes $q^k$ if it uses $k$ fractional edges. For blue all edges in the last case must choose the fractional branch. The contribution is $(1-q)^k$. The fast path when there are no edges of the last case simply multiplies by 32.

Each histogram counts tuples of a given color and degree, so each nonnegative partial sum is at most $2^{55}$. Soft directions cross the parity cut $v_0\oplus v_2$, so at most nine of the fifteen edges can be fractional. The output is

| $k$ | Blue $B_k$ | Red $R_k$ |
|---:|---:|---:|
| 0 | 568560975872 | 704202670080 |
| 1 | 321336115200 | 321878753280 |
| 2 | 58148782080 | 73822371840 |
| 3 | 4411883520 | 11725701120 |
| 4 | 1462763520 | 165150720 |
| 5 | 65667072 | 0 |
| 6 | 86507520 | 0 |
| 7 | 0 | 0 |
| 8 | 1966080 | 0 |
| 9 | 1310720 | 0 |

## Why this probability

Let $P(q)=2^{55}f(q)=\sum_k(R_k q^k+B_k(1-q)^k)$. Write

$$
L=\frac{1602777017}{3696014295},\qquad
U=\frac{1219021375}{2811071272}.
$$

The script verifies $P'(L)<0<P'(U)$ and $P(L)<P(U)$. On $[0,1]$, $P''\ge2\mu>0$ with $\mu=R_2+B_2$. Hence there is one minimizing real probability between $L$ and $U$. The determinant of the two fractions has absolute value one and their denominators sum to $6507085567$. Any strictly intermediate fraction has denominator at least that sum. This proves 32-bit optimality by monotonicity on the two remaining intervals.

Lean checks the finite-denominator claim without using calculus. For $q=x/(x+y)$, the homogeneous polynomial called cost is $(x+y)^9P(q)$. On $q\le L$ put $t=x$ and $h=1602777017y-2093237278x$. On $q\ge U$ put $t=y$ and $h=1592049897x-1219021375y$. After clearing denominators, the difference from the candidate becomes a polynomial in $t,h$ with nonnegative coefficients in each case. Lean checks both identities by normalization and rules out the gap by integer arithmetic.

For real $q$ in the unit interval, integration of the curvature bound gives $P(q)\ge P(L)+P'(L)(q-L)+\mu(q-L)^2$. Completing the square bounds the possible improvement over $L$ in normalized units by

$$
 \frac{P'(L)^2}{4\mu\,2^{41}}<2.21\times10^{-43}.
$$

The script also brackets the unique stationary point in an interval of width $10^{-50}$.

## Reproduction

Run `bash check.sh` here with Lean 4.36.0, Python 3 and g++ supporting C++17. The proof uses Std only. The script runs the counter, checks the rational certificate with and without Python optimization, compiles Lean with warnings fatal, audits the axioms and replays the four exported declarations with the default kernel and Lean4Lean.
