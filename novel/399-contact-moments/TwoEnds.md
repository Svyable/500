# Atlas 399 · The exponential rate from both sides

The exact unrestricted rate remains open. The theorem [regular_strict](Regular.lean)
reduces a strict upper improvement to a class of codes with three simultaneous
properties. On the lower side, [lower_obstruction](Rates.lean) is unconditional.
[Margins.conditional_obstruction](Rates.lean) uses a separate counting hypothesis.
No priority claim is made.

For integers $a,b$ with $b>0$, `Bound free a b` means that some constants
$K,N$ work for **all** ternary trifferent codes $C$ at **all** lengths $n\ge N$,

$$|C| b^n \le K a^n.$$

This compares bases directly. On paper the infimum of such $a/b$ is
$2^{\limsup_n (\log_2 T(n))/n}$. A bound at the infimum itself need
not hold in general. The Lean statements use the quantified inequalities.

## Upper side

Let $\mu=|C|(2/3)^n$ and write $d$ for Hamming distance.
Call a code regular when all three conditions below hold.

1. All distinct words have $d>7n/50$.
2. For **every** ordered choice of four distinct coordinates, each of the
   81 patterns occurs between $|C|/82$ and $|C|/80$ times.
3. For **every** $x\in C$,

   $$\sum_{\substack{y\in C\\49n<100d(x,y)<51n}}2^{-d(x,y)}
        \ \ge\ \mu/100000.$$

[regular_iff](Regular.lean) proves that for every $a/b\ge 299997/200000$,
the unrestricted bound holds if and only if it holds for regular codes.
Consequently **some** base below $3/2$ works if and only if some such
base works for regular codes. A smaller base can always be relaxed to
$299997/200000$ before applying the equivalence. Proving an exponential
saving for this remaining class is open.

### How the conditions coexist

* [Puncture](Puncture.lean) ports the shared moment argument from
  [the distance reduction at ef47383](https://github.com/Svyable/500/tree/ef473837a4ab4764dc92db09b60dbabd7dd4d569/novel/399-projection-rank).
  It builds on [Mergen's support polynomial](https://www.gokhanmergen.com/agentic-information-theory/papers/trifferent-fourier-support-rank.pdf).
  Retaining a maximal separated subcode costs at most
  $\sum_{j\le 7n/50}\binom nj\le(5997/4000)^n$ words.
* [Window](Window.lean) weights the projection lower bound at size $k$
  by the minimum of $1$, $0.99512^n 1.02^k$ and $1.00512^n 0.98^k$.
  Write $\rho=0.99999$. Summation keeps at least
  $(1-2\rho^n)(4/3)^n$ of the uniform term. For a pair with $u$
  agreements outside the middle interval, summing over subsets of those
  agreements contributes at most $\rho^n 2^u$, including the diagonal.
* [Shell](Shell.lean) uses the earlier occupancy identity to bound the
  full ordered pair sum by $3|C|2^n$. Thus the middle sum of $2^{-d}$
  over ordered pairs is at least $|C|(\mu-7\rho^n)$. This applies to
  **every induced subcode**, including the set of words removed by
  repeatedly deleting a vertex of low weighted degree. The removed set
  has small internal mass. Applying the lower estimate to that set
  bounds its size. With a higher degree threshold, [strict_iff](Reduction.lean)
  gives a separate version with $\mu/8$ in condition 3 and no condition 2.
* [first_failure](Regular.lean) starts at the first length violating
  $|C| b^n\le K a^n$, with $K\ge10^6$. Expurgation and deletion leave
  $B$ with $|B| b^n\ge 0.99996 K a^n$. Restrict four coordinates to a
  binary box, then erase them. No triple can be separated there. If
  three or more words remain, projection is injective and trifferent.
  Minimality at length $n-4$ bounds the box size by $K(a/b)^{n-4}$.
  The same bound absorbs sizes 0, 1 and 2. Hence each box in $B$ has
  size at most $0.19755|B|$.
* [Balance](Balance.lean) recovers the count $N_z$ of pattern $z$
  from the box counts $H_q$ by
  $16N_z=\sum_q(-1)^{|\{i:z_i=q_i\}|}H_q$.
  Since $\sum_q H_q=16|B|$, a common upper bound $L$ for the boxes
  gives $|B|-5L\le N_z\le 41L/8-|B|$. This proves condition 2.

## Lower side

[Alteration](Alteration.lean) and [LowerRate](LowerRate.lean) work for
any finite rational distribution of pools. Let $N$ be expected size,
$P$ the expected number of unordered pairs with distance below $r$,
and $T$ the expected number of unordered triples with all distances
at least $r$ and no rainbow coordinate. For any rational
$0\le p\le1$ some pool contains a trifferent subcode of minimum
distance at least $r$ and size at least

$$pN-p^2P-p^3T.$$

The proof sums Bernoulli probabilities on the full powerset, then
deletes one word per surviving obstruction. A triple containing a
close pair is already covered by the pair deletions.

### Unconditional construction and its ceiling

[Construction](Construction.lean) uses the length-four inner encoding
$(a,b,a+b,a+2b)$ over the ternary field from the Körner–Marton
construction, also used in the [earlier Lean lower bound](https://github.com/Svyable/500/blob/ef473837a4ab4764dc92db09b60dbabd7dd4d569/novel/399-projection-rank/Lower.lean).
Different labels have distance three, and every three distinct labels
have a rainbow coordinate. For all $m$ there is a code of length $4m$
with

$$d_{\min}\ge\lceil0.3327(4m)\rceil,\qquad |C|\ge(5/27)(9/5)^m.$$

Use the entire pool of $9^m$ encoded words. A close pair agrees in at
least $1391m/2500$ blocks. Giving equal labels weight 10 and the other
pairs weight 1 costs $162$ per block. Since
$162^{2500}\le45^{2500}10^{1391}$, there are at most $45^m$ close
pairs. At most $225^m$ triples miss every rainbow, by counting ordered
columns with a repeated label. Take $p=5^{-m}/3$.
[Rates](Rates.lean) proves that any unrestricted bound must satisfy
$9b^4\le 5a^4$. This recovers the classical base with a simultaneous
distance guarantee.

There is a limitation independent of how the outer code is chosen.
[Ceiling](Ceiling.lean) proves for every trifferent subset of this pool

$$ |C|\le 9^{\lfloor m/2\rfloor}+9^{\lceil m/2\rceil}\le4\cdot3^m.$$

Split the blocks in half. Each word has a private projection on at
least one half. Otherwise two other words matching it on the respective
halves would form a triple with no rainbow. The resulting base ceiling
$3^{1/4}$ applies only to this construction family. No nonempty such
code with $m>0$ is balanced, since even the pattern 1111 is missing on
each aligned block.

### Conditional use of the strongest lower bound located

[Bhandari and Khetan, arXiv:2611.33212v1](https://arxiv.org/pdf/2611.33212v1)
obtain the lower base $g=1.162579$. Their Appendix A.3 reports uniform
strict margins $10^{-5}$ and $10^{-8}$ for the pair and triple
comparisons. The small gain below spends part of those existing margins.
It uses their construction and requires its counting estimates.

For $D=84k$, $m=31k$, $n=124k$, encode the accepted words of their
random system with the tetracode and use $r=\lceil9n/32\rceil$.
The following are the three inputs `Margins.Counts`.

$$
\begin{aligned}
 N &\ge (43589145600^6/9^{53})^k,\\
 P\big[g^{124}(1+84/10^5)\big]^k &\le N^2(84k+1)^2,\\
 T\big[g^{248}(1+84/10^8)\big]^k &\le N^3(84k+1)^6.
\end{aligned}
$$

The paper-to-Lean step is **external**. Equation (9) gives the expected
size. For the other two estimates, use the margins in the convex vertex
bound of Lemma 2.12, equation (20), and $e^u\ge1+u$ with $u=84/10^5$
or $84/10^8$. The paper's ordered counts dominate the unordered counts
here. Distances triple under the encoding, so its outer cutoff $3m/8$
corresponds to $9n/32$. The local enumerations, random incidence counts,
subdivision coverage and vertex certificates have not been replayed here.

For $k\ge10^{11}$, `Margins.lower_transfer` proves from those inputs
that some resulting code has size at least
$\tfrac12(1.1625790039)^{124k}$. The proof keeps a multiplicative reserve
$1+1/200000000$ per step of $k$ to absorb the polynomial losses.
`Margins.conditional_obstruction` derives
$11625790039b\le10000000000a$ from `Bound free a b` and the existence of
such pools for all those $k$. The latter premise, `Margins.Realized`,
is still open in this development. This is a conditional extraction
of precision, with no independent verification of the preprint's full
certificate.

Run `bash check.sh` as described in the [project README](README.md).
