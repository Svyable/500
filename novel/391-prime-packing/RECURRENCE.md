# Atlas 391 · One sequence for recurrent windows

For a finite set of offsets $H$ and any target $P$ in the natural numbers, put
$D_P(H,x)=|\{t\in H:x+t\notin P\}|$. A set is admissible when it omits some
residue modulo each prime. Throughout this page, $x$ and the offsets are
nonnegative integers.

[Crest.frontier](Results.lean) fixes **one sequence** of short admissible
sets before the miss rate is chosen. Its seed has 290,694 positive offsets
in a window of width 3,998,105. The guaranteed surplus over the prime
count is 7,677. Put $\rho=7677/290694$, about 2.641%.

* **Unconditional.** For each rational $u<\rho$, all sufficiently large
  sets in the sequence require deletion of more than a fraction $u$ of
  their points to meet every interval capacity $\max(1,\pi(w))$.
* **Conditional.** If the prime miss fraction on this sequence can approach
  $1/38$ or lower along arbitrarily large sizes, disjoint windows with an
  excess of at least **28** primes recur in Hilbert cubes of every finite
  dimension. At $1/39$ the excess is at least **224**.

No prime shift meeting this test is known here. Both subadditivity and
the variant with both arguments tending to infinity remain open. All
these recurring windows have a fixed width.

## Which tests give the exact rate?

Fix nonnegative $a$, positive $b$ and any function $e(k)$ tending to infinity.
No monotonicity is required. Let

$$F(k)=\min(k^2,k\lfloor\log_2 k\rfloor^{e(k)}).$$

The theorem `PrimePatterns.Selection.rate_iff` proves equivalence of the
following two statements for **every** $P$.

1. For every positive accuracy parameter $d$ there are arbitrarily large
   $k$ such that every admissible $k$-set $A\subseteq [1,F(k)]$
   has some shift $x\ge0$ with $dbD_P(A,x)\le dak+k$.
2. For every admissible $H$ there are arbitrarily large shifts $z$
   with $bD_P(H,z)\le a|H|$.

The first condition allows the size to depend on the accuracy, the shift
to depend on the set, and an error of $1/(db)$ in the missed fraction.
The second has zero error. Lean includes $d=0$ in the test, which imposes
no extra condition.

For the difficult implication suppose the second condition fails for
some nonempty $H$ of size $h$. Beyond some cutoff, every copy has
scaled cost $bD_P\ge ah+1$ by integrality. Use
[append_block](Templates.lean) with an empty prefix to translate $H$
to positive offsets. The [packing theorem](Blocks.lean) places
$m=\lfloor k/h\rfloor$ whole copies past the cutoff in one admissible
$k$-set. The [width bounds](Square.lean) apply at all sufficiently
large $k$ because eventually $e(k)\ge 2h+1$. At any tested shift the
scaled cost is at least $m(ah+1)$. With $d=2h$, the inequality
$d m(ah+1)>da k+k$ holds once $m>((2h)a+1)h$.
This contradicts the first condition at one fixed accuracy.

## Why the same pattern of gaps returns

Let $H$ be positive and let $T$ be **any** nonempty finite set of indices.
Take $q\ge\max H$ divisible by $(|T||H|)!$. The disjoint union of
$i q+H$ over $i\in T$ is admissible. Every prime up to the cardinality
sees the same omitted residue in each copy, and larger primes need no
check. Apply the exact rate to this union at an arbitrarily large shift.
Write $c=a|H|$. Bad copies cost at least $c+1$ each, so the number of
good copies is at least $|T|/(c+1)$. The formal strict bound is
$|T|<(c+2)|U|$. By finite pigeonhole, **one** subset $U$ of that size
works along arbitrarily large shifts. This is `TailRate.stencil`.

For each dimension $r$ and positive integer $D$, `cube_grid` builds a
finite nonempty test set $T$ in which every subset of density greater
than $1/D$ contains an $r$-dimensional Hilbert cube. For the induction
take $m=2D$ columns, each a separated translate of the smaller grid
for density $1/m^2$. More than twice as many marks as rows give a pair
of columns sharing more than $1/m^2$ of the rows. Indeed a row with $s$
marks contributes at least $s-1$ pairs. Apply induction to those common
rows and take both translates of the same cube. The strict separation
in `Cube.split` proves all $2^r$ vertices distinct.

Applying this with $D=c+2$ gives `TailRate.cubes`. Given $r$ and a
minimum stride, there are one stride $q$ and one cube $S$ such that
for arbitrarily large $z$, **every** $z+iq$, $i\in S$, is a good
shift for $H$. In particular the stride and the shape of $S$ are fixed
before the cutoff is specified. The construction does not prescribe
the exact gaps.

## Reducing the test to one sequence

Fix a nonempty positive admissible seed $H$ and a growth schedule $e$.
[Selection.single_rate](Sequence.lean) chooses one sequence $U_k$ of
admissible $k$-sets inside $[1,F(k)]$ for all sufficiently large $k$.
For **any** target $P$ and rate $a/b$, the following test suffices for
the cube conclusion for $H$.

$$\forall d,L\quad\exists k\ge L\quad\exists x\ge0\qquad
db D_P(U_k,x)\le da k+k.$$

Only $U_k$ is tested. In contrast, the earlier equivalence asks for
success on every admissible set in the box at the chosen size. The
conclusion here is specific to the seed. There is no asserted converse
from a prime-rich cube to the sequence test.

1. [Tower.lean](Tower.lean) enumerates the triples of dimension, density
   parameter and minimum stride. Starting with $H$, each stage repeats
   the preceding set along the next finite grid at a divisible stride.
   Every integer mean-cost bound on a stage descends to a translate of
   each earlier grid of copies of $H$. The key step is `Transfers.grid`.
   Sum the cost over the new coordinate **before** extracting the old
   translate. This forces the same shift across the new grid.
2. [Sequence.lean](Sequence.lean) packs many copies of a slowly increasing
   stage into each short box. At stage $n$ the extraction works for all
   integer mean bounds through $n$, with the extracted shift at least $n$.
   The number of whole copies absorbs the cost of an incomplete final copy.
   For a fixed earlier grid $A$, use $d=2|A|$ and integer cost $db$ per
   miss. The bound $da+1$ descends. The extra $|A|$ in total cost is less
   than one unit of $d$, so the grid meets the exact rate. The density
   and recurrence argument above now applies.
3. [SinglePrime.lean](SinglePrime.lean) turns this into a prime-count
   excess of at least $r$ whenever
   $a|H|+b(\pi(w)+r)<b(|H|+1)$. The strict inequality accounts for rounding.

This is an existence theorem. The stage cutoffs can be extremely large.

## What the interval constraints can force

For a nondecreasing unbounded capacity $c$, call a finite set legal when
each half-open interval $[l,r)$ holds at most $c(r-l)$ points.
[Selection.sharp_model](Model.lean) constructs one target $P$ whose every
finite subset is admissible and legal. Every admissible legal pattern has
translates contained in $P$ arbitrarily far out. At each finite stage the
Chinese remainder theorem aligns omitted residues. A gap wide enough to
afford the entire union protects intervals that touch both blocks.

For this same $P$, a positive admissible $A$ and any $a/b$, the following
conditions are equivalent.

* Deleting at most $a|A|/b$ points can make $A$ legal.
* Good shifts of $A$ recur in cubes of every dimension at arbitrarily
  large minimum strides.
* For every finite set of indices $T$ and lower bound $L$, some fixed
  $q\ge L$ gives arbitrarily large $z$ with all $z+iq$, $i\in T$, good.

One good shift already yields the necessary legal subset. For sufficiency,
repeat that subset at a large factorial stride along all of $T$. Short
windows touch at most one copy and longer windows can afford the union.
Completeness supplies arbitrarily large translates of this finite pattern.

At the level of **all** admissible patterns, the earlier box test on $P$
is equivalent to the interval inequality $b(m-c(w))\le a m$ for every
window of width $w$ containing $m$ points of an admissible set. This uses
[Intervals.ratio_iff](../015-prime-patterns/Intervals.lean). No target
obeying the same capacities can pass more rates. The specialization
`prime_envelope` uses $c(w)=\max(1,\pi(w))$. This target is artificial.

[Boundary.lean](Boundary.lean) applies the model in reverse. If arbitrarily
late $U_k$ could be made legal by deleting at most a fraction $a/b$, then
the model could realize these retained subsets. It would pass the
one-sequence test and force a legal thinning of the seed at the same rate.
The seed's full interval rules that out below $\rho$. This gives a single
cutoff uniform over all possible retained subsets at each fixed rate.
The endpoint $\rho$ is excluded and no limiting equality is claimed.

## The finite certificate

| Construction | Width | Offsets | Prime count | Surplus fraction |
|---|---:|---:|---:|---:|
| [Summit](Summit.lean) | 515,619 | 43,725 | 42,707 | 2.328% |
| [Previous Crest](https://github.com/Svyable/500/tree/0f694665002e3892b9a794de521e38f06ad21cba/novel/391-prime-packing) | 1,763,395 | 136,054 | 132,504 | 2.609% |
| [Crest](emit.py) | 3,998,105 | 290,694 | 283,017 | 2.641% |

The search started with a shifted sieve on $[1,3998533]$ omitting the
class of 1,955,000 at primes through 18,300. Of 293,623 survivors, 2,902
were removed by jointly selecting classes to empty for 1,941 further
primes. The search considered classes of up to four points and shared
deletions across primes. Trimming to $[237,3998341]$ and subtracting 236
left 290,694 points. This was a heuristic search. Verification starts
with the [25,285 omitted residues](omissions.txt), in increasing prime
order. These alone reconstruct the set.

[emit.py](emit.py) produces the Lean source for the data and the proofs.
The code uses [Bitmap](../015-prime-patterns/Bitmap.lean) and
[PrimeMask](PrimeMask.lean). The kernel counts set bits in blocks of
65,536. The lemma `weight_join` verifies both halves before adding their
counts. Lean checks the second bitmap against the computed sieve and
uses it to bound the prime count. The kernel also checks that
no selected offset is zero or exceeds the width, and validates the
omission witnesses. A composite sieve together with the checked
omissions covers every index up to 290,694. Larger primes are automatic.
Lean proves $\pi(3998105)\le283017$. Two independent sieves give equality.

The theorem `Crest.loss` gives for **every** $k$ an admissible $k$-set
requiring at least $7677\lfloor k/290694\rfloor$ deletions to satisfy
all interval capacities $\max(1,\pi(w))$.
For the particular set above, [check_crest.cpp](check_crest.cpp) computes
the matching upper bound of 7,677 and checks that no subinterval has a
larger surplus fraction. This last calculation is **computational**.
It uses the endpoint recurrence from [interval capacities](../015-prime-patterns/FRONTIER.md).
For fixed right endpoint, moving left by $r$ positions adds $r$ points
and cannot lower capacity. This bounds the possible improvement in
the score and lets the checker skip ranges of endpoints. It separately
checks the 283,017 retained points against all interval capacities.

## Application to primes

With $P$ the primes, the missed fraction in `PrimeRate U 1 38` may be
as high as $(1+1/d)/38$ at the tested size. The extraction above removes
the error. At most $\lfloor290694/38\rfloor=7649$ misses leave at least
283,045 primes, so

$$\pi(x+3998105)\ge\pi(x)+\pi(3998105)+28.$$

At $1/39$ at most 7,453 misses leave 283,241 primes. More generally every
rational rate strictly below $\rho$ forces at least one excess prime under
the corresponding sequence hypothesis.

[Consequences.lean](Consequences.lean) defines `RecurrentExcess` and also
proves the implication from the all-sets version `Test38 e`. Stride is at
least the window width so all windows at a given translate are disjoint.
`Crest.one_sequence_dichotomy` is unconditional. Either recurrent excess
holds or some fixed $d>0$ gives $38dD_P(U_k,x)>(d+1)k$ for every
sufficiently large $k$ and **every** shift $x$.

The earlier [1/43 theorem](Rich.lean) uses the fixed exponent 87,451.
The recurrent result uses an exponent tending to infinity. Both can be
compared on the common larger test domain $[1,k^2]$. No implication from
the older restricted hypothesis to the new one is assumed.

The context is the classical Hensley–Richards incompatibility between
prime tuples and prime subadditivity, discussed in
[Erdős #855](https://www.erdosproblems.com/855) and Gordon and Rodemich,
[Dense Admissible Sets](https://citeseerx.ist.psu.edu/document?doi=544010145f843904442c585e99f3057c93bee2b3&repid=rep1&type=pdf).
The numerical comparison is internal to this repository. No priority or
global optimality claim is made.

## Reproduction

From this directory run `bash recurrent.sh` with elan, Python 3.10+ and a
C++17 compiler. It uses Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. To inspect the generated
module separately run `python3 emit.py Crest.lean`. It contains the
explicit bitmap, prime table, residue witnesses and reduction proofs.
The script builds in a temporary directory, treats warnings as errors,
checks the axiom reports for 29 declarations and replays their exported
dependencies with the Lean kernel and Lean4Lean.
