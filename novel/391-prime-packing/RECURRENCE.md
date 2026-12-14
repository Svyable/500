# Atlas 391 · A closed miss-rate criterion and recurrent windows

For a finite set of offsets $H$ and any target $P$ in the natural numbers, put
$D_P(H,x)=|\{t\in H:x+t\notin P\}|$. A set is admissible when it omits some
residue modulo each prime. Throughout this page, $x$ and the offsets are
nonnegative integers.

**Unconditional.** [Rate.lean](Rate.lean) identifies an exact rational threshold
from tests with arbitrarily small additive errors. [Cubes.lean](Cubes.lean)
and [Recurrence.lean](Recurrence.lean) give repetition with the same
pattern of gaps at arbitrarily large translates. An explicit admissible set
has 136,054 offsets in $[1,1763395]$ and exceeds the prime count by at
least 3,550. [Results.lean](Results.lean) combines these results.

**Conditional.** At a missed fraction of $1/39$, a prime-hit hypothesis would
force disjoint windows with **62** primes above the subadditivity bound,
recurring in Hilbert cubes of every finite dimension. No shift meeting
that hypothesis has been established here. The window width is fixed.
Neither the universal subadditivity question nor the version with both
variables tending to infinity is resolved.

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

## The finite certificate

| Construction | Width | Offsets | Prime count | Surplus fraction |
|---|---:|---:|---:|---:|
| [Summit](Summit.lean) | 515,619 | 43,725 | 42,707 | 2.328% |
| [Crest](emit.py) | 1,763,395 | 136,054 | 132,504 | 2.609% |

I used a shifted sieve on $[1,1763450]$, omitting the class of 833,085
at primes through 9,025. For larger primes, an empty residue costs
nothing. If a residue contains a single survivor, deleting that point
can simultaneously empty classes for several primes. I scored points
by these shared deletions, updated the singleton and two-point classes,
and trimmed the endpoints. This was a heuristic search. Verification
starts with the [12,669 omitted residues](omissions.txt), in increasing
prime order. These alone reconstruct the set.

[emit.py](emit.py) produces the Lean source for the data and the proofs.
The code uses [Bitmap](../015-prime-patterns/Bitmap.lean) and
[PrimeMask](PrimeMask.lean). The kernel counts set bits, checks that
no selected offset is zero or exceeds the width, and validates the
omission witnesses. A composite sieve together with the checked
omissions covers every index up to 136,054. Larger primes are automatic.
Lean proves $\pi(1763395)\le132504$. Two independent sieves give equality.

The theorem `Crest.loss` gives for **every** $k$ an admissible $k$-set
requiring at least $3550\lfloor k/136054\rfloor$ deletions to satisfy
all interval capacities $\max(1,\pi(w))$.
For the particular set above, [check_crest.cpp](check_crest.cpp) computes
the matching upper bound of 3,550 and checks that no subinterval has a
larger surplus fraction. This last calculation is **computational**.
It uses the endpoint recurrence from [interval capacities](../015-prime-patterns/FRONTIER.md).
For fixed right endpoint, moving left by $r$ positions adds $r$ points
and cannot lower capacity. This bounds the possible improvement in
the score and lets the checker skip ranges of endpoints. It separately
checks the 132,504 retained points against all interval capacities.

## Application to primes

In condition 1 above take $P$ to be the primes, $a=1$ and $b=39$.
This is the open assumption `Test39 e`. It allows $39D_P/k\le1+1/d$.
The rate theorem removes the error. At most
$\lfloor136054/39\rfloor=3488$ misses leave at least 132,566 primes.
This gives

$$\pi(x+1763395)\ge\pi(x)+\pi(1763395)+62.$$

[Consequences.lean](Consequences.lean) defines `RecurrentExcess` with
the cutoff and all quantifiers explicit. The stride is at least the
window width so all windows at one translate are disjoint.
`Crest.dichotomy` is unconditional. Either recurrent excess holds or,
for some fixed $d>0$, every sufficiently large size has an admissible
set in the restricted box with $39dD_P>(d+1)k$ at **every** shift.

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

From this directory run `bash recurrent.sh` with elan, Python 3 and a
C++17 compiler. It uses Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. To inspect the generated
module separately run `python3 emit.py Crest.lean`. It contains the
explicit bitmap, prime table, residue witnesses and reduction proofs.
The script builds in a temporary directory, treats warnings as errors,
checks the axiom reports for 16 declarations and replays their exported
dependencies with the Lean kernel and Lean4Lean.
