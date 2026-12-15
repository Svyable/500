# A finite 4√2 bound for trifferent codes

## Adaptive linear correction (new proof candidate)

Let `mu = |C| (2/3)^n`. The new endpoint `Trifference.adaptive_linear_saving` proves

    n mu^2 + saving(n) mu < 32

with saving equal to 101/10 for n<20, 12 for 20<=n<40,
16 for 40<=n<70, and 20 for n>=70. This more than doubles the
previous uniform coefficient 5 in #87. It is a finite refinement
inside this project, not a claim about the best exponential rate.

For k<=floor(n/3)+1 retain the positive weights max(k-4,0) in the
projection estimate, and discard the rest. The negative weights
are paid globally by the already certified pair-agreement budget:
76 M^2 + M 2^n / 4. The resulting necessary inequality is

    (A(n)-76) M^2 + ((31/4) 2^n-B(n)) M <= 8 3^n,

where A sums binom(n,k) (k-4)/3^k and B sums binom(n,k)(k-4)
over 4<=k<=floor(n/3)+1. For each 20<=n<120 the threshold
table picks a single cardinality incompatible with this inequality.
Heredity excludes every larger code, even without monotonicity
of the quadratic. For n<20 use exact integer cardinality thresholds
and the existing shifted moment with six rational support lines.
For n>=120 use the geometric error coefficients bounded by 2,
giving (n-18) mu^2 + 30 mu <=32. A contradiction with
n mu^2 + 20 mu >=32 follows from mu>=5/9.

Independent replay also checks the classical nine-word length-four
linear code (a,b,a+b,a+2b) over F3. It gives equality at uniform
linear coefficient 98/9, so any uniform strict coefficient must be
less than 98/9. This is a concrete ceiling, not a proof of optimality
of 101/10. The ceiling is replayed in Python, not a Lean endpoint here.

Sources: `Uniform.lean` (#87, f7bc77a91f64c710898d8c339947d1f0aa17eadf),
`PairBudget.lean` (#81), and the grouping/recurrence from #69
(bf75aee6068cca6185e673b8a2edaf562e3f3623).
All new proof declarations are audited, and the package runs Lean
kernel replay plus normal and optimized Python. Original Comparator
targets and the isolated registry snapshot remain unchanged.
No priority or asymptotic-rate claim.

[SizeMoment.lean](SizeMoment.lean) proves the strict leading bound for
**every length at least 39**. For a subset of size $k$, charge the
two geometric errors at $k/2$ and pay $512(1/8)^k$ for the small
subsets after factoring out the squared code size. Summing the
first moments gives the new coefficients $5/14$ and $3/8$. For
$n\ge39$, dropping the nonnegative defect gives
$(n-26)\mu^2 + 24\mu \le 32$. If $n\mu^2\ge32$, this forces
$\mu\ge12/13$, which already violates the last inequality at 39.
This strengthens the cutoff in this project. It does not improve the
exponential rate or assert an optimal cutoff. The new theorem has
separate axiom and kernel checks. The original Comparator targets and
the isolated submission branch are unchanged.


See [Sharpness](Sharpness.md) for a separate extremal result on the
maximum number of simultaneously extendible triples at a single mask.
The additional Lean modules have their own axiom and replay checks.
The two Comparator targets below concern only the size of a code.

Let $C$ be a set of ternary words of length $n$. Assume that every three
distinct words take three distinct symbols together in some coordinate.
Write $\mu=|C|(2/3)^n$. For every $n\ge768$ the two statements in
[Challenge.lean](Challenge.lean) give

$$
\mu \le \frac{4\sqrt2}{\sqrt n}-\frac{16}{n}
          +\frac{48\sqrt2}{n\sqrt n},
\qquad \sqrt n\,\mu < 4\sqrt2.
$$

Taking a largest code gives the same inequalities with $|C|=T(n)$.
The first estimate has a numerical remainder at a specified threshold.
For example, at $n=768$ it gives $\mu\le 65\sqrt6/768-1/48$
where the leading term alone is $\sqrt6/12$. No linear structure,
minimum distance, numerical oracle or classification of codes is assumed.

## What the comparison checks

The public statements quantify over the code and spell out the
three-word condition. The first multiplies both sides by $n\sqrt n$.
The second makes the strict bound directly available. The proof of both
is in [Solution.lean](Solution.lean). The only placeholders are the two
statement slots in the separately compiled Challenge. The Solution does
not import it.

## Proof

For each ternary mask $q$, call it a hole if no codeword differs from it
everywhere. Let $Z$ count holes and let $d_q$ count positions where a pair
of codewords agrees with the mask precisely at that position. Such pairs
can occur only at holes. Set $A=\sum_q d_q$ and
$L=\sum_{q\text{ hole}}|d_q-4|^3$.

1. [Geometry](Geometry.lean) and [Conflict](Conflict.lean) analyze the
   six contacts on three directions. Repeating a two-coordinate pattern
   forces the two alternate masks to have degree exactly three.
   [Packing](Packing.lean) charges ordered triples of directions to these
   masks, proving $16A+L\le64Z$.
2. For a coordinate set $I$, let $B_I$ count ordered distinct pairs that
   agree on $I$. [Census](Census.lean) counts the pairs with weights
   $|I|$ and $1$. Subtracting four times the unweighted count eliminates
   $Z$ and gives
   $\sum_I (|I|-4)B_I+L/8\le8(3^n-|C|2^n)$.
3. [Projection](Projection.lean) bounds collisions from below by
   $|C|^2/3^{|I|}-|C|$ and treats negative weights separately.
   [FiniteBound](FiniteBound.lean) sums the errors and completes the
   square. For $n\ge768$ one obtains
   $n(((n-16)\mu+16)^2-32(n-8))\le1$.
4. Put $s=\sqrt n$ and $r=4\sqrt2$. Since $1\le512$ the square estimate
   implies $s((n-16)\mu+16)\le r(n-4)$. Multiply by $n$ and use
   $256s\ge192r$ to obtain $s(n\mu+16)\le r(n+12)$ after cancelling
   $n-16>0$. Finally $16s>12r$ gives strictness.

## Provenance and scope

- [Bhandari and Khetan, §3](https://arxiv.org/pdf/2611.33212v1)
  developed the six-word configuration and the half-power saving.
- The [3 December 2026 Agentic Information Theory note](https://github.com/gokhanmergen/agentic-information-theory/blob/a23f0409429968c282919a89ebc9b1982f35cec7/attempts/list-decoding-zero-error-capacity/2026-12-03-codex-scheduled.md)
  states the extension obstruction and the terms $4\sqrt2/\sqrt n-16/n$
  with an asymptotic remainder. We credit that source for these claims.
- The seven modules from Base through FiniteBound reproduce the relevant
  [Svyable/500 development](https://github.com/Svyable/500/tree/dea727a8e9b0c833e7bc67f7601e1ac6925d1451/novel/399-contact-moments)
  byte for byte, renaming its Solution to FiniteBound. They contain the
  cubic stability estimate, signed projection argument and rational
  square inequality. This package derives the explicit real bounds and
  separates their statements for comparison.
- A [13 December literature update](https://github.com/gokhanmergen/agentic-information-theory/commit/37fc69c7deb4ef867082f8c641862b150bf48258)
  reports a [preprint by Girardi, Della Fiore, Lami and Dalai](https://doi.org/10.5281/zenodo.25136973)
  giving a strict exponential saving. That result would be asymptotically
  stronger. It is neither used nor independently verified here.

The scope is a finite upper estimate with an explicit range and error.
No priority, optimality, exact rate or lower bound is claimed.

## Reproduce

With Lean 4.36.0 available through elan, run `bash check.sh` from this
directory. With dependency caches populated use `bash check.sh --offline`.
Run `lake comparator --config comparator.json` on a host supporting
bubblewrap to compare both declarations. Mathlib is pinned in the manifest.

## Palomar preparation

The project directory is the intended root of an isolated snapshot.
Submitting the entire atlas would include unrelated Lean files and would
require a licence covering the whole repository. Use only the extracted
project for the registry. The comparison path at that root is
`comparator.json`.

Until a release licence is selected, the provenance file is a template
named `formalization.yaml.in`. A release must contain `formalization.yaml`
with the approved SPDX identifier, the matching full root licence and a
public commit pinned by its full hash. A successful development build
does not imply Palomar verification or registration.
