# A finite 4√2 bound for trifferent codes

## Shortened-fiber signed moment (new candidate)

`ShortenedMoment.lean` replaces the uniform negative projection bounds at subset sizes two and three by the actual box budget of each shortened fiber. For a fiber fixing k symbols, at most 2^k 3^(n-k) masks avoid those prescribed symbols; every word belongs to 2^n boxes and each box has at most two codewords. Hence each fiber has size at most 2(3/2)^(n-k). Counting ordered distinct pairs gives coll(C,I) ≤ |C|(2(3/2)^(n-k)−1). Grouping the signed moment by subset size and keeping positive terms through floor(n/3)+1 yields a quadratic inequality with exact rational coefficients. The sixteen endpoint and derivative checks exclude the leading-bound violations at lengths 23–38, and the previous theorem handles n≥39. The same scalar argument fails at n=22. The endpoint `Trifference.four_sqrt_two_23` uses the actual unrestricted code, not abstract projection hypotheses. Exact-head CI pending; no new asymptotic rate or priority claim. `shortened.py` independently replays the rational arithmetic and all length-two code fibers.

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
