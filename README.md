# A finite 4√2 bound for trifferent codes from length 39

Let $C$ be a set of ternary words of length $n$. Assume that every three
distinct words take three distinct symbols together in some coordinate.
Write $\mu=|C|(2/3)^n$. For every $n\ge768$ the first two statements in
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
The second makes the strict bound directly available at length 768. The third
establishes the same strict bound for every $n\ge39$, using
[SizeMoment.lean](SizeMoment.lean) from [PR #59](https://github.com/Svyable/500/pull/59).
The three comparison targets are exported from [Solution.lean](Solution.lean).
The only placeholders are the statement slots in the separately compiled Challenge. The Solution does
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

The explicit remainder still starts at length 768. Only the strict leading bound starts at 39.
No priority, optimality, exact rate or lower bound is claimed.

## Reproduce

With Lean 4.36.0 available through elan, run `bash check.sh` from this
directory. With dependency caches populated use `bash check.sh --offline`.
Run `lake comparator --config comparator.json` on a host supporting
bubblewrap to compare all three declarations. Mathlib is pinned in the manifest.

## Verification and licence

This standalone snapshot contains the full proof. Select
`comparator.json` at the repository root. The project uses the
Apache License 2.0. The licence applies to this isolated distribution
and does not relicense the surrounding Atlas repository, external
dependencies or cited works.

The [development PR](https://github.com/Svyable/500/pull/48) provides the
review history. Its [verification job](https://github.com/Svyable/500/actions/runs/49168564159)
checked the original two-target package; the revised package has a separate exact-head replay. The workflow here runs the checks again from
the root. A successful local or GitHub run is distinct from registry
verification and registration.
