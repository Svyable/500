# A finite 4√2 bound for trifferent codes

## Shifted bound at every length

[Shift.lean](Shift.lean) gives an unconditional inequality for every
trifferent set of ternary words, including length zero. Write
$\mu=|C|(2/3)^n$. The statement `Trifference.four_sqrt_two_shift` is

$$
\sqrt{n+2}\,\mu < 4\sqrt 2.
$$

This removes the short-length restriction on the leading bound and
strengthens its denominator. Use the minimum with sharper long-length
estimates where available. This does not lower the exponential base or
claim sharp short code sizes. The two prior Comparator targets remain
unchanged. The proof modules have their own axiom and replay checks.

### Counting argument

1. For an ordered pair of different words agreeing on a positions, sum
   $|I|-4$ over all subsets of those positions. The exact contribution
   is $(a/2-4)2^a$. Its minimum is $-64$, attained at six and seven
   agreements. Applying the existing signed moment gives
   $\mu\le1+8(3/4)^n\mu^2$. Four iterations starting from 2 suffice
   for lengths 13 through 29. [AllLengths.lean](AllLengths.lean)
   also proves the unshifted result independently of Shift.
2. At a coordinate, filter out each symbol in turn. Each word survives
   twice. Each filtered set has one fewer available rainbow coordinate.
   Thus $b_0=2$, $b_{j+1}=\lfloor3b_j/2\rfloor$ bounds the size of
   any family with j available coordinates. This suffices through length 10.
3. At 11 and 12, use the second lower bound $-4-10a$ on the same
   signed contribution. Suppose the code has M words. In a column with
   frequencies $m_i$ in $[l,u]$, the number of agreements including
   diagonal pairs is $\sum_i m_i^2\le(l+u)M-3lu$. Each frequency is
   at least $M-b_{n-1}$ by filtered deletion, so if each is at least l
   then each is at most $M-2l$. The signed moment implies

   $$
   8(M2^n-3^n)\le4M^2+10n((l+u)M-3lu).
   $$

   At length 11, $136\le M\le141$ permits $(l,u)=(42,57)$,
   contradicting this inequality. At 12, $197\le M\le211$ gives
   $(56,99)$ and the same contradiction. These intermediate caps
   only serve the uniform estimate.
4. For 30 through 41 use the coefficients of [Signed.lean](Signed.lean)
   with $\alpha\le8.3$ and $\beta\le5.69$. From 42 on use
   [SizeMoment.lean](SizeMoment.lean). If
   $(n-A)\mu^2+B\mu\le32$ with $n\ge A$ and a violation occurs,
   then $\mu\ge B/(A+2)$. Substitution contradicts
   $(n+2)B^2>32(A+2)^2$ in each range.

The pair regrouping is related to the
[agreement budget branch](https://github.com/Svyable/500/blob/18b2947aafce28a342c5008ed536c52f570d10ac/novel/399-four-sqrt-two/PairBudget.lean).
Here both signs are summed on the full agreement set before taking
a lower bound. The signed moment and prior credits below remain essential.
No historical priority claim is made.

Run `python3 shift_check.py` for independent rational arithmetic. At length 10 the rounded cap 94 and putative column counts 31, 31, 32 pass the affine inequality and violate the proposed shift of three. This only obstructs these scalar tests. It does not construct a trifferent code.

## Earlier estimates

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
