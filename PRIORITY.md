# Priority review, 13 December 2026

**Recommended claim.** Over every field of odd prime characteristic $p$, one can
place each of $p+1$ bases in dimension $p+1$ irrevocably on arrival to make
every column a basis. The opponent may adapt to earlier moves. The offline
statement extends to $p=2$. The uniform online statement is the best
candidate for a new result. Priority is unconfirmed.

## What distinguishes the result

The mathematical test for overlap is a single square, each labelled occurrence
used once, arbitrary bases over *every* field of characteristic $p$, dimension
$p+1$, and a move before the next row is disclosed. Each row can have its
own order, and the player sees vector coordinates. A rank oracle alone gives
less information.

* [Onn (1997)](https://doi.org/10.1080/00029890.1997.11990616) supplies the
  classical signed determinant framework. [Drisko (1997)](https://doi.org/10.1006/aima.1997.1623)
  establishes signed Latin-square nonvanishing in order $p+1$ over the
  integers. [Bollen and Draisma, Theorem 2.2](https://arxiv.org/pdf/1312.5953)
  give immediate online placement when the full imbalance survives in the field.
  This already covers the dimensions in question in characteristic zero.
* The arithmetic distinction is essential. For even $n=p+1$, reducing the first
  row and first column preserves the row-and-column sign. Each reduced square
  accounts for $n!(n-1)!$ squares. Thus the full signed count is
  $n!(n-1)!R_n$, where $R_n$ is the signed reduced count. Even when
  $R_n$ is nonzero modulo $p$, the full count has a factor $p^2$.
  Even after fixing the first row, the factor $(n-1)!=p!$ remains.
  A nonzero coefficient over the integers therefore fails the classical
  sufficient test in this characteristic. The new step in this proof is to
  isolate a nonzero completion after a suitable **second** permutation.
* [Ercan, arXiv:2612.11136v1, Theorems A and B](https://arxiv.org/pdf/2612.11136)
  treats rank $p$ in characteristic $p$ with prescribed marks and a universal
  last basis. For rank $r=p+1$ the next-prime online theorem uses characteristic
  zero or a prime $q>r$. Its prime-rank clause cannot apply since $p+1$ is even
  and greater than two. The marked technique was an inspiration.
* [Ercan, arXiv:2612.11180](https://arxiv.org/abs/2612.11180) includes
  twofold placements, notably the offset $h=2$ in rank $p+h-1$ where the
  hypotheses of the corresponding bound hold. Its Theorem C can allow omitted
  and repeated labels. The regular-matroid results impose another restriction.
  None of those arguments supplied the single-use online conclusion here.
* In the offline theorem, [Chan (1995)](https://www.sciencedirect.com/science/article/pii/0012365X94000713)
  covers rank three and [Kirchweger, Scheucher and Szeider (SAT 2022)](https://doi.org/10.4230/LIPIcs.SAT.2022.4)
  cover rank four for arbitrary matroids. The offline cases $p=2,3$ have
  prior art. [Uyar's rank-five report](https://aixiv.online/abs/2612.03914)
  concerns another rank and describes revealing the last two vector bases
  together. Its certificates were outside this audit.

## Internal chronology

The times below are Git commit timestamps in UTC on 13 December 2026.
They identify the progression within this repository. They do not establish
first public disclosure or priority against other authors.

| UTC | Record | Scope |
|---|---|---|
| 02:41:55 | [3cab5ff](https://github.com/Svyable/500/blob/3cab5ff8fc5a90ac63c4ed5ad7e1ac9b2dacb94d/novel/atlas-finite/RotaMarks.md) | Written odd-prime argument, with three initial bases seen together and partial Lean evidence. |
| Before #31 | [PR #21](https://github.com/Svyable/500/pull/21) | Rank six in characteristic five, with a three-row start. This special case has earlier Lean evidence in the project. |
| 19:22:54 | [e9cd030](https://github.com/Svyable/500/commit/e9cd0306895f4abf35c36864d5404e0f0b4e1556) | Odd-prime family with the three-row start. |
| 19:28:09 | [20fa67b](https://github.com/Svyable/500/commit/20fa67ba6ede504de794173115f6ca21c9ba7e21) | Rank three and the offline finite-rank interface. |
| 19:59:17 | [9b4d58d](https://github.com/Svyable/500/commit/9b4d58d06a6b941bd62f69c7c4b03c7da08b673f) | Sign obstruction and immediate placement when $4$ does not divide $p+1$. |
| 20:09:59 | [fad6e37](https://github.com/Svyable/500/commit/fad6e378eeb51eb3769305fc4473321bef8e8bc3) | Ordered three-position tests for $p\ge5$. |
| 20:14:15 | [dadd99a](https://github.com/Svyable/500/commit/dadd99a6cfc919597643877a1d0997d4ebc90d0e) | Characteristic three and the empty-board theorem for all odd primes. |

## Scope of the search

I checked the cited papers and records, searched the web and arXiv full text for
online Rota, prime successor, characteristic $p$, rank four, rank six and Latin
counts, and searched for related registry and GitHub records. I also checked
the [upstream FC file](https://github.com/google-deepmind/formal-conjectures/blob/dafc97c41c5b3807281840878d096534769e7876/FormalConjectures/Wikipedia/RotaBasisConjecture.lean)
and Rota pull requests. No earlier match to the uniform online claim was
identified. This search cannot exclude an unindexed preprint, an equivalent
reformulation, private work or a consequence of another theorem. Kernel checks
establish the formal implications only. No independent peer review or general
matroid solution is claimed.

## Merge evidence

| Pull request | Exact head replay | Exact merge replay | Lean4Lean declarations |
|---|---|---|---:|
| [#31](https://github.com/Svyable/500/pull/31) | [20fa67b](https://github.com/Svyable/500/actions/runs/49153390568) | [2147166](https://github.com/Svyable/500/actions/runs/49177392796) | 21,167 |
| [#40](https://github.com/Svyable/500/pull/40) | [dadd99a](https://github.com/Svyable/500/actions/runs/49158288557) | [66a3ac1](https://github.com/Svyable/500/actions/runs/49177747310) | 21,428 |

Both checks use `leanchecker` and `lean4lean` on the exported proof dependencies.
The two merge counts overlap. Neither count measures the number of new theorems.
