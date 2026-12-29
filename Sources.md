# Research record

Scope review on 29 December 2026. Repository snapshots were searched for overlap, reusable mechanisms and owner activity. Only the regular-resolution theorem here was built for this project. The earlier sources are cited for context, without claiming a fresh independent replay of their theorems.

## Why this question

- [Kunisky, arXiv:2111.02974v1](https://arxiv.org/abs/2111.02974v1), Theorem 4.1 and §4.4, defines the optimization problem and supplies the read-once comparison. The journal paper is [SIAM Journal on Discrete Mathematics 37 (2023)](https://doi.org/10.1137/22M149819X).
- [Zhang, release v1.0.0](https://github.com/mxym/math/blob/4125fda312d324f279ffd66aa74ee08e90d2db75/KuniskyEffectiveDepthCounterexample.md) and [Ercan, v1](https://hexagonmath.org/pdf/2612.05323v1) rule out claiming the general counterexample again. Ercan §5 directly suggests separating fair independent choices from consistent routing. On a regular tree the two laws agree. The width bound is enough for our upper estimate, but proving realizability of the extremal family requires a genuine tree.
- [Tao directory 24a](https://github.com/teorth/optimizationproblems/blob/493c2489c7ae6dd56f355bd0479dca263d648c72/constants/24a.md) lists [Du's Palomar record v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000125&version=1) on the ordinary discrepancy constant. That comparison concerns a different quantity. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjectures/Wikipedia/KomlosConjecture.lean) states the unrestricted existence problem.
- [Project 100](https://github.com/Svyable/100/tree/9b93d78056e631d4fa0536d7d0d342b693353d73) has a [live reservation for sharp weighted two-sparse signing](https://github.com/Svyable/100/issues/390#issuecomment-8191187957). The row budget using the largest two entries does not give the Euclidean-column threshold, and a bound for one dual certificate cannot fill that implication. This work uses a different target and leaves the reservation untouched.
- [MathEconLib](https://github.com/matheconlib/matheconlib/tree/2c0d693ea541630ad2179f0624014a202db31c18), [Physlib](https://github.com/leanprover-community/physlib/tree/b0285e50a1a074bc7e65040a1772118d915379a3) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/86a7ffcbd04e98a316f7523317958f80e70c04fc) were screened. Matching or Hall arguments do not account for the square-root loss from many rare labels. No economic or physical assumption is used. The build uses the release Mathlib pin, not the surveyed tip.

## Other targets and existing work

The direct Erdős Problems pages were unavailable to the retrieval tool. The [data mirror](https://github.com/teorth/erdosproblems/blob/b3337ebac10945fd38acbd00db8a40ec67a26244/data/problems.yaml) and [canonical Lean statements](https://github.com/google-deepmind/formal-conjectures/tree/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjectures/ErdosProblems) distinguish the original questions from variants. Status fields may lag research branches.

| Target | Reason to leave with its current line of work |
|---|---|
| [934](https://github.com/Svyable/500/tree/8fdbd105fc97de9fe3faf7061c082090949d0028) | The 27 residual frames were already assigned. No attempt here to rederive that count. |
| [460](https://github.com/Svyable/erdos-460/tree/e5401aee779de76ae179358f172bccf5b6cd9151) | Separate density estimates do not rule out simultaneous losses at the same endpoint. The joint endpoint problem is already being pursued. |
| [650](https://github.com/Svyable/erdos-650/tree/6b6d678c4545102425a22a0e0932117bcca8937c) | The original window and the open 3N variant differ. See [van Doorn, Li and Tang](https://arxiv.org/abs/2603.28636) and the repo's variant work. |
| [539](https://github.com/Svyable/500/tree/97773622a0a88217ba2a89244c603592f5014628) | The cofactor lower bound and [upper envelope](https://github.com/Svyable/500/tree/6822816bbee000a85392a6717602a669215c0825) are active. No repeat of the lower-bound audit. |

[Development baseline](https://github.com/Svyable/500/tree/4ab536b09c1cd4027d1d9ae2f8721eccd10d5194) · [split proof](https://github.com/Svyable/500/tree/c675e4f8a0ee38d52d1046c8d06ff31202a5d466/research/regular-resolution) · [split proof CI](https://github.com/Svyable/500/actions/runs/52573034899)

The standalone snapshot uses the [Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/248e2df9927bb3af9d2c7f6fa92f31b62dbd559f/CONTRIBUTING.md), the [submission workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8) and the [template](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6) for metadata and the Apache license. Its CI preflight is advisory. No request for registration was sent.
