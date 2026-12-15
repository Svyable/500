# Erdős 1015 submission handoff (not submitted)

## Classical endpoint for Formal Conjectures

Burr–Erdős–Spencer, [Theorem 6](https://www.renyi.hu/~p_erdos/1975-35.pdf), gives the exact eventual maximum leftover for vertex-disjoint monochromatic copies of a clique in a red–blue complete graph. Different cliques may use different colours. The classical result and its Lean formalization are not new mathematics. Compare [the upstream statements](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1015.lean) to the four declarations in Compare.lean: `FCReference.Erdos1015.erdos_1015`, and its `.variants.linear`, `.variants.root`, and `.variants.upper`. Recheck the exact types against current upstream before making any links.

## Separate quantitative claim

Let D(t) = R(t,t), and H(t) be the least order at which the eventual exact formula holds at every larger order (including the threshold). For t ≥ 3, `Erdos1015.onset_ramsey_scale` proves D(t) ≤ H(t) ≤ P(t)D(t), with explicit P(t) of degree eight; `FCReference.Erdos1015.ramsey_scale` uses the separately elaborated FC definitions. In Growth.lean, `Erdos1015.onset_root_ratio` proves (H(t)/D(t))^(1/t) → 1. The root and log limit equivalences are also proved, without claiming either individual sequence converges. See README.md for the exact polynomial and related statements. These quantitative results are distinct from the classical eventual formula. The 1975 proof uses the threshold R(u,u), where u=(t−1)(D−R(t,t−1))+(t−1)(t−2)+1. [Bučić–Sudakov, Lemma 8](https://arxiv.org/abs/2108.11946) is related absorption for multiple copies in a single colour. Do not claim priority before completing the literature and registry audit.

## Evidence and remaining gates

- [Scale proof PR #146](https://github.com/Svyable/500/pull/146): head `72b88b223b408e6c1ae16da0f517807aa7e3c564`, [successful exact-head CI](https://github.com/Svyable/500/actions/runs/49456142261).
- [Growth proof PR #148](https://github.com/Svyable/500/pull/148): head `af3c74e0d5c5f306aaa608ccfa16cd5132581859`, [successful exact-head CI](https://github.com/Svyable/500/actions/runs/49457327826). Use that proof revision, Lean 4.36.0, and the pinned Mathlib dependencies. Run `bash novel/erdos1015-ramsey/check.sh` from the repository root (after obtaining the Mathlib build cache) and inspect the named axiom output, not just the workflow status. The PR reports leanchecker, Lean4Lean and standard-only axioms.
- Isolated Apache-2.0 snapshot [e255b1c](https://github.com/Svyable/500/tree/e255b1ceaf9aa9648ce830d943c9bbc66b032d52) now exists with six named Comparator endpoints and preserved Formal Conjectures notices. [Exact-head build and Comparator replay](https://github.com/Svyable/500/actions/runs/49540336394) are queued. Do not use the snapshot for submission unless verification succeeds and the remaining priority check is complete.
- Keep the classical proof link and the quantitative claim distinct. Link only confirmed registry IDs and check the current FC duplicate queue at filing; no Palomar ID or submission is asserted by this handoff.
