# Finite divisibility-flow cut and greedy-owner transfer

**Initial candidate, unverified until exact focused hosted CI passes.** This is an elementary finite bookkeeping certificate, not a cutoff or divergence proof.

Let E be positive integer vertices, A⊆E primitive, U the multiples of A within E, W=U\A, and f a supplied transfer table supported on strict proper-divisor edges. With I/O its incoming/outgoing sums, L the flow from W into E\U, s arbitrary signed supply and d demand, the proposed identity is

    Σ_U s = Σ_A d + Σ_A(s+I−d) + Σ_W(s+I−O) + L.

The local certificate d+r≤s+I on A and O+r≤s+I on W gives Σ_A d+Σ_U r+L≤Σ_U s. For nonnegative transfers, dropping L gives the finite surplus inequality. The example has signed supply 5, selected demand 1, closure surplus 3 and leakage 1. The chain {2,4} carries a single unit from 4 to 2 and meets its local max conditions, yet selecting both wants two units; this isolates the primitive assumption.

The native actual Erdős 460 finite greedy model is pinned at b8239c46c9c78dba60356739499300e62af9ea51. Its pairwise coprime nonunit translates are primitive (and pure-prime deadlines give actual selected owners in them). Its proper selection removes 1, so the same cut certificate can bound actual properWeight when the supplied local demand is the shifted weight 1/(n−m). At n=9 the actual anchored scan contains translates 7 and 5, whose offsets 2 and 4 violate primitivity. The raw translated selection also contains 1. Neither a uniform new flow certificate for this weight nor a lower divergence bound has been supplied.

## Source and scope

Mark Kim, *The sharp cutoff for the Erdős sum of a primitive set*, Dec 28, 2026, [Hexagon preprint](https://hexagonmath.org/2612.10552): indexed p.1 reports B*=9 and a weighted deficit on A and its multiples; §2 pp.3–4 derives finite/infinite flow inequalities, §4 p.8 passes boundary inflow to a limit, §5 p.8 constructs low-region support, §6 p.10 retains surplus on the high multiples, §7 pp.14–16 verifies interval and finite network enclosures, and §8 p.16 reports the sharp-side lower bound. Direct PDF open was inaccessible; indexed primary pages and [author's repository](https://github.com/marik-11/primitive_set_cutoff/tree/0b1134cc9e1bce0e92fbe8c490144d7bda0f2ba7) describe those mathematical claims and checks. No full analytic or numerical proof verification performed. No license for the donor program was confirmed, and no donor program, table, prose or source code was copied. Zenodo reference 10.5281/zenodo.25725038 was inaccessible in the source check.

The earlier [Alexeev et al. May 2026 paper](https://arxiv.org/html/2605.00301v1), Theorem 1.1 and §10.1, proves an asymptotic bound and describes divisibility cut arguments; the [Math Inc Lean development](https://github.com/math-inc/Erdos1196/tree/02fba13be7487cc51315f68d8fa7ef277633d3c8) is Apache-2.0 and formalizes the earlier bound only. Neither is claimed to establish Kim's sharp cutoff in Lean. No copy of protected source. This independently written identity is an elementary formalized accounting mechanism, not a claim of mathematical novelty.

Native #460 scope checked Finite, GreedyScan, PrimeCapacity, ElementaryCharge and WeightedDivisorBudget at the exact pin. Those existing results control admissibility, owner timing, injective prime charges and weighted incidence budgets; this candidate is instead the exact cut slack/leakage transfer. Native modules are imported, unmodified, under the donor repository's MIT license. The proof source here is Apache-2.0 as in the 500 repository. AI-assisted.

The focused workflow verifies exact source and native dependency blobs, warning-fatal candidate compilation, named standard-only axioms and separate target-module kernel replay. The native Finite module imports Mathlib, so its actual import closure requires the pinned full Mathlib cache; no unrelated Erdos460 default/analytic build is requested.
