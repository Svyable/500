# Can a response menu safely replace another?

[W6 and W7](response.md) give a four-option loss gap above 47.4%, an exponential lower bound on roster size and sharp witness bounds under a shared outage budget.

[Follow-up W4 and W5](frontier.md) gives the seven-site counterexample and the sharp live witness bound.

A dispatcher sees which options are down, then chooses one of several
pre-approved plans. Each plan names one option at each site. Think of a
fallback supply route per depot. The labels stay fixed because different
plans may carry different service promises. The outage is observed exactly.

## Three conjectures and their verdicts

**1. Pairwise distances and exact option counts determine worst loss. False.**
Each column below is a plan, each row a site. One option goes down per site.
Loss is the number of sites at which the chosen plan uses the down option.

| Site | Menu A | Menu B |
|---|---|---|
| 0 | 0 0 1 0 2 | 0 0 0 1 2 |
| 1 | 0 1 0 2 0 | 0 1 2 0 0 |
| 2 | 0 1 1 2 2 | 0 1 2 1 2 |
| 3 | 0 0 0 1 2 | 0 0 0 1 2 |

Every labelled pair of plans disagrees equally often in both menus.
Every option has the same frequency at the corresponding site. Yet A needs
a loss allowance of 2 and B needs 1. Outage (0,0,2,0) gives losses
(3,2,2,2,2) in A. Lean checks all 81 outages for each upper bound and
a matching witness for each lower bound. With n independent blocks and a
separate plan choice in each block the exact additive costs are 2n and n.
This says nothing about blocks forced to use the same plan.

**2. Universal replacement has a local test. True for independent outages.**
At site i any list of at most d(i) options may fail. A policy specifies
an acceptable family of failed sites for each plan. Removing failures
must preserve acceptance. An empty family can disable a plan.

A new menu preserves every policy served by the old menu exactly when,
at every site, at least one condition holds.

- The outage budget is zero.
- All options used by the old menu fit in the outage budget.
- Whenever two plans share a new option they also shared an old one.

For necessity, if the new menu merges two previously different
options, spend one outage on that pair. Add distinct old options until
d+1 old options are represented. At most d new options suffice. The old
menu cannot match the damage. Give each affected plan a promise to keep
that site working and disable the other plans.

**3. The right comparison survives correlated failures. True globally.**
Every possible new damage matrix must be contained entry by entry in
some possible old damage matrix. To separate an unmatched matrix, require
each plan to escape at least one of its marked failures. If every plan must
be accepted undamaged, test only new matrices that hit every plan.
The distinction matters. With two plans sharing a new option and distinct
old options at one site, adding a third plan using a third option can keep
some plan undamaged in every single outage even though refinement fails.

An extra consequence is proved in Warning.partitionTest. If each plan
uses a distinct option at each site and one option may fail, test every
assignment of sites to plan labels. At least one label must accept its
assigned sites. Thus weighted caps, protected subsets and combinations
can use the same test. No independence of site probabilities is assumed.
Independence here means the set of allowed outages is a Cartesian product.

## Reproduce

Run these commands in this directory with Lean 4.36.0 and Python 3.

    sh check.sh
    sh frontier.sh
    python3 explore.py

[Warning.lean](Warning.lean) contains the general results.
[Example.lean](Example.lean) contains the counterexample and repetition.
[Audit.lean](Audit.lean) reports transitive axioms. The separate Python
implementation compares the local criterion to exhaustive simulation
for all pairs of four-plan ternary rows at budgets 0 through 3.
It is a diagnostic implementation with no formal refinement proof.

## Context and next questions

Related work includes [skirting sets](https://arxiv.org/abs/2602.01080)
for zero allowed matches and [K-adaptability](https://arxiv.org/abs/1706.07097)
for choosing a prepared response after uncertainty resolves. The questions
here concern comparison of fixed labelled menus across policy families.
These are independently formulated research questions. No priority claim.

- Can one decide the live comparison from small site subsets when only
  a bounded number of plans share any option?
- For equal per-site frequencies and all pair distances, how large can
  the additive gap be as a fraction of the number of sites? For four options
  the [lower bound](response.md) is now 9486/20009. Can one improve the
  general one-half ceiling using equality of the per-site frequencies?
