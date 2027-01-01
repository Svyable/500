# How much can two matched response menus disagree?

At each site exactly one of four options goes down. The dispatcher sees the
entire outage, then selects a plan. A hit is a site where the plan uses
the unavailable option. A menu's budget is the maximum over outages of
the minimum number of hits. A budget of zero guarantees an undamaged plan
for every outage.

## W6. The gap can exceed 47.4% of the sites

Two finite menus on **20,009 sites** have distinct plans, identical counts
of each option at every site, and equal Hamming distance for every pair
of named plans. Yet the first menu has budget **at least 9,486**, and the
second has budget **zero**. The supremum over all finite menus remains open.
The construction uses an exponentially large
roster. It is an existence result, with no claim of practical storage efficiency.

[The main theorem](Separation.lean) is `Warning.Matched.above474`.
Its `Separation` predicate includes a complete duplicate-free enumeration,
both injections, both summary equalities, and the response and forcing
statements defining the two budgets. The family works for any parameters
with 2t ≤ k passing the two capacity tests below.

### A small example to check by hand

| Plan | A | B |
|---:|:---:|:---:|
| 0 | 233 | 233 |
| 1 | 113 | 212 |
| 2 | 201 | 023 |
| 3 | 022 | 101 |
| 4 | 011 | 011 |
| 5 | 000 | 000 |

Only outage `003` forces a hit in A. B avoids all 64 outages.
[Six.lean](Six.lean) checks both budgets and both summaries for an exact
gap of one third. The larger construction uses different blocks.

### How the larger gap works

Each of k blocks contributes two sites. Extra sites carry a tag of length
r+1. Read the following rows as a lookup table for one block.

| Index | A | B |
|---:|:---:|:---:|
| 0 | 01 | 01 |
| 1 | 02 | 02 |
| 2 | 10 | 23 |
| 3 | 20 | 20 |
| 4 | 23 | 10 |

The two tables differ by exchanging 2 and 4. This preserves every pair
distance. An ordinary plan chooses any of indices 0 through 3 in every
block and any binary tag. In B, one can always avoid both unavailable
options using these four entries. There is also a binary tag avoiding every
tag outage. In A, outage `00` hits every ordinary block exactly once.

**Repairing the counts.** Add one marked plan for each ordinary plan and
each position i where it uses index 2. Put a 4 at i. The rest of the
marked plan must meet two conditions. Each other position must use 2 and
4 equally often across the marked plans, and each marked plan should use
very few 4s. The next two steps achieve both while keeping rows distinct.

1. Write the ordinary tag as one bit b and a remaining string of length r.
   Encode the k ordinary indices and the remaining r bits injectively as a
   length-k word with exactly t twos and t fours. The other letters are
   0, 1 or 3. Exchange every 2 with 4 when b is set. Then overwrite i with 4.
2. Store i, the bit b and the **original** encoded letter at i in the marked
   tag. This recovers everything lost in the overwrite. An ordinary word
   contains no 4, so the two classes are disjoint.

For a fixed block j pair each ordinary plan using 2 there with its own
plan marked at j. Fix all other ordinary plans. Pair plans marked away
from j by toggling b. This involution equates both labelled site counts in
block j. At tag sites use the identity, since the menus use the same tag
on each label. See [Matched.lean](Matched.lean).

**Counting the available words.** The required inequalities are

$$
10k \le 4^{r+1},\qquad
4^k 2^r (t!)^2 (k-2t)! \le k!\,3^{k-2t}.
$$

[Balanced.lean](Balanced.lean) counts the words by their first letter.
[Roster.lean](Roster.lean) turns a cardinality inequality into an injection
by taking the position of a word in a duplicate-free list. The proof never
materializes an exponentially large table.

**The loss.** An all-zero outage in A can miss only index 4 in each pair.
At most t+1 positions can have that index, even after the overwrite.
Thus at least k−t−1 hits are forced. Take k=1000, r=6 and t=54.
The capacity inequalities hold, giving 945/2007 > 47/100 in the smaller instance.
Reducing t to 53 or the number of tag sites to six breaks the respective
capacity test. These controls concern this encoding only.

The stronger instance takes k=10000, r=8 and t=513, giving
9486/20009 > 474/1000. Both integer comparisons are kernel checked.

### Why so many plans?

[GapBound.lean](GapBound.lean) gives an obstruction using just the
labelled distances. Write a and b for the two budgets, n for site count
and L for roster size. If b=0, then

$$L \ge 2^{\max(0,3a-n)}.$$

In particular, any such pair on 20,009 sites forcing 9,486 hits versus zero
requires at least **2⁸⁴⁴⁹** labels by `Warning.Gap.rosterFloor`.
[Numbered.lean](Numbered.lean) transports the menus and all outages to
numbered sites. `Warning.Matched.gap_and_size` proves the budget gap,
matching statistics and size bound together for the same pair. More generally, for natural d and h
with 3(a−b) ≥ n+d and b ≤ hd, the theorem `Warning.Gap.exponential` gives

$$L(4h+2)^d \ge (4h+3)^d.$$

The proof chooses a pair of plans agreeing at most b times in B.
An outage forcing a hits in A implies that any third plan has at least
3a−n−b total agreements with the two plans, counting shared sites twice.
The labelled distances transfer that constraint to B. Choose between the
two plans' options at each site to reduce the sum of exponential weights
over the roster. A cheap response must retain enough weight to force the
stated size bound.

## W7. A shared budget changes the smallest witness

Here the test is preservation of every downward-closed rule accepting
every undamaged plan. A strike disables one option at one site. Each menu
faces the same local cap d and shared cap K on total strikes. Restricting
to a subset of sites retains both caps. As in W5, labels may carry the
same plan and a restriction may use a different rule or attack.

For p ≥ 2 plans and positive caps, the **sharp universal witness size** is

| Local cap | Sites sufficient in every failure and necessary in some failure |
|---|---:|
| d = 1 | min(K, p−1) |
| d ≥ 2 | K |

Retain only sites where the failed attack spends a strike. For d=1 the
remaining pool covers every possible attack on those sites, so the
independent-budget theorem applies. For d≥2, make the new options constant
and split the old options at one distinguished site. Attacking all K sites
costs K but simulating it takes K+1 strikes. Every smaller restriction
admits a simulation. See [SharedCap.lean](SharedCap.lean) and
[SharedUnit.lean](SharedUnit.lean).

[SharedJoint.lean](SharedJoint.lean) gives the exact condition for existence
of a failure on n sites despite successful local simulations at cap min(d,K).

$$K < \min(n,K)\min(p,d,K).$$

The smallest case has two plans, two sites and both caps equal to two.
The new rows are `00,00` and the old rows are `10,00`. The first site costs
two strikes to simulate, the second costs one. If d must be less than p,
repeat a label to get three plans. At K=1 this example already fails locally,
and at K=3 the joint simulation succeeds.

## Provenance and verification

These are the [Snowball Conjecture Lab](https://github.com/Svyable/Snowball/blob/main/references/conjecture-lab.md)
questions W6 and W7. [Earlier work](https://github.com/Svyable/500/pull/650)
approaches one third and proves the general one-half ceiling. Its
site-dependent pairing argument inspired the marked-plan construction.
The new modules build on `Warning.liveComparison`, `Warning.Witness.upper`,
`Warning.Seven` and Lean 4.36.0 with Std. AI-assisted research and code
by Codex. No historical priority or external review is claimed.

Run `sh frontier.sh` from this directory with the pinned toolchain. It
runs the Python controls, builds with warnings as errors, audits the named
theorems in [Frontier.lean](Frontier.lean), replays each module and requests
a fresh replay of the combined imports. The independent arithmetic and
small-instance tests are in [check_response.py](check_response.py).
