# W4 and W5 — what pair distances miss

## W4. A strict counterexample to the quarter bound

Two menus have seven sites and 25 distinct plans each. The alphabet is
{0,1,2,3}. At every site, one symbol is unavailable. After the outage is
observed, choose a plan to minimize the number of matches with unavailable
symbols. The budget is the maximum of this minimum over all outages.

The two menus agree in the labelled frequency of every symbol at every
site and in the Hamming distance between each pair of named plans.
[Seven.lean](Seven.lean) gives the two exact budgets, 4 and 2.
The gap as a fraction of the number of sites is **2/7 > 1/4**.

### Construction

A plan concatenates two triples and a final flag. The triple lookup table is

| Index | A | B |
|---|---|---|
| 0 | 000 | 000 |
| 1 | 011 | 011 |
| 2 | 101 | 022 |
| 3 | 022 | 101 |
| 4 | 202 | 202 |
| 5 | 003 | 003 |
| 6 | 031 | 031 |

Use every ordered pair in {0,1,2,3,4}² except those in {3,4}².
Add (3,5), (3,6), (5,3), (6,3). The flag is 1 if either index
is 3 or 4 and 0 otherwise. All 25 resulting plans are distinct.
Swapping triples 2 and 3 preserves the block distance matrix. Those
indices have equal multiplicities in each position, so the swap
preserves all labelled site frequencies too.

The outage 0010011 hits every plan of A exactly four times.
For B, 0220221 hits every plan at least twice. The upper bounds
follow from the block argument below. Run `python3 verify_seven.py`
for a separate exhaustive check over all 4⁷ events in each menu.

## Extension to arbitrarily many blocks

**Hand proof, outside the Lean claim.** For every integer k ≥ 2,
there are two menus with distinct plans and the same two summaries
on 3k+1 sites whose exact budgets are 2k and k. Thus the supremum of
the normalized gap is at least 1/3. This argument allows the finite
alphabet to grow with k. It gives no upper bound of 1/3.

Use triples 0 through 4 above, calling indices 0,1,2 ordinary
and 3,4 exceptional. Use all k-tuples of ordinary indices and every
tuple with exactly one exceptional index and all others ordinary.
Append a flag indicating the presence of an exceptional index.
In each block, index 2 now has multiplicity
3^(k−1) + 2(k−1)3^(k−2), while index 3 has multiplicity 3^(k−1).

For each position add 2(k−1)3^(k−2) plans with a 3 there and a
filler 00j in every other position, using a distinct fresh symbol j
for each filler choice at that position. The flag is 1. This equalizes
the multiplicities. The position of the exceptional block and the
filler identify the added plan uniquely, even for k = 2. A filler has
the same distance to 101 as to 022, so the entire distance matrix
remains unchanged. The two-block family uses a different second filler
from the four-symbol Lean example.

**Lower bounds.** Against A, attack each block by 001 and the flag by 1.
Every ordinary or filler block scores two, each exceptional block one,
and the flag offsets the unique exceptional block. Against B, attack
each block by 000 and the flag by 0. Every block scores at least one.

**Upper bounds.** For A, some ordinary block and some exceptional
block each score at most two against any given triple. Choose all
ordinary blocks unless the flag attack is 0, in which case use one
exceptional block. For B, some ordinary block scores at most one
because the last two positions of 000, 011 and 022 can avoid any two
symbols. When the flag attack is 0 and some ordinary block can score
zero, use that saving to pay for the flag. Otherwise every ordinary
minimum is one. This forces the first attacked symbol in each block
to be 0. The exceptional triples 101 and 202 then avoid the first
symbol, and one of them matches at most one remaining symbol. Use
one such exceptional block to avoid paying for the flag. The other
flag attacks allow all ordinary blocks. These upper bounds need no
filler plans.

[family.py](family.py) checks the counts, distinctness, witness losses
and component identities for k from 2 to 6. It does not enumerate the
full outage space for the extended family.

## W5. Exact worst-case witness size

[Witness.lean](Witness.lean) treats p labelled plans and independent
outages of up to d symbols at each site, with 1 ≤ d < p. Each plan
has its own downward-closed family of acceptable sets of failed sites.
Every undamaged plan must pass. Failure means that some such rule works
on the old menu for every outage but fails on the new one.

A restriction keeps the same subset of sites in both menus. Sites
outside that subset never contribute damage. A witness on a restriction
may use a different rule or outage from the original failure.

The smallest universal witness bound is **ceil((p−1)/d)**.

- By liveComparison a failure needs a new attack hitting every plan
  that no old attack can simulate. Independent budgets make this a
  single critical site together with a covering attack.
- That site must hit at least d+1 plans. Otherwise listing their
  old options would simulate it. Group the remaining plans into
  batches of at most d and hit each batch at one other site.
  If the original instance has fewer sites, keep all of them.
- For sharpness the old menu uses p distinct options at every site.
  The new menu merges only the same two plans at every site. Attacking
  the merged option and d−1 others forces an impossible simulation.
  In total p−1 distinct new options must be hit to damage every plan,
  and n sites can hit at most nd of them.

The theorem concerns the worst case over menus. Particular failures can
have much smaller witnesses. No global outage constraint is assumed.

## Reproduction

Run `sh frontier.sh` here with the pinned Lean toolchain. The fresh
replay imports both results. The Python checks use only the standard
library. The research questions originated in the
[Snowball pilot](https://github.com/Svyable/snowball/blob/5cc367f334b465dd5c68eac303262e756f5d79eb/references/conjecture-lab.md).
No claim of historical priority is made.
