# What pair distances miss

## W6. The sharp gap is one half in the limit

Two response menus on **11 sites** each have 384 distinct plans. Both
list exactly the same count for every symbol at every site. All 73,536
distances between named plans agree. Yet one menu can be forced to lose
four sites, while the other can avoid every outage entirely.

More generally, for every k ≥ 1 the construction gives exact worst losses
2k and 0 on 4k+3 sites with just four symbols. The normalized gap
2k/(4k+3) beats 1/3 starting at k = 2 and approaches 1/2. The
[universal ceiling](#a-universal-ceiling) below matches the limit.
Whether any finite pair attains 1/2 is a separate question.

### The four-site table

Each row is one label. The two words give that label's choices at four
sites in the two menus. The table is in [HalfBlocks.lean](HalfBlocks.lean).

| Label | A | B | Use |
|---|---|---|---|
| 0 | 1100 | 0103 | Ordinary or background |
| 1 | 0033 | 1030 | Ordinary or background |
| 2 | 1030 | 0130 | Ordinary or background |
| 3 | 0103 | 1003 | Ordinary or background |
| 4 | 0310 | 2300 | Ordinary or background |
| 5 | 2001 | 0011 | Ordinary or background |
| 6 | 0220 | 2333 | Ordinary only |
| 7 | 3002 | 1111 | Ordinary only |
| 8 | 1313 | 3200 | Marked only |
| 9 | 2131 | 0022 | Marked only |
| 10 | 0011 | 2010 | Background only |
| 11 | 2300 | 0301 | Background only |

### Plans and outages

Choose a tag t from 0, 1, 2, 3. Both menus use exactly the same labels
and the same final three symbols.

- An ordinary plan uses any of rows 0 through 7 in each of k blocks.
  Append ttt.
- A marked plan chooses one block, uses row 8 or 9 there, and uses a
  background row in every other block. Append 00t.

There are 4(8ᵏ + 2k·8ᵏ⁻¹) plans. One can recover the label of every block
and read t at the last site, so there are no duplicate plans.

For B, each of the 256 possible four-site outages misses some ordinary
row completely. For A, some ordinary row always loses at most two sites.
Choose the responses independently and take t absent from the three
attacked tag symbols. This gives upper bounds of 0 and 2k. Against the
all-zero outage, every ordinary or background A row loses exactly two
sites. A marked row loses none, but its first two tag sites both lose.
Thus A's lower bound is 2k.

### Why the summaries coincide

All twelve rows preserve every pair distance. Concatenation adds these
distances and both menus append the same tag to a given plan.

For counts, fix one block. Among ordinary plans and plans marked
**here**, each of rows 0 through 9 occurs 4·8ᵏ⁻¹ times. In rows 0–5,
each consecutive pair has matching counts. In rows 6–9 every symbol
appears once in each column of each menu. Plans marked **elsewhere**
use the balanced background pairs (0,1), (2,3), (4,5), (10,11) here.
The formal proof constructs an involution for each site, including the
switch between an ordinary plan and a plan marked here. An involution
only needs to preserve the symbol at the chosen site.

### What Lean checks

[Half.lean](Half.lean) uses the same flat words and agreement count as
the upper bound in [Family.lean](Family.lean). `Warning.Half.Realized`
requires a complete duplicate-free roster, two injective menus, every
site count and every agreement, and both exact minimax costs.
`Warning.Half.breakThird` gives the eleven-site result.
`Warning.Half.half_is_supremum` proves both directions of the bound
and beats every nonnegative rational below 1/2 at arbitrarily large
lengths. This answers [Snowball W6](https://github.com/Svyable/snowball/blob/main/references/conjecture-lab.md)
and determines the W4 supremum, even if larger finite alphabets are allowed.

Run `python3 check_half.py` for a separate enumeration. It checks all
4,194,304 outages in **each** eleven-site menu using bit sets of actual
plans, then swaps two labels to test that the distance check detects
the change. The general proof uses no Python output.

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

[Family.lean](Family.lean) proves that for every integer k ≥ 1,
there are two menus with distinct plans and the same two summaries
on 3k+1 sites whose exact budgets are 2k and k. Thus the supremum of
the normalized gap is at least 1/3. The alphabet stays fixed at four symbols.
The construction above improves this lower bound.

**The Lean construction.** Start with a ternary word of length k.
At positions carrying 2, allow three possible kinds of label.

- Leave the entire word unchanged.
- Mark one such position i and replace the 2 there by 3 or 4.
- Choose two distinct such positions j and i and one bit. Replace the
  2 at j by 3. At the remaining positions carrying 2, write a 6 at i
  and a 5 elsewhere. Toggle 5 and 6 at a fixed pivot in these remaining
  positions if the bit is set. The pivot depends only on the original
  word and j.

The flag is zero only for unchanged words. Replacing every index above
2 by 2 recovers the original word. In the last case the 3 identifies j.
Away from the pivot there is either a unique 6 locating i or none,
in which case i is the pivot. The pivot value then recovers the bit.

At any position j carrying 2, pair an unchanged word with the label
changing j to 3. Pair a single mark elsewhere with the corresponding
two-mark label using j and the bit encoding the old choice of 3 or 4.
Leave the other labels fixed. This involution precisely swaps the local
multiplicities of indices 2 and 3. The final flag is compared using the
identity permutation. See Warning.Third.frequencies, equalCounts and
family. The theorem cofinal proves that every rational threshold below
one third is exceeded at arbitrarily large sizes.

**Equivalent counting argument for k ≥ 2.** Use triples 0 through 4 above, calling indices 0,1,2 ordinary
and 3,4 exceptional. Use all k-tuples of ordinary indices and every
tuple with exactly one exceptional index and all others ordinary.
Append a flag indicating the presence of an exceptional index.
In each block, index 2 now has multiplicity
3^(k−1) + 2(k−1)3^(k−2), while index 3 has multiplicity 3^(k−1).

For each position add 2(k−1)3^(k−2) plans with index 3 there.
Fill the other m = k−1 positions with different strings from {0,1,5,6}^m
using 5 or 6 at least once. There are enough strings because

    4^m − 2^m = (3+1)^m − (3−1)^m ≥ 2m·3^(m−1).

The odd terms in the binomial expansion are positive and the first
one suffices. These plans are distinct from the original plans and
each other. They equalize the multiplicities of indices 2 and 3 at
each position. The flag is 1. Triples 003 and 031 each have equal
distance to 101 and 022, so every labelled distance is preserved.
For k = 2 this gives exactly the Lean example.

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

## A universal ceiling

Warning.Third.ceiling and halfGap hold for arbitrary positive alphabet
sizes, even if the two alphabets differ. Write a and b for the exact
worst losses of menus A and B on n sites with equal labelled distances.
Fix any plan p and attack B with p's own symbols. A plan q escapes with
at most b matches, so A's plans p and q agree at most b times too.
An outage forcing at least a matches against both A plans can score
at most n plus their number of agreements in total. Thus 2a ≤ n+b.
Reversing the menus gives 2|a−b| ≤ n. This argument does not need
frequency equality. The four-symbol family above makes this upper bound sharp.

## Why a fixed distribution cannot explain the gap

[Moments.lean](Moments.lean) uses a different order of play. Before seeing
the outage, choose a rational distribution over the labels of menu B.
An attacker sees that distribution, but does not see the realized label.
If A can force at least a matches, some attack taken from B's own rows
forces at least **a − 3n/16 expected matches**. The hypothesis needed
to transfer this bound is just equality of all labelled distances.
A nonempty list, allowing repetitions, represents the distribution exactly.

To see where 3/16 comes from, fix a site. Let m be the number of list
entries and let t,u,v,w be the counts of the four symbols in A, with
t counting the symbol used by the attack. Write C = t²+u²+v²+w².
Completing four squares gives

    16 m t ≤ 16 C + 3 m².

Indeed four times the slack equals
(8t−5m)² + (8u−m)² + (8v−m)² + (8w−m)².
Summed over sites, C counts total ordered pair agreements, including
self-pairs. The same sum therefore occurs in B. Averaging over attacks
given by the rows of B proves the claim.

For any gap greater than n/3 between costs a and b, every such fixed
mixture incurs expected loss greater than b + 7n/48 against some
attack. This does not limit the dispatcher who sees the outage first.
It rules out certifying a W6 example by one fixed mixture with a small
loss against every outage.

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
replay imports all the results. The Python checks use only the standard
library. The research questions originated in the
[Snowball pilot](https://github.com/Svyable/snowball/blob/5cc367f334b465dd5c68eac303262e756f5d79eb/references/conjecture-lab.md).
No claim of historical priority is made.
