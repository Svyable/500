# Pair tests that adaptively inspect the wiring

**Written result with exact arithmetic checks and finite Lean lemmas.** Use the same random ensemble, normalization, and six ordered projections as in [the fixed-test proof](FIXED-TESTS.md). This extends the obstruction to tests that receive some information about the realized system. It concerns the simultaneous smallness of the two first moments. It does not bound the size of arbitrary trifferent codes.

## Claim

Give a pair test both original words, the degrees and the copy labels. It may inspect a block by index, or name a variable copy to obtain the block containing it. A reply identifies the block and gives all 14 labelled copies in order and the entire permutation of nine symbols at each slot. Each next request may depend on all previous replies. The test has no other information about the realization, including any preprocessing, information from other pairs, or access to the retained set. Independent random coins are allowed. The budget below is per ordered pair, on every execution.

For either row of the table, for every sufficiently large feasible m, uniformly over degrees and tests,

$$
\max\{g^{4m}b_2,\ g^{8m}b_3\}\ \ge\ \exp(\epsilon m).
$$

| Base g | Distinct block budget per pair | ε |
|---|---:|---:|
| 1.162583219 | ⌊m / 250,000,000,000⌋ | 10⁻⁹ |
| 1.162585 | ⌊m / 50,000,000⌋ | 10⁻⁶ |

In particular every sublinear budget is eventually covered by the first row. No optimality is asserted for the two budgets. The construction at 1.162585135 uses the whole system.

## A comparison of transcript probabilities

Fix one of the two rounded triple witnesses from the fixed-test proof and one ordered projection. Use its exactly matched pair witness. Write P₃ for the unrestricted normalized triple law and P₂ for this pair law, each including the sampled system. Initially the original ordered pair has the same distribution under both laws by the orbit argument. Fix the pair and the coins.

In a given witness law, first condition on the original tuple. Sample the prescribed histogram of block types in uniform order. At each block sample uniformly a local tuple from Q with the specified state counts and no rainbow. Match the labelled copies to slots by independent uniform bijections within each equality state. Finally draw independent uniform slot permutations consistent with the prescribed labels. This is the exact conditional law. Indeed the number of compatible wirings is the product of the slot-state factorials, and the number of compatible choices of permutations is a product determined by the same totals. Both quantities are constant for the witness. Within a given histogram the number of local choices also stays constant under reordering the blocks.

Consider any possible transcript of t distinct blocks under P₃. Conditional on the original pair, the event specifying a deterministic transcript is precisely the specification of its t indexed block contents. This holds for queries by copy as well. The specified replies force all query choices, the locations of any copies used for queries, and the stopping decision. Repeated reads add no conditions. Thus we can bound the probability of this *fixed* specification without assuming that an adaptively selected block is uniform.

For **P₂**, every specified local pair lies in Q² because it came from the triple. Each of the 15 pair block types has proportion greater than 2 × 10⁻⁶ before rounding, as checked in fixed.py. The rounding and repair change the counts by a bounded amount. Even after t removals the fraction of each type among the remaining blocks is at least 10⁻⁶ for large m, since t/(D/14) ≤ 7/(50,000,000). Given a type, the required local pair has probability at least 1/N². Its equality states are compatible with the specified copies. Each successive required copy has probability at least 1/D. At least one input label is prescribed in each slot, so there are at most 8! choices of compatible permutation. Hence

$$
P_2(\text{transcript}\mid\text{pair})\ \ge  \left[10^{-6} N^{-2} (D\cdot 8!)^{-14}\right]^t.
$$

For **P₃**, condition further on the original third word and all transformed local triples. Every slot state has proportion greater than 0.06 before rounding by fixed.py. After bounded repairs and at most 14t removals each state still has at least D/20 copies available, since D ≥ 2m. The chance of each required copy is at most 20/D. At most two different labels occur in a slot, so there are at least 7! compatible permutations. Incompatible specifications have zero probability. The bound survives averaging over the extra conditioning,

$$
P_3(\text{transcript}\mid\text{pair})\ \le  \left[(20/(D\cdot 7!))^{14}\right]^t.
$$

The ratio is at most Kᵗ, where K = 10⁶ N² (20 · 8)¹⁴ < 2²⁰⁰. Both fixed.py and the Lean lemma `probe_factor` check this last inequality. Sum over terminal transcripts declaring the pair close and then over the common initial pair law. For budget r, the flagged fraction of each triple projection is bounded by 2^(200r) times its matched pair fraction.

## The loss after inspection

If one triple projection is flagged on at least a seventh of the triple law, its pair witness contributes a fraction at least 1/(7 · 2^(200r)) of its unrestricted mass. Otherwise the union of the six flags leaves at least a seventh of the triple law. This is the finite implication `Trifference.FixedTest.dominated`, with L = 2^(200r). It takes the probability comparison as a hypothesis. All conditional counting and rounding above are written arguments.

At G = 1.162583219, each unrestricted scaled contribution is at least exp(2 × 10⁻⁹ m), as proved in FIXED-TESTS.md. Increasing G to g increases the exponent per variable by at least 4 log(g/G), which is greater than 6 × 10⁻⁶ for the second row by fixed.py. The cost of inspection is at most 200r in the log because log 2 < 1. For random coins, apply the bound to the sum of the scaled losses before averaging, then pass to their maximum. Including that factor of two gives

$$
\max\{g^{4m} b_2, g^{8m} b_3\}\ \ge\tfrac1{14} \exp\!\left((2\cdot10^{-9}+4\log(g/G))m-200r\right).
$$

The two inspection costs per variable are at most 8 × 10⁻¹⁰ and 4 × 10⁻⁶ respectively. Both leave strict slack over the claimed exponents for all sufficiently large m.
