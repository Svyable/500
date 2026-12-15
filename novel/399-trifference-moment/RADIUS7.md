# Exact replacement neighborhood around the 31-word T(10) seed

COMPUTATIONAL result, not a Lean upper bound on T(10). The explicit 31-word seed is the Agentic Information Theory Dec 7 2026 construction, already kernel-checked in TrifferenceMoment.lean. T(10) remains between 31 and 40 on the cited record (Kurz 2024 T(9)=27 and standard shortening). The finite search proves no 32-word code intersects this particular seed in at least 24 words, subject to the correctness of the executed C++ search. It does not classify 31-word codes or rule out 32-word codes elsewhere.

For every nonseed word x in {0,...,3^10-1}, build a graph on the 31 seed words: edge ij iff triple (x,seed_i,seed_j) has no rainbow coordinate. A deletion mask D is compatible with x iff D covers every edge. Enumerate all covering masks of size <=K by branching on the two endpoints of the first uncovered edge, then pad each completed mask to exact size K in every way. Collect the resulting eligible new words for every mask. If fewer than K+1, discard that mask. Otherwise recursively enumerate all K+1 distinct new words, rejecting a pair if any retained seed word makes a bad triple, and rejecting any bad all-new triple. Retained triples already pass. This covers every net-improving replacement of exactly K old words and K+1 new words. Testing K=0..7 covers intersection sizes 31..24. Any larger code meeting the same intersection threshold would contain a 32-word subcode still meeting it.

The packed two-bit digit equality mask uses one low bit per coordinate; a triple fails iff at every coordinate some pair agrees. Therefore the bitwise union of the three pair-equality masks is exactly the full 10-coordinate mask. No probabilistic assumption.

Executed local C++17 -O3 search:
K | candidates | nonempty deletion pools | eligible pools | maximum pool size
0 | 0 | 0 | 0 | 0
1 | 0 | 0 | 0 | 0
2 | 32 | 27 | 6 | 4
3 | 100 | 723 | 118 | 10
4 | 408 | 9383 | 762 | 20
5 | 978 | 78051 | 10203 | 26
6 | 2470 | 462553 | 71757 | 54
7 | 5712 | 2057865 | 465311 | 65

Every eligible pool exhausted, no improvement. The deepest attempted prefix is not an asserted exact maximum; pruning is only for the target cardinality. All seeds tested with the same normalized ternary encoding. The committed code adds a seed-validity check and restricts the tested K range. This is an independent reproducible search record, not a kernel-certified impossibility certificate. No novelty claim or registry action. The public exact T(10) gap remains open. Next attack should use a different seed or a genuinely global obstruction, not repeat the same small local replacement.
