# Erdős–Kleitman matching numbers

## What Lean proves

Run `bash verify.sh` with Lean 4.36.0 and Python 3.10+ on PATH. This rebuilds in a temporary directory, checks the compressed integer certificates and their arithmetic, regenerates Upper.lean, and checks the theorem axiom lists. No Mathlib or external solver is needed for verification. The optional generate.py uses SciPy to search for dual certificates.

* **EK19.e19** in E19.lean proves **e(19,6) = 523672**. A family is a list of distinct natural masks below 2^19. A forbidden matching is a list of length six drawn from the family with unequal, bitwise disjoint masks in every pair. Zero is allowed. The same definition is used for both inequalities. No uniqueness claim.
* **EK19.e16, e17, e18** in Five.lean prove e(16,5) = 65116, e(17,5) = 130464 and e(18,5) = 261292. The files F16 through F18 contain the explicit source masks, paths and bit signatures. They use the same compression and obstruction checker, with 420, 608 and 852 disjoint groups respectively. All three include zero. The uppercase file names F16, F17 and F18 refer to ground sizes.
* **Kleitman.all_lines** in Lower.lean constructs the weighted families for every 2 ≤ ℓ < s. With n = 4s − ℓ and m = n − (ℓ−1), the exact size v satisfies 6(2^n − v) = 6 + 5m + m³ + 6(ℓ−1)(1+m). This counts missing subsets of weight at most three. The first term 6 + 5m + m³ counts, scaled by six, all subsets of up to three ordinary points. A missing subset with a special point can take at most one ordinary point. Packing checks each incidence column.
* **Kleitman.margins** in Tail.lean proves the cubic comparisons on all three infinite tails, including the eight two-partition transition cases. B is six times a binomial coefficient. The proof uses only integer arithmetic.
* **Kleitman.witness and short_witness** derive the strict counts for both witness branches from explicit incidence, triple matching and capacity hypotheses. In Second, a and b count additional missing fours with one and two points in the distinguished set. The final hypothesis is the expected number of missing blocks being at least one, with denominators cleared.

The **uniform upper bounds and uniqueness** in Proof.md are written arguments. The numerical comparisons alone do not prove them. In particular the triple matching theorem, the witness extraction, the random partition counts, and the no-witness analysis still require formal bridges. The 21 Python certificates are exact integer checks separate from the Lean proof.

## The 19-point upper certificate

Compression.lean adapts the existing E14 compression proof to a list of six pairwise separated masks. It preserves cardinality and the forbidden matching condition. For a shifted family, each of 616 groups supplies a missing mask. From each group the verifier follows six paths of at most four downward shifts. The six outputs are distinct and disjoint, so some source is missing. One group uses zero and the triple {8,10,16} in one-based labels. Groups can reuse a source internally, but no source occurs across groups. Blocks.lean proves this count using disjoint bit signatures modulo 22689. Hash collisions between groups would fail the check. Upper.lean provides the concrete proof terms, checked by kernel reduction. The search, weights, and grouping script are outside the trusted proof. The lower construction takes at least three points of a 17-point core and leaves two coordinates free.

## Independent priority check, 13 December 2026

The scope of the existing literature is broader than the earlier E14 note suggested. **The entire ℓ = 2 value line is known**, including 14 points.

* Frankl and Kupavskii, [Families with no s pairwise disjoint sets](https://arxiv.org/abs/1607.06122), Theorem 1(i),(iii), give ℓ = 2 for s ≥ 5 and s ≥ ℓm + 3ℓ + 3 in general. At m = 3 the latter covers ℓ = 3 from 21 and ℓ = 4 from 27.
* Frankl and Kupavskii, [Families of sets with no matchings of sizes 3 and 4](https://arxiv.org/abs/1701.04107), Theorem 1, give ℓ = 2 at s = 3,4 for **every** m. Substitution m = 3, s = 4 gives 15992. See also [Kupavskii–Sokolov](https://arxiv.org/abs/2605.04379), Theorem 3.
* [Kupavskii–Sokolov](https://arxiv.org/abs/2511.21628) cover n ≤ 3s. Their [fixed-offset paper](https://arxiv.org/abs/2605.00996), Theorem 1, treats n = ms + c for sufficiently large s depending on m,c. The 17-point core at n = 19 is the standard construction ignoring two coordinates. It already follows as a lower bound by doubling twice from Kleitman at n = 17.
* [Chi–Wang](https://arxiv.org/abs/2605.06389), Theorems 1.3–1.4, and [Chi et al.](https://arxiv.org/abs/2612.09792), Theorems 1.3 and 2.1, give asymptotic classification results. Their stated thresholds do not themselves certify s = 6. A search for the specific value and 3s+1 cases did not locate a prior explicit upper bound at (19,6). This does not establish priority.
* The written uniform argument uses [Frankl's three-uniform matching theorem](https://arxiv.org/abs/1205.6847) and Erdős–Ko–Rado. The remaining intervals to audit for earlier exact values are at most s = 4…20 for ℓ = 3 and 5…26 for ℓ = 4. These are screening ranges, not claims that all these cases were open.
