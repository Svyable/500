# A parameter refinement for the Ramsey multiplicity of K₅

For each N ≥ 5 there exists a symmetric two-colouring on N vertices
whose proportion of monochromatic five-subsets is at most

    1479930580034159311782759689592341997779299
    / 897591605798862997810880929895110252953600000
    ≈ 0.0016487794342918464.

This gives the same upper bound for the limiting minimum, [Tao's C89b](https://teorth.github.io/optimizationproblems/constants/89b.html).
The gain over the exact [Nutz2026] fraction is about 1.526525 × 10⁻¹³.
This is a small parameter refinement of an existing construction.
Historical priority is unverified.

## Reproduce

In this directory, with Lean 4.36.0 and Python 3.10+, run

    lean -j4 -s65536 -o K5.olean K5.lean
    python3 verify.py

The standalone Lean file requires only Init. The theorem
`ErdosC89b.k5_upper` uses increasing five-tuples, counting each set once,
and checks all ten edges. The denominator is the same count with the
predicate constantly true. The proof averages over random block assignments
and edge colours. The theorem `ErdosC89b.beats_nutz` compares the two
fractions by integer cross multiplication. The limit inference is informal.

## What changed

The 256-block base comes from R. Pinho. The 512-block lift, sign rule,
counting identities and original formalization are by nütz (@cybergenesis621).
[K5.lean](K5.lean) adapts [Proof.lean at 9b2c625](https://github.com/cybergenesis621/erdos-c89b-k5-ramsey-lean4/blob/9b2c6257a68686e9c51cd38203d5d0e697dcd723/ErdosC89b/Proof.lean)
under the included Apache 2.0 license. The modifications were developed
with OpenAI Codex. We retain the masks and signs, change p from 299/457
to 2959103/4522860, keep amplitude 1−p, regenerate all affected counts,
and replace the final comparison. The fractional red probabilities after
lifting are 1 and 2p−1.

To see how the parameter was chosen, write t = 1−p. Counting by the
number of fractional edges gives the following density times 512⁵.

    32 (R(p) + B(t)) + 61440 t⁴ (−18432 + 10240 + 4096 t²)
    R(p) = 471859200 + 393216000 p + 401080320 p² + 94371840 p³ + 43253760 p⁴
    B(t) = 551550976 + 807403520 t + 369623040 t² + 65536000 t³ + 20971520 t⁴ + 2621440 t⁶

The first term counts base tuples. The correction comes from the 15
four-cycles on five labelled vertices, with 32 lift assignments and
128 base vertices per parity class. We approximated the stationary point
by a rational with denominator at most ten million. The optional script
checks both values exactly and bounds the remaining gain for this polynomial
by 1.76 × 10⁻³¹. Indeed if f″ ≥ m > 0, minimizing the quadratic lower
support at p gives f(p) − min f ≤ f′(p)²/(2m). This analysis concerns
only the displayed polynomial. Lean checks the witness directly without
assuming this polynomial, the numerical search, or optimality.

## Full matrix cross-check

With Python 3.10+ and a C++20 compiler, run

    g++ -O3 -std=c++20 -march=native recount.cpp -o recount
    python3 recount.py

This separate implementation enumerates nondecreasing five-block
multisets, including repetitions. The candidate mask keeps only blocks
whose incident edges to the prefix have nonzero probability. Each leaf
contributes 5! divided by the product of factorials of its multiplicities.
Thus each ordered tuple with nonzero weight is counted exactly once.
Grouping by the number of fractional edges and expanding the two colours
reproduces every coefficient without the Lean proof's orbit or four-cycle
reductions. Both implementations were prepared in the same session.
