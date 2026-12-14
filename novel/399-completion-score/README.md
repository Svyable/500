# A lower bound for trifferent codes

**Computer-assisted proof candidate.** See [the proof](PROOF.md) for the written argument. Atlas #399 asks for T(10), which remains open here. This package contains two constructions and a limit of a class of first-moment arguments. The published starting point is Bhandari and Khetan, [Constructions and Upper Bounds for Trifferent Codes](https://arxiv.org/abs/2611.33212), Theorem 2.1, §2 and Appendix A. The computations here were built separately.

| Base | Evidence |
|---|---|
| 1.162583 | Parameter change to the Hamming-distance construction, checked by direct.cert |
| 1.1625833 | First-moment obstruction for every pair test fixed before the random wiring and slot permutations. See [the matching argument](FIXED-TESTS.md) and fixed.py. |
| 1.162585 | Completion-dependent pair test, checked by new.cert |

The middle number is a limitation of a method. The exact exponential rate remains open. Independent review and full Lean formalization are outstanding.

## Reproduction

Run these commands in the extracted folder. Full counting uses Bash, GNU g++ with C++17 and 128-bit integer support, cmp and Python 3.10+ with only the standard library. The repository workflow runs both the integer checks and a separate Lean job on the source commit.

```sh
sha256sum -c SHA256SUMS
bash check.sh
```

The full run builds both counters in a temporary directory, compares the regenerated tables byte for byte with the supplied ones, tests the two example pairs, checks the barrier, replays both certificate trees, then rejects seven bad inputs. For a faster check using the supplied tables, run the following.

```sh
python3 verify.py
python3 barrier.py
python3 fixed.py
```

The negative control using 1.162586 only invalidates that particular reuse of the certificate. It establishes no general upper bound.

## Files and conventions

- count.cpp computes bk.dat by filling the two free rows of a bad triple with the first fixed. It stores a histogram of the remaining counts for each symbol and a polynomial in the three nonconstant states. Base 24 exceeds every exponent. Even a raw branch count of 25^14 and the sum over all 72^2 terminal label choices fit in unsigned 128 bits.
- orbits.py generates path and cycle representatives and multiplicities. graph.cpp counts completions on each representative. At most 9^14 possible completions fit in signed 64 bits. Its memo key has 25 four-bit fields, each at most 9. The class multiplicities fit in signed 32 bits.
- recount.py implements the exact integer version of the local score. It checks the pair projection, total mass, and all unscored coefficients before emitting bkt.dat. The four leading columns count all-equal, B12, B13 and B23 positions. The last two columns are the signed integer score and the fixed-first-word count. The direct table omits the score column and includes a header.
- verify.py checks the vertex inequalities and coverage. The number n in its tree walker is the number of states, two or four. Each certificate has a pair tree followed by a triple tree, stored in preorder. An S line gives the zero-based endpoints of an edge. Replace the first endpoint by the midpoint in the first child and the second in the second child. A W line gives a leaf tilt, then all but the first coordinate of w, then all but the first coordinate of v. Every stored number on a W line is in units of 10^-9. The two omitted coordinates equal one.
- barrier.py uses rational distributions and integer log enclosures at the endpoints of two intervals. The written argument on pages 7–8 proves interpolation and rounding. These bounds do not constrain arbitrary trifferent codes.
- fixed.py matches the variable mismatch counts of each triple projection exactly, and checks the paired rate bounds. [FIXED-TESTS.md](FIXED-TESTS.md) extends the argument to arbitrary relations on the original words.
- search.cpp is the optional floating-point discovery program. It proposes points via Newton iteration and subdivides cells. It has no role in accepting the proof. To reproduce suggested trees locally, compile with g++ -std=c++17 -O3 search.cpp -o search and run ./search < bkt.dat > proposed.cert or ./search base < bkt.dat > proposed-direct.cert. Floating-point differences may change subdivisions.

## Lean scope

The finite part was checked locally with Lean 4.36.0 and Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. For a fresh checkout with elan installed, run the audit below. It fetches the required Mathlib cache, builds with warnings as errors, inspects dependencies, and invokes leanchecker.

```sh
bash lean-check.sh
```

The five declarations in Trifference.lean cover the inner encoding, its injectivity, deletion on finite sets, a weighted averaging implication, and the numerical inequality ensuring thinning is possible. The averaging theorem takes a strict expected-surplus inequality as a hypothesis. Lean does not establish that hypothesis for this ensemble. The random wiring argument, coefficient formulas, code that checks both trees, the barrier and asymptotic reasoning remain outside Lean. FixedTest.lean separately proves the finite alternative for six matched pair projections with the stronger common factor 1/7. Its hypotheses include exact marginal probabilities. There are no admissions or nonstandard axioms in the Lean source.
