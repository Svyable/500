# A lower bound for trifferent codes

**Computer-assisted proof candidate.** See [the proof](PROOF.md) for the written argument. Atlas #399 asks for T(10), which remains open here. This package contains two constructions and a limit of a class of first-moment arguments. The published starting point is Bhandari and Khetan, [Constructions and Upper Bounds for Trifferent Codes](https://arxiv.org/abs/2611.33212), Theorem 2.1, §2 and Appendix A. The computations here were built separately.

| Base | Evidence |
|---|---|
| 1.162583217 | Degree-weighted Hamming distance, checked by direct.cert |
| 1.162583219 | First-moment obstruction even with [limited adaptive inspections](ADAPTIVE.md). See [the matching argument](FIXED-TESTS.md) and fixed.py. |
| 1.162585135 | Finer completion-dependent pair test, checked by new.cert |

For tests fixed before the wiring, the best achievable exponential base using these two first-moment estimates lies in an interval of width 0.000000002. This comparison fixes the local code and the random ensemble. The middle number only limits this method. Using transformed local views escapes it and improves the previous scored certificate at 1.162585. The exact exponential rate remains open. Independent review and full Lean formalization are outstanding.

## Unconditional Lean theorem

[Degree-sensitive deletion](DENSITY.md) gives T(4m) ≥ 1.2518112125 · (9/5)^m for every positive m. It improves the coefficient in the [earlier product proof](PRODUCT.md) and includes an exact correction for repeated words. The computer-assisted bounds above have larger exponential bases.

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
- barrier.py uses rational distributions and integer log enclosures at the endpoints of two intervals. The written argument in the last two sections of PROOF.md proves interpolation and rounding. These bounds do not constrain arbitrary trifferent codes.
- fixed.py matches the variable mismatch counts of each triple projection exactly, and checks the paired rate bounds. [FIXED-TESTS.md](FIXED-TESTS.md) extends the argument to arbitrary relations on the original words.
- search.cpp is the optional floating-point discovery program. It proposes points via Newton iteration and subdivides cells. It has no role in accepting the proof. To reproduce suggested trees locally, compile with g++ -std=c++17 -O3 search.cpp -o search and run ./search < bkt.dat > proposed.cert or ./search base < bkt.dat > proposed-direct.cert. Floating-point differences may change subdivisions.

## Lean scope

The finite part uses Lean 4.36.0 and Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. For a fresh checkout with elan installed, run the audit below. It fetches the required Mathlib cache, builds with warnings as errors, inspects dependencies, and invokes leanchecker.

```sh
bash lean-check.sh
```

Trifference.lean proves the inner encoding, injectivity, deletion, weighted averaging and arithmetic slack. Retention.lean proves the exact mass of subsets containing a fixed configuration. Thin.lean derives the one-, two- and three-word thinning identities and a finite code-size theorem from a strict inequality on the original unthinned moments. The tests may depend on the outcome.

FixedTest.lean proves the one-seventh alternative for six matched projections, its extension under a multiplicative probability comparison, and the numerical bound for one inspection. The matching and comparison hypotheses still require the written arguments. The pair and triple coefficient estimates, their table enumeration, certificate inequalities, type bounds and asymptotic conclusion remain outside Lean.

## Exact wiring law and first moment

[Wiring.lean](Wiring.lean) counts a draw consisting of a permutation of all D
slots and independent alphabet permutations at those slots. A slot permutation
of the alphabet acts on all rows together. The source table may contain
arbitrarily many copies of a variable. Its state at each slot records which
rows are equal.

For a prescribed target table v the count vanishes unless its histogram of
states L equals that of the source. When they agree, the count is

    (∏ₛ Lₛ!) · ∏ᵢ (q − rᵢ)!

where q is the alphabet size and rᵢ counts the distinct labels in slot i of v.
The first factor counts independent bijections between corresponding state
classes. For each slot the labels appearing there have forced images, leaving
the unused labels free. The theorem `type_sum` separates a weighted sum at
fixed L into a source sum and a target sum. The latter can use any function
of the entire transformed table, including joint tests within blocks.

[LocalMean.lean](LocalMean.lean) uses the shuffle count again to count Q.
There are 72 choices of the labels with multiplicities four and three,
then 14!/(4!3!) arrangements. The theorem `retained` counts retained words
over all draws with m variables, b blocks, and an arbitrary read map. Dividing
its exact integer identity by (14b)! (9!)^(14b) gives

    E|S| = 9^m · (43589145600 / 9^14)^b.

Both new modules are exported for kernel and Lean4Lean replay. The next
step is to specialize `type_sum` to the two tilted loss counts in the
[proof](PROOF.md) and bound the resulting coefficient sums.
