# Modular-torus obstruction: independent Lean certificate

**Status:** focused Lean 4.36.0 verification passed on source commit
`dd301099cc85288a51e32e5369acb5586d3a70ca` (proof blob
`f5511ad5aabfaa529e83f1607cbfeea454fbf379`). The [exact verifier run](https://github.com/Svyable/500/actions/runs/53176192858/job/164669248548)
passed warning-fatal compilation, 41 named standard-only axiom audits and
independent fresh kernel replay. This documentation-only update preserves that
proof blob. No claim of complete digit-sum exclusion is made here.

The input is a normalized equation

    n^k = 1 + B^a + B^b + B^c

over natural numbers. Given a period M, verified prime witnesses p with
k*e = p-1, positive e < 2^16 and B^M mod p = 1, every genuine solution projects
to a triple in Fin M surviving every Euler test. Residue zero is accepted.
The finite checker and its soundness are separate: binary modular arithmetic
is proved correct, and an empty torus excludes all (unbounded) exponents.
Projection to an earlier certified period preserves every earlier test.

Concrete base-12 certificate data are credited to Victor Logvinovich,
[original repository and exact source](https://github.com/Dr-Logvinovich/solved-number-theory-problems/blob/fa0c3bd05ecaa8fa5ac547928c03e1e67c5d89d1/04_duodecimal_all_powers_digit_sum_4/proof_certificate_duodecimal_all_powers_s4.json),
[MIT license](https://github.com/Dr-Logvinovich/solved-number-theory-problems/blob/fa0c3bd05ecaa8fa5ac547928c03e1e67c5d89d1/LICENSE),
certificate blob 44d605f3bf778dae1cd5b700988d13159ec95e3d.
No verification code is reproduced. The covering data are mathematical facts;
the Lean implementation is independently developed.

| exponent | common period | primes | ordered cells |
| --- | ---: | --- | ---: |
| 3 | 18 | 19, 37, 157, 1801, 80749 | 5832 |
| 4 | 8 | 5, 13, 29, 89, 233 | 512 |
| 47 | 7 | 659 | 343 |
| 353 | 7 | 4943 | 343 |
| 3061 | 13 | 477517 | 2197 |

Independent exact BigInt enumeration of these five covers found zero survivors.
Dropping one prime from the cube cover leaves 48,102,69,36,12 ordered cells,
respectively; dropping any fourth-power witness leaves 12. The Lean certificate
tests one explicit survivor for each removed witness, zero acceptance,
and failure of unchecked period reduction. The restart identity and exact
1729 square serve as separate algebraic controls.

This leaf does not prove the normalization of arbitrary four exponents,
the remaining prime-exponent registry rows, the large-exponent analytic
bound, or any full base-10/base-12 digit-sum theorem. It does not use an
unverified external computation as a Lean axiom.

## Native digit-count bridge

For any base B > 1, integer n ≥ 0 and count m ≥ 0, a list of exactly m powers of B sums to n if and only if its base-B digit sum s satisfies

    s ≤ m ≤ n, and m ≡ s (mod B−1).

Repeated powers are allowed. The converse is constructive by splitting one positive exponent into B copies of the preceding power. In particular for B > 4, digit sum four is equivalent to a sum of four powers. The normalization to a constant term 1 additionally requires B ∤ n. Five native base-12 clients therefore prove digit sum ≠ 4 at fixed exponents 3, 4, 47, 353 and 3061 under the explicit condition 12 ∤ n^k; the remaining divisible case is deliberately not claimed. The positive square control 1729 and base-4 carry falsifier are certified.

[Exact strict verification](https://github.com/Svyable/500/actions/runs/53178421619/job/164676323199) checked semantic commit `1e687aadb5ed2de7aec20bea927b4309049cf615` with 4,057 build jobs, all 30 named standard-only audits and two independent fresh kernel replays. The proof blobs and Lake pins are unchanged by this receipt.

This is an elementary digit-sum representation theorem, independently implemented. Relevant existing digit-sum API/prior formalization is credited in the source; no historical novelty is claimed.
