# Exact finite-size six-gap resilience

Extends PR #128 from multiples of nine to **every finite cardinality**.
This is an unconditional extremal statement for admissible sets, not a theorem
about prime occurrences. Historical priority has not been established.

For a finite admissible set U of N naturals, define d_g(U) as the minimum
cardinality of a deletion set D ⊆ U hitting every pair of difference g.
The maximum over such U of min_{g∈{2,4,6,8,10,12}} d_g(U) is

    F(9m+r) = 3m + (0 if r<4, 1 if 4≤r<7, 2 if 7≤r<9).

## Two complementary certificates

**Construction.** The nine-point block B from #128 contains a four-point
seed {0,2,8,12} and a seven-point seed {0,2,6,8,12,18,20}.
Each has, respectively, one and two disjoint edges of every listed gap.
Order the nine points as 0,2,8,12,6,18,20,26,30; the r-point prefix
contains the required seed. For N=9m+r use m full blocks plus one prefix,
translated by distinct multiples of 210*N!. All primes ≤N see the same
omitted class as B; larger primes cannot be covered. Inject the independently
tagged matching edges into any deletion set by choosing a deleted endpoint.
This proves the lower bound without any prime-distribution assumption.

**Obstruction.** CRT translates U so that the shifted residue r mod 210
satisfies gcd(r+5,210)=1. For g=2,4,8 the allowed edges stay in one of six
components of the shifted wheel, including across periods. Write e_g(S) for
the number of starts of g-edges in S. Each component S satisfies
e_2+e_4+e_8 ≤ |S|. At equality the three tree components must be empty;
on the remaining components the gap-10 edges also stay within components.
Every saturated component has charge

    3(e_2+e_4) - |S| - 3e_10 ≥ 0.

The charge vanishes only if |S| is divisible by 9. The certificate table
checks all subsets of the six components, not a bounded set of endpoints.
The global theorem uses strong induction on the finite set, splitting by the
actual period/component key, and proves that edge counts and charges add.
If N=3k and e_2,e_4,e_8,e_10≥k, the first bound forces e_2=e_4=e_8=k,
the second forces e_10=k and zero global charge, hence 9|N.
Thus if N≡3 or 6 mod 9, one of the four gaps has at most k-1 starts.
Deleting all starts kills that gap. The general upper bound handles
the other seven residues. Both bounds apply to the exact same N.

## Formal endpoints

- `SixGapExact.cert_table`: ordinary kernel decision on every component subset.
- `SixGapExact.global_rigid`: lifts local charge and equality to all finite normalized sets.
- `SixGapExact.saturation`: four-gap saturation forces N divisible by nine.
- `SixGapResilience.mixed_attained`: arbitrary mixed-block lower bound.
- `SixGapResilience.exact_upper`: CRT transport and exact upper bound.
- `SixGapResilience.exact_six`: complete finite extremal statement.

All three files compiled locally with Lean 4.35.0-rc2 and Mathlib
065356127b1dc0016f66b7283ce0ce2c4055aa55, warnings fatal, exit 0.
The printed endpoints use only propext, Classical.choice, Quot.sound.
No admissions, native evaluation or custom axioms. CI must independently
verify the exact pushed head; no registry submission, original Atlas rank kill,
or novelty claim. The construction and local/global charge mechanism are
inspired by the abstract multiplicity-amplification architecture, not by
importing RH, GRH, or any arithmetic tensor theorem.

