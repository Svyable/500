# Atlas 426 — prime-power dilation and constructive digit trees

Independent Mathlib-only extension of the prime-cardinality proof in PR #32. The general prime-power tiling problem is **not** resolved by this module. It establishes a stronger Frobenius identity, a sharp counterexample to naive period extension, and a uniform constructive common-complement theorem for shared digit shapes.

## Necessity-side result and obstruction

`power_dilated_sum`: for any finite signed integer tile A with p dividing its cardinality, an exact integer-valued convolution with c satisfies sum_{a in A} c(t-p^n*a)=0 in ZMod p for every t in Z and n>0. There is no periodicity or Booleanity premise for the congruence. This is obtained by iterating the characteristic-p Frobenius identity for commuting translation endomorphisms, generalizing the prime-cardinality proof. At size p^k, the sum may be an intermediate multiple of p; the Boolean extreme-value deduction used at size p cannot simply be reused.

`four_point_cover` and `four_point_not_period_four`: A={0,1,4,5} tiles by C={t | t mod 8 is 0 or 2}, but C is not periodic at 4. Since gcd(A)=1, this refutes the proposed period |A| gcd(A) already at cardinality 2^2. The counterexample is not to the Coven–Meyerowitz conjecture.

## Constructive side

For integer radix p>0 and a finite Boolean word ds (least-significant digit first), `DigitShape p ds A` recursively means:
- a leaf is a singleton, at any signed integer;
- an occupied (true) digit requires every residue fiber of A to have the same remaining shape;
- a missing (false) digit requires one occupied residue and a quotient fiber with that remaining shape.

The explicit complement uses a zero residue at occupied levels, every residue at missing levels, and all integers at the singleton leaf. `branch_lift` and `skip_lift` prove literal unique representations, including signed quotient and remainder. `digit_shape_cover` proves by structural induction that this complement tiles with every A of that shape. `digit_family_common` proves one complement works for every member of an arbitrary family with that shared word, even if the family is infinite and without primality. The structural shape is a sufficient hypothesis; necessity for arbitrary prime-power tiles is not asserted.

The intended next bridge is from a prime-power tile's primary cyclotomic spectrum to its occupied/missing digit levels and common-complement criterion. Classical prime-power tiling mathematics is credited to Newman and Coven–Meyerowitz; no new priority is claimed. The unrestricted CM T2 theorem was independently replayed separately in PR #19, with donor credit to Jitendra Prajapati.

## Verification

Local Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474; complete source compiled with warningAsError=true, exit 0. Ten explicit axiom reports, each within propext, Classical.choice, Quot.sound (including one axiom-free counterexample endpoint). No sorry or nonstandard axioms. Exact-head CI is an additional gate.

Run `bash novel/426-prime-power/check.sh /path/to/pinned/mathlib`.
