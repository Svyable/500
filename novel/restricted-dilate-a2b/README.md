# Restricted dilate sums

Author: Sven Hardy Benson

## Statement

Let `A` be a finite set of integers with `|A| = k ≥ 4`. Write

```
R(A) = { a + 2b : a, b ∈ A, a ≠ b }.
```

Then

```
|R(A)| ≥ 3k − 4.
```

The bound is sharp: every `k`-term arithmetic progression attains it. In particular the interval `{0, 1, …, k−1}` has exactly `3k − 4` restricted dilate sums.

Both the hypothesis `k ≥ 4` and the constant `3k − 4` are necessary:

- `{0, 1, 2}` has `|R| = 4`, while `3·3 − 4 = 5`.
- `{0, 1, 2, 3}` has `|R| = 8`, while `3·4 − 3 = 9`.

The Lean development represents a finite set by a strictly increasing list `IsSet`. The declarations are:

- `RestrictedDilate.restricted_dilate_bound`
- `RestrictedDilate.restricted_dilate_bound_sub`
- `RestrictedDilate.restricted_dilate_sharp`
- `RestrictedDilate.restricted_dilate_k_three`
- `RestrictedDilate.restricted_dilate_constant_sharp`

## Prior work

The unrestricted dilate sumset is a different object. For finite `A ⊂ ℤ`,

```
|A + 2·A| ≥ 3|A| − 2,
```

and equality holds if and only if `A` is an arithmetic progression. The lower bound is due to Hamidoune–Plagne, *A generalization of Freiman’s 3k−3 theorem*, Acta Arithmetica 103 (2002), and the equality case for the factor `2` is recorded by Cilleruelo–Silva–Vinuesa, *A sumset problem*, Journal of Combinatorics and Number Theory 2 (2010). Nathanson, *Inverse problems for linear forms over finite sets of integers*, Journal of the Ramanujan Mathematical Society 23 (2008), treats the same unrestricted dilate sums.

Ordinary restricted doubling `2̂A = {a+b : a ≠ b}` is also different. Lev’s restricted Freiman problem concerns that sumset, and the elementary bound is `|A +̂ B| ≥ |A| + |B| − 3`.

Freiman’s `3k−4` theorem is a structure theorem for `|2A| ≤ 3k−4`. It does not give the cardinality bound proved here.

A search of the unrestricted dilate literature and of restricted-sumset references did not locate the bound `|R(A)| ≥ 3k−4` for `k ≥ 4`. The new claim is exactly that restricted bound, its sharpness on arithmetic progressions, and the two negative controls above. No inverse theorem is claimed: `{0, 1, 2, 4}` also has `|R| = 8`.

## Proof

Translate so that `min A = 0`. While every element is even and `|A| ≥ 2`, divide by `2`. Both `|A|` and `|R(A)|` are unchanged. The resulting set `B` satisfies `min B = 0` and contains both parities.

Split restricted sums by parity. Even sums are `2·S₀`, where

```
S₀ = { x + b : 2x ∈ B, b ∈ B, b ≠ 2x },
```

and odd sums are `2·S₁ + 1`, where

```
S₁ = { y + b : 2y+1 ∈ B, b ∈ B, b ≠ 2y+1 }.
```

Write `B₀` and `B₁` for the even and odd parts, and let `c = max B`.

If `c` is odd, the chain

```
(B \ {0}) ∪ { x + c : x ∈ B₀, x > 0 }
```

lies in `S₀` and has length `|B₀| + k − 2`. Reflection `x ↦ c − x` preserves `|R|` and swaps the two parity sides, so the same count gives `|S₁| ≥ |B₁| + k − 2`.

If `c` is even, the odd-side chain

```
{ y_min + b : b ≠ min B₁ } ∪ { y + c : y ∈ odd indices, y ≠ y_min }
```

lies in `S₁` and has length `|B₁| + k − 2`. On the even side the analogous chain loses exactly the top value `3c/2`. If `S₀` is contained in the full even chain, a descent argument forces `B` to be the progression `0, s, …, s(k−1)`, and the interval computation gives `|R(B)| = 3k−4`. Otherwise `S₀` contains an extra value outside the chain, and the shortened chain plus that value again has length `|B₀| + k − 2`.

In every non-progression case the even and odd contributions are disjoint, so

```
|R(B)| ≥ (|B₀| + k − 2) + (|B₁| + k − 2) = 3k − 4.
```

Transport back through translation and halving.

The decisive step is the even-maximum closure: containment of `S₀` in the explicit chain forces every half to lie in `B`, forces the least positive element `s` to be odd, and then forces every multiple of `s` up to the maximum to lie in `B`. Strong descent then shows that every element is divisible by `s`, and counting gives the full progression.

## Verification

Toolchain: `leanprover/lean4:v4.36.0`. The package uses core Lean only.

```
cd novel/restricted-dilate-a2b
lake build -- -DwarningAsError=true
```

This completed successfully.

`#print axioms` on `restricted_dilate_bound`, `restricted_dilate_bound_sub`, `restricted_dilate_sharp`, `restricted_dilate_k_three`, and `restricted_dilate_constant_sharp` reported exactly

```
[propext, Classical.choice, Quot.sound]
```

```
LEAN_PATH=.lake/build/lib/lean leanchecker Theorem
LEAN_PATH=.lake/build/lib/lean leanchecker --fresh Theorem
```

Both exited `0`.

Load-bearing mutation: replacing the conclusion `3 * A.length ≤ rcard A + 4` by `3 * A.length ≤ rcard A + 3` makes `lake build Theorem -- -DwarningAsError=true` fail. The committed negative controls are `restricted_dilate_k_three` and `restricted_dilate_constant_sharp`.

The sources contain no `sorry`, `admit`, `native_decide`, or custom axioms.
