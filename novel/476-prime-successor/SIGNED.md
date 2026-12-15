# Vetoes for signed flat transitions

Let p ≥ 5 be prime, n = p+1, and take two invertible row matrices A,B
over any field of characteristic p. Write C = BA⁻¹ and Y = C⁻¹. Assume

* C(x,i)Y(i,x) = 1 for every label x and slot i.
* C(x,i)Y(i,y)C(y,j)Y(j,x) is 1 or −1 for every x,y,i,j.

With the first row fixed, at least **min(n(n−1), ⌈n³/16⌉)** second-row
permutations have nonzero score. The online strategy can avoid any
smaller set of forbidden second-row permutations and continue against
all subsequent choices. See [signed_flat_veto](Cubic.lean).

| Dimension | Earlier flat guarantee | Signed flat guarantee | Bans tolerated |
| --- | ---: | ---: | ---: |
| 8 | 13 | 32 | 31 |
| 12 | 21 | 108 | 107 |
| 20 | 37 | 380 | 379 |

For example, a real sign Hadamard matrix of order n, interpreted in
characteristic p, has inverse its transpose because n = 1 in the field.
It satisfies both hypotheses. The earlier parity obstruction rules out
this sector for p congruent to 1 modulo 4.

## Proof

Write W and M for the two signed counts in [RawMoment](RawMoment.lean).
If W differs from −2M, the two-slot identity gives the same nonzero
value in every ordered off-diagonal cell. A fixed pair of slots thus
certifies n(n−1) distinct permutations.

When W = −2M, fix distinct labels l,m,n' and a slot i. Classify any slot
j by the two ratios for (l,m) and (l,n') relative to i. Each sign pair
occurs at least n/4 times by the field identity 4·count = 1 and reduction
modulo p. Choose j of type (+,−) and k of type (−,+). The three-mark
identities in [LocalPacket](LocalPacket.lean) force at least one of
(l,m,n'), (l,n',m), (m,n',l) at slots (i,j,k) in a supported permutation.

There is no factor-of-three loss. Let x,y,z be the slots of l,m,n'.
The (l,m) ratio at (y,x) is positive precisely in the first ordering.
Among the other two, its value at (z,x) distinguishes the second ordering
from the third by multiplicativity. Each supported permutation therefore
decodes to at most one chosen triple. There are at least n³/16 such triples.

The cubic estimate uses the coefficient equality. The stated minimum
and online theorem need only the two matrix assumptions. This leaves
general transitions and the full conjecture open. No priority claim.

Run `bash novel/476-prime-successor/check.sh` from the repository root.

## All flat transitions

For **every** flat transition in characteristic p ≥ 7 with n = p+1, the
new [flat_four_veto](Split.lean) allows any set of fewer than **4(n−2)**
banned permutations. No sign or coefficient condition remains. The
guarantee is 24, 40 and 72 winning second permutations respectively in
the three dimensions above.

If W differs from −2M the earlier balanced-pair theorem supplies
n(n−1)/2 scores, which suffices. When W = −2M the signed case uses
the cubic estimate. Otherwise choose a label pair x,y with a nonsign
ratio. Slots belong to the same class when their ratio for x,y is a
sign. Multiplicativity makes this an equivalence relation. The two-slot
formula forces support for every ordered pair across classes.

If all classes are singletons this already gives n(n−1) scores. Else
take one class P of size at least two. Its complement Q is nonempty.
For a fixed base in P the forward and reversed ratio sums are both
zero by matrix inversion, and on P they agree term by term. If Q had
just one slot, the ratios there would also agree. They are reciprocals,
so that slot would belong to P. Thus |Q| ≥ 2. The two orientations
of the cut give 2|P| |Q| ≥ 4(n−2) scores, since the slots occupied by
x,y can be recovered from the inverse permutation.
