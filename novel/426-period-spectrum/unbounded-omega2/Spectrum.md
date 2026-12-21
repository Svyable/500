# Which periods survive a complete pair?

Use the [six-point construction](Six.md). Write Q = Qₖ, P = 6Q,
and sⱼ = P/qⱼ. A complete pair means that both tiles at index j
are selected. A period here is the **least positive** period of a common
complement in the integers.

## Two exact spectra and a rigidity theorem

For any selection S containing at least one complete pair, its periods are exactly

    { p > 0 : 6 divides p and p divides sⱼ for every complete pair j }.

This is `UnboundedSix.paired_spectrum`. Single tiles in other pairs impose
no additional restriction. For example, with k = 3, completing pairs 0 and 1
leaves the four periods 6, 78, 834 and 10842, since q₂ = 1807 = 13 × 139.

For **any** S, adjoining the progression {0,Q,2Q,3Q,4Q,5Q} gives the
same test with the additional condition p divides P
(`UnboundedSix.rail_spectrum`). This includes the empty selection.
We leave open other periods of selections without the progression
and without any complete pair.

For k ≥ 1 the common complements of **all** 2k tiles are exactly the
six translates of 6ℤ (`UnboundedSix.rigidity`). This classifies the
complements themselves. No periodicity is assumed.

## Proof

The earlier collision argument forces C + sⱼ ⊆ C for every complete
pair. For any unique tiling A + C = ℤ, such an inclusion is equality.
Indeed, given c+s in C and a in A, cover c+a by b+d. Then
a+(c+s) = b+(d+s), so b=a and d=c.
This observation works for arbitrary integer sets (`reverse_inclusion`).

A shift that is a period may be erased from a tile. Thus one complete
pair forces the progression to tile with C. Sliding its six-term window
shows that P is a period. If p is a period then Qp is one too.
Reducing Qp modulo 6Q leaves Q times a residue between 0 and 5.
Any nonzero such residue would cause overlapping translates of the
progression. Hence 6 divides p.

For sufficiency, color j by 3 if its 3-tile was selected and by 2
otherwise. For a = 2,3 let Fₐ(x) be zero when x is congruent to a
multiple of p modulo every qⱼ of color a, and a otherwise. Use

    C = { x : x ≡ F₂(x) + F₃(x) (mod 6) }.

Both tests are Q-periodic. A shift by sⱼ preserves every other
coordinate. If the pair is complete it preserves both tests since
p divides sⱼ. Thus the sum is invariant modulo the factor of each
selected tile under its shift. The six-residue decoder proves unique
coverage. This complement also tiles with the progression.

The marker sum is p-periodic and 6 divides p. Conversely any period t
is divisible by 6 by the progression argument. As 0 belongs to C, so
does t. The marker sum takes values 0,2,3,5, forcing both tests to vanish
at t. For each j choose zⱼ with t ≡ pzⱼ modulo qⱼ. The Chinese remainder
theorem combines the zⱼ into r with Q dividing t−pr. Since 6 also divides
t−pr and Q ≡ 1 modulo 6, we have P dividing t−pr and hence p dividing t.
This works even for composite qⱼ.

Finally, when all pairs occur, their shifts generate 6ℤ. Inductively,
the old shifts at stage k+1 are multiplied by qₖ, while the new shift
is 6Qₖ. The identity qₖ−6Qₖ=1 recovers 6. A complement containing one
element therefore contains its whole residue class. Each tile represents
every residue once, leaving no room for any further element.

## Replay

Run `bash check.sh` with Lean 4.36.0. The independent Python check
enumerates all 6⁷ progression complements modulo 42. It also tests
explicit witnesses for 181 period and selection choices, including proper
factors of 1807. The Lean statements quantify over arbitrary k.
