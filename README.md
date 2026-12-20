# Any five, but never all six

Sven Hardy Benson · [Two-page proof](SixTiles.pdf) · [Typst source](SixTiles.typ) · [Prior work](NOVELTY.md)

For a finite family of size-m integer tiles, call a subfamily compatible when **one** complement tiles uniquely with every member and has period group exactly m(m+1)ℤ. Different subfamilies can use different complements. Let H(m) denote the least h for which checking all subfamilies of size at most h suffices, or infinity if none exists.

**Theorem.** H(3990) ≥ 6 > 5 = ω(3990). This refutes the extension of the single-shift bound to arbitrary integer tiles. It is a lower bound only.

## Reading the proof

The six cells have row labels 2, 3 and column labels 5, 7, 19. For 0 ≤ x < 3990 the integer representative in cell (i,j) is

    3991 x + 9799440 [i does not divide x] + 6120660 [j does not divide x].

Modulo (3990,13,307) this is precisely the graph in the book proof. Deleting (a,b) permits the complement given by

    z ≡ (3990/a)[307 does not divide z] + (3990/b)[13 does not divide z]   (mod 3990).

Each remaining cell permits one divisibility test to be decided first. With all cells present, coprime dilation forces the first coordinates of any two complement points to agree modulo 6 or modulo 665. Consequently one of these agreements holds globally. A nonzero translation stabilizes the complement modulo 15924090, which contradicts the required least period. All six still tile with 3990ℤ.

## Verification

[Challenge](Challenge.lean) states the prime count and counterexample. Its two placeholders are only the independent Comparator specification. [Solution](Solution.lean) proves both, including deletion witnesses, least period and impossibility, without proof holes. The Lean proof works over the integers and uses commuting shifts for dilation. It certifies the theorem, not a line-by-line transcription of the finite group exposition.

Use the pinned Lean 4.36.0 and Mathlib revision in the manifest. Run `lake exe cache get` then `bash verify.sh` for the build, five axiom reports and kernel replay. Palomar's full workflow separately runs Comparator using [comparator.json](comparator.json). The only permitted axioms are propext, Classical.choice and Quot.sound.

This standalone snapshot adapts [Grid](https://github.com/Svyable/500/pull/169) and the same project's dilation lemma. It excludes the four-facet example and any claim about T2. Developed with substantial AI assistance under the author's direction. See [formalization.yaml](formalization.yaml).
