# Exact-period obstructions beyond six

[Grid.lean.in](Grid.lean.in) specializes the [six-element construction](../404-no-helly/Solution.lean) to coprime row and column moduli P,Q. We use the [block transport](../404-no-helly/Blocks.lean) to cover every positive multiple of each verified base size.

For every k ≥ 0 the goal is k+3 tiles. At one prescribed positive least period, deleting any tile admits a common complement, while the full family admits none. This also forces distinctness. The period can vary with k. The construction allows shorter common periods.

## Changes to the proof

* A row collision uses the actual nonzero residue difference. To align columns, try offset 1 and then 2. At most one forces a zero offset on the other side. This works for odd row modulus too.
* The crossed tile forces two equalities on a row change, hence a column equality after two steps of length YZ·R. Iterate this along the row-invariant progression (X−1)/2 times. Period XYZ·R closes the last step because X is odd.
* The programmer chooses auxiliary factors X,Y,Z with XYZ congruent to one modulo PQ. The specialization computes CRT coefficients and Bézout witnesses. It also expands the finite walks. Lean checks the identities and all quantifiers over family lengths and block sizes.

Run in this folder with Lean 4.36.0 and Python 3.11 or newer.

```bash
cp ../404-no-helly/{Solution,Blocks}.lean .
python3 specialize.py
export LEAN_PATH="$PWD"
for f in Solution Blocks Grid10 Grid14 Grid15; do
  lean -DwarningAsError=true -o "$f.olean" "$f.lean" && leanchecker --verbose "$f" || exit 1
done
```

The generated files are included as workflow artifacts. The statements are Grid10, Grid14 and Grid15 with endpoints unbounded and multiples. This is a finite list of base sizes. A generator does not prove the universal arithmetic classification.

[General classification manuscript](Classification.md) gives the separate mathematical argument for arbitrary cardinality. The universal statement is not yet formalized here.
