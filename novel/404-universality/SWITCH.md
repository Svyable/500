# One family of tiles realizes every finite complex

Fix a size N > 1 with at least two distinct prime divisors and a vertex count v.
[Fixed.universalFamily](Switch.lean) constructs v integer tiles of size N,
pairwise inequivalent under translation, and a positive master period P.
All tile with the lattice Nℤ. **After fixing the tiles**, prescribe any
downward closed collection of nonempty subfamilies. Some positive divisor
Q of P realizes it exactly. A selection belongs precisely when its members
tile ℤ with a single common complement of least period Q. The complement
may depend on the selection. The empty selection is excluded.

With N = 6 and v = 3, the same three tiles can admit every pair but
exclude the triple, admit just the singletons, or admit the full family.
Even the pattern with no admissible singleton is allowed. These four
patterns necessarily use four different periods.

## Proof

The [previous theorem](README.md) chose the tiles after seeing the
pattern. To reverse those quantifiers, run through every possible group F
once. At horizontal modulus D introduce r = 1 + cD, where c is the fixed
even coordinate multiplier. Replace each shift a by

    b = r a − cD [vertex outside F].

This keeps all old residues modulo D. Modulo r the new residue is zero
inside F and one outside. Multiply D by r, but include r in the selected
modulus only when F is requested. Start with modulus 1 + c and all shifts
one, so the empty list also works.

A selection inside a requested group has a common divisor r in its
shifts and selected modulus. The positive witness in Solution.lean applies.
For the converse suppose the selection misses containment in every
requested group. When adding an active factor, write M for the previous
selected modulus. Choose an outside vertex. Its shift satisfies

    M b + (1 − a) M r = M.

Thus invariance under the new modulus and shifts forces invariance under
M. Since M divides D, the old shifts can be recovered modulo M. Repeat
until the initial unit shift forces invariance in the whole horizontal
direction. The negative theorem in Solution.lean rules out least period Q.

The geometric step is essential. In restrictAx the old coordinate lifts
still satisfy the coordinate identities after reducing the horizontal
modulus. A translation by a multiple of P remains a multiple of Q. This
keeps the actual integer sets fixed. Finally, any two vertices are
distinguished by requesting only one singleton. Translates have identical
complements, so these tiles are inequivalent.

This is a simultaneous strengthening of the prescribed-period variant
in the Atlas 404/426 work. It makes no claim about all other periods,
priority, or resolution of the original Atlas questions.

Run `bash switch.sh` with Lean 4.36.0 to build both modules, replay them,
audit the endpoints and check that deleting the unit in the identity fails.
