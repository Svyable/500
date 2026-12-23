# One family of six-element tiles realizes every compatibility rule

Fix a finite number of vertices. Choose the integer tiles once, one per vertex, each of size six. All tile with the multiples of six. Now give any downward-closed rule on nonempty selections. There is a positive period P such that a selection passes the rule exactly when its members tile with one common complement of **least** period P. The complement may depend on the selection. All the requested periods divide a single Q chosen with the tiles.

For instance, keep the same three tiles. One period permits every pair and forbids the triple. Another permits only singletons. A third permits precisely the nonempty subsets of {1,2} and {2,3}. Choosing all proper subsets on arbitrarily many vertices gives unbounded minimal obstructions.

[Selector.lean](Selector.lean) proves this as Fixed.six_selector. Fixed.period_selector works for every size N > 1 that is not a prime power. The [earlier theorem](README.md) chose tiles after receiving the rule. This strengthens the least-period variant of the Atlas 404/426 work. It does not settle the general integer tiling conjectures. No priority claim.

## Proof

List all rules on the finite vertex set. For each rule use the old encoding to assign a shift per vertex, with a common divisor for permitted selections and generation of the cyclic group for forbidden ones.

Suppose the previous moduli divide M. Ask the encoder for a fresh modulus R = 1 + cMk. If a is the old shift and b the fresh one, use

    d = a + (R − 1)(a − b).

Then d agrees with a modulo M and with b modulo R. Divisibility and the generation test see only these residues. Iterate, replacing M by MR.

Build the four coordinate shifts just once over the product. In each quotient the same shifts satisfy the old coordinate identities. In particular the horizontal shift X times the selected modulus D vanishes there because X is already divisible by each of the other three factors. The old positive and negative tiling proofs now apply literally to the same integer sets with zero translation. Testing the rule allowing just one specified singleton distinguishes every two tiles by their possible least periods, so even translates cannot coincide. [Translates.lean](Translates.lean) checks this consequence as Fixed.period_selector_translates: shifting a tile and its complement in opposite directions preserves tiling and the period group.

Run `bash selector.sh` for warning-fatal builds, axiom reports, kernel replay and a reversed-sign control. The original Comparator challenge covers only the earlier theorem.

## Standalone Palomar package

See the [literature comparison](palomar-selector/AUDIT.md). From this directory run
`python3 palomar-selector/export.py /tmp/period-selector` with a fresh destination,
then `bash /tmp/period-selector/verify.sh`. The standalone Challenge covers both
declarations. The original fixed-size package remains separate.
