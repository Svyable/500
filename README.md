# Adjacent-layer maximum: Palomar package

`Challenge.lean` states, with its own copies of the definitions, the exact
maximum `u*r*C(q,d-1) + v*(r-1)*C(q,d)` for three-coordinate perfect hashing
on mixtures of two adjacent subset layers of a `q`-colour palette.
`Solution.lean` imports the proof (`TwoBlock` through `Rebate`).

Replay:

```bash
bash verify.sh
```

`verify.sh` scans the solution files for `sorry`, `admit`, `native_decide`,
`axiom` and `unsafe`, builds the solution and runs `lake comparator --config comparator-atlas378-adjacent-layer.json`, which
checks the challenge statement against the solution theorem and allows only
`propext`, `Quot.sound` and `Classical.choice`.

This clean root snapshot preserves the source proof and independent statement exported from draft #461, based on the merged adjacent-layer theorem #412. It is a submission snapshot only, never merge into main. The lower construction is classical, no historical priority claim.

The tree is generated from `novel/378-trifference/two-block/palomar-layer`
in Svyable/500 with `python3 export.py <dir>`.

This unique Comparator filename establishes a separate Palomar registration identity; all Lean source blobs are unchanged. The immutable snapshot must not be merged into main.
