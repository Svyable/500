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
`axiom` and `unsafe`, builds the solution and runs `lake comparator`, which
checks the challenge statement against the solution theorem and allows only
`propext`, `Quot.sound` and `Classical.choice`.

The tree is generated from `novel/378-trifference/two-block/palomar-layer`
in Svyable/500 with `python3 export.py <dir>`.
