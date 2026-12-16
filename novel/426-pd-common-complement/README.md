# Atlas 426: compatible pd data does not imply a common complement

**Verdict: BREAKS in three primes; holds in two-prime cyclic groups.**
This lane tests the original route

> tiles with a common positive-definite (pd) tiling complement
> ⟹ an actual common tiling complement.

The implication is false in general. `PDCommon.lean` proves an exact,
unconditional finite-group falsifier in
`G = ZMod 4 × ZMod 9 × ZMod 25` (order `900 = 2^2·3^2·5^2`), with no
`sorry`, no `native_decide`, and only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) in the audit at the end of
the file. It does **not** resolve Atlas 404/426 (Coven–Meyerowitz T2),
and it does not contradict T2.

## The falsifier

Two 30-point digit tiles, which in fact tile `G` with each other:

- `F0 = {0,2} × {0,3,6} × {0,1,2,3,4}` — missing pure levels `(1,1,2)`
  at the primes `(2,3,5)`;
- `F1 = {0,1} × {0,1,2} × {0,5,10,15,20}` — missing pure levels
  `(2,2,1)`.

They share the pd complement `g = w/240`, where `w` depends only on the
truncated valuations `(v2, v3, v5)` of the coordinates
(`0` unit, `1` nonzero multiple of `p`, `2` zero):

| `(v2,v3,v5)` | `240g` | | `(v2,v3,v5)` | `240g` |
|---|---:|---|---|---:|
| (0,0,0) | 10 | | (1,1,1) | 45 |
| (0,1,0) | 8 | | (1,2,1) | 60 |
| (0,1,1) | 12 | | (2,0,0) | 10 |
| (0,1,2) | 12 | | (2,1,1) | 45 |
| (0,2,0) | 8 | | (2,2,2) | 240 |
| (1,0,0) | 10 | | all other triples | 0 |

So `g ≥ 0`, `g(0) = 1`, and convolution with either tile indicator is
identically `1` (integer form: `∑ a ∈ Fi, w (x - a) = 240`, kernel-checked
in Lean, recomputed in exact rationals by `replay.py`). Every Fourier
coefficient is a nonnegative real: grouping the character sum by
valuation classes gives, by primary order triple `(s2,s3,s5)`, values in
`{0, 1, 9/8, 5/4, 5, 15/2, 30}` (trivial character: `30 = |G|/|Fi|`).

But there is no common actual complement. A common complement `D` would
have `|D| = 30`. The order-two character of the first coordinate is
nonzero on `F0` (sum `30`), so it vanishes on `D`; the order-four
character is nonzero on `F1` (sum `15(1+i)`), so it also vanishes on
`D`. Hence the four first-coordinate counts of `D` are all equal and
`4 ∣ |D| = 30`, impossible. Equivalently, the mask of `D` would be
divisible by `Φ2·Φ4`.

The `N = 900` example was found by a structured LP search over
product/digit tiles and valuation-step pd complements in this lane; no
global minimality or priority claim is made. Specialist review of the
example and of pd-definition alignment is the residual.

## Period 42 is a test, not a proof

The six-point period-42 triple
`A = {0,7,14,21,28,35}`, `B2 = {6,7,20,21,34,35}`,
`B3 = {6,7,14,27,28,35}` in `ZMod 42` shares the pd complement
`1_{6Z}` **and** the actual common complement `6Z` of least period 6.
Only the prescribed-least-period strengthening fails: pairwise
least-period-42 complements exist, but no common complement has least
period 42. `replay.py` re-enumerates all `6^7` anchor transversals:
4368 and 378 pairwise least-42 witnesses, 0 for the triple, 6 common
complements (all least period 6). Period 42 therefore does not falsify
the pd ⟹ common-complement implication; it is a boundary control.

## Credits and boundaries

- **Fan–Kiss** (Shilei Fan, Gergely Kiss, "Positive-definite weak
  tilings in cyclic groups", arXiv:2612.15147, Dec 2026) own the general
  boundary: their Lemma 3.1 proves tiles in `Z_{p^K q^H}` with a common
  pd complement have a common actual complement (via two-prime
  Coven–Meyerowitz T1/T2), and their Sections 8–9 give a three-prime
  failure in `Z_{162000}`, lifted to a pd-tile in `Z_{324000}` that
  neither tiles nor is spectral. The example here is a smaller,
  independently searched and Lean-certified instance of the same
  three-prime phenomenon, not a new boundary.
- **Prajapati**: the unrestricted Coven–Meyerowitz T2 proof transported
  in `novel/426-coven-meyerowitz/` is Jitendra Prajapati's donor work
  (arXiv:2609.22280); specialist acceptance and license permission
  remain residuals for any package containing donor code. Nothing here
  uses donor code, and nothing here is a Palomar/FC submission.
- Classical ingredients: Coven–Meyerowitz, Łaba–Londner, and the
  Kiss–Łaba–Marshall–Somlai pd-tiling framework.

## Verification

```sh
bash check.sh /path/to/pinned-mathlib   # commit fc4f59e…, Lean 4.36.0
python3 replay.py                        # also passes under python3 -O
```

`check.sh` greps out `sorry`/`admit`/`native_decide`/custom axioms,
compiles with `-DwarningAsError=true`, audits the `#print axioms`
reports against the standard three, runs the exact-rational replay
(normal and `-O`), and kernel-replays the module with `leanchecker`.

Residual / next flip: specialist review (pd definition, priority,
minimality outside the product/digit template). Formalizing the
Fan–Kiss two-prime positive direction would require the classical
two-prime T1/T2 machinery and is not claimed here.
