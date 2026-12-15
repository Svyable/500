# Atlas #498 — Ramsey R(5,5): exact wall, Lean checker core, orbit search residue

## Verdict

**EXACT WALL. R(5,5) is not solved.** The published window is unchanged:
43 ≤ R(5,5) ≤ 46 (lower: Exoo 1989, a (5,5)-good coloring of K₄₂;
upper: Angeltveit–McKay, arXiv:2409.15709). No coloring of K₄₃, K₄₄ or
K₄₅ without a monochromatic K5 was found, and no nonexistence result
is claimed. A K₄₅ witness would have decided R(5,5) = 46 against the
published upper bound; a K₄₃ witness would already refute the
McKay–Radziszowski conjecture R(5,5) = 43. Neither exists here.

## What is proved (PURE, Lean core only, no Mathlib)

`Ramsey498.lean`, exit 0, `-DwarningAsError=true`, zero sorry, no
native decision procedure:

- `check_sound`: for every packed certificate and every `n`,
  `check cert n = true` implies no five vertices `a<b<c<d<e<n` span a
  monochromatic K5 in the packed coloring. The checker tests one mask
  per 4-tuple: a red K4 must have empty common red neighbourhood above
  `d`, dually blue. Axioms: `[propext, Classical.choice, Quot.sound]`.
- `orbitVar_shift` / `orbitRed_shift`: the free order-3 orbit encoding
  on 45 vertices (15 orbits, 330 bits: 15 internal-triangle bits +
  3 phase-difference bits per orbit pair) is exactly C₃-invariant.
  `orbitVar_lt_330`: indices lie in the 330-bit certificate.
  Axioms: `[propext, Quot.sound]`.
- Controls: `check cert42 4 = true` and `check 0 0 = true` (boundary),
  `check certAllRed5 5 = false` and `check cert42Flip 42 = false`
  (falsifiers; flipping edge {0,12} of the 42-certificate creates 23
  monochromatic K5s, first `{0,1,2,3,12}`).

## Classical formalization (not new mathematics)

`Chunk42_*.lean` + `Main.lean`: kernel `decide +kernel` in seven
chunks by first vertex verifies the 42-vertex certificate against all
C(42,5) = 850,668 five-subsets, giving `cert42_noMono` and
`ramsey55_lower_43` (not every 42-vertex coloring has a mono K5, i.e.
R(5,5) ≥ 43 in this encoding). The certificate is the first graph of
McKay's public `r55_42some.g6` (425 edges, degrees 19–22, graph6
SHA-256 in `cert.json`), retrieved via the scinet-ai witness file and
independently decoded and re-verified here. Credit: Exoo (1989),
McKay–Radziszowski. Axioms for `cert42_check`: `[propext, Quot.sound]`;
for `ramsey55_lower_43`: standard three.

`Chunk41_*.lean`: the circulant 41-vertex coloring with red distances
{1,2,3,5,7,10,13,15,16,17} (the positive control of the pre-existing
`scripts/check-ramsey498-circulant.mjs`, which already killed the
circulant class at 42–45) is likewise kernel-checked. Classical.

## Computational search residue (not a bound)

Full table in `cert.json` (`search_residue`), replayable sources
`orbit_sat.py` (needs python-sat, not in CI) and `search_sa.c`:

| route | n | result |
|---|---|---|
| order-3 orbit SAT (CaDiCaL, degree window [n−25,24] from published R(4,5)=25, z-sorted + phase-gauge symmetry breaking) | 42 (287 vars, 589,676 clauses) | UNKNOWN at 240 s |
| order-3 orbit SAT | 45 (330 vars, 843,077 clauses) | UNKNOWN at 240 s |
| orbit SAT positive control | 30 | SAT, mono 0 (encoder not vacuous) |
| SA free, circulant-41 seed | 43 / 44 / 45 | best mono 64 / 135 / 211 (240 s) |
| SA free, Exoo-42 seed | 43 / 44 / 45 | best mono **2** / 54 / 105 |
| SA orbit-3 | 42 / 45 | best mono 117 / 285 |

The n=43 coloring with exactly 2 monochromatic K5s
(`rows43_best` in `cert.json`, mono sets `{2,23,29,35,37}` and
`{17,23,29,35,37}`) matches the known "2-defect" near-miss level; it
is not (5,5)-good and not claimed novel. The orbit-42 best coloring
is C₃-invariant with 117 mono K5s — the orbit family is far from
good at SA temperatures tried, and SAT did not decide it. Timeouts
are UNKNOWN, never UNSAT.

## Exact wall / next flip

One lemma/object flips this: either (i) a (5,5)-good coloring at
n = 43, 44 or 45 (any symmetry class; the order-3 family at 45 is
the seed board's first assignment and remains undecided by the SAT
runs above — a longer/portfolio SAT run with DRAT logging, or
cube-and-conquer on the 330 orbit variables, is the concrete next
step), or (ii) a nonexistence proof at 43/44/45, which on published
evidence needs Angeltveit–McKay-scale gluing/LP machinery, not a
generic encoding. Until then every finite search here is residue,
never a uniform claim.

## Replay

```sh
python3 novel/498-ramsey-r55/check_ramsey498.py
python3 -O novel/498-ramsey-r55/check_ramsey498.py
cd novel/498-ramsey-r55
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o Ramsey498.olean Ramsey498.lean
ls Chunk*.lean | xargs -P 4 -I{} sh -c \
  'LEAN_PATH=. lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o $(basename {} .lean).olean {}'
LEAN_PATH=. lean +leanprover/lean4:v4.36.0 -DwarningAsError=true Main.lean
```

CI: `.github/workflows/ramsey498.yml` (exact-head, axiom audit).
