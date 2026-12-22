# Atlas #498 — deg-23/24 DRAT wall, quantified (Dec 22 2026)

**Verdict: EXACT WALL, narrowed. No closure.** R(5,5) remains open
in 43 ≤ R(5,5) ≤ 46; no Goodman branch, orbit family, or coloring
is decided here. Timeouts and budget exhaustions are UNKNOWN,
never UNSAT. Full numbers in `cert_drat_wall.json`; replayable
probe in `drat_probe.py` (python-sat, not CI); split arithmetic
and labels checked by `check_drat_wall.py` (CI, both modes).

## Row-type split (exact partition)

Gauge forces orbit-0 row patterns into {000,001,011,111}. With
a=#weight3, b=#weight2, c=#weight1, d=#weight0 over the other 14
orbits and z₀=1: a+b+c+d=14, deg₀=2+3a+2b+c, internal
codegree=1+3a+b (pairCount by weight is 0,0,1,3). Every internal
(codegree, deg₀) in the window has only 2–4 types. At the wall:

- internal-13, deg₀=23: (4,0,9,1), (3,3,6,2), (2,6,3,3),
  (1,9,0,4)
- internal-13, deg₀=24: (4,0,10,0), (3,3,7,1), (2,6,4,2),
  (1,9,1,3)

## Probe results (CaDiCaL via python-sat, --codeg13 encoding)

Six of eight cubes are UNSAT at ≤1,697 conflicts (≤4.6 s each).
The wall is exactly the two a=1, b=9 cubes — many weight-2
patterns — both UNKNOWN at a deterministic 30,000-conflict budget
(deg23: 41.9M propagations; deg24: 57.3M). Combined with the
prior deg₀=20/21/22 UNSAT cubes, internal-13 is reduced to these
two hard type cubes; it is **not** closed, and the other six
Goodman branches are untouched by this probe. Wall-clock
interrupt did not fire inside `solve_limited`; conflict budgets
are the deterministic control.

## DRAT feasibility (calibration)

internal-13 deg₀=20 rerun with proof capture: UNSAT, 2,812
conflicts, 16.4 s solve; DRUP proof 46,333 lines / 1,995,594
bytes (19,194 additions, 27,139 deletions, max width 127, ends
in empty clause; SHA-256 in cert). That is ~710 bytes/conflict:
even a hypothetical 300k-conflict hard-cube proof extrapolates to
~213 MB — storage is not the wall. Verification is: no
independent drat-trim check was run, and no proof is retained in
the repo (hash only). Encoding build (20–121 s for ~1.46M
clauses) dominates the easy cubes; cache clauses before scaling.

## Falsifier caught in-probe

First type-cube run reported instant UNSAT everywhere: PySAT
`CardEnc` with bound=0 reports `nv=0`, and `Enc.card` let
`self.top` regress to 0, so later auxiliary variables collided
with existing ones. Those results were discarded, `Enc.card`
now takes `max(self.top, enc.nv)`, and the checker guards the
regression. Perturbed types (4,0,9,2), (1,9,0,5) are rejected by
the exact table; deg₀=25 is arithmetically typed but outside the
imported [20,24] window.

## Next flip

Subcube the two a=1, b=9 types (second-orbit row type, zcount,
or deg₁), portfolio solver, DRAT capture to workspace storage
with independent verification — then clone the type split to
internal-12/11. Or exhibit a (5,5)-good coloring at 43–45.
