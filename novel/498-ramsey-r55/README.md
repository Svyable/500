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

## Goodman dichotomy split (orbit-45 follow-up)

The undecided 330-variable orbit-45 instance above splits exactly.
For a (5,5)-good coloring of K₄₅ with red degrees `dᵥ` and
monochromatic codegrees `c` (common red neighbours for a red pair,
common blue neighbours for a blue pair), Goodman's identity
(classical, Goodman 1959) gives
`2·Σ_pairs c = 19800 + 3·Σᵥ(dᵥ−22)²`.  Hence either some pair has
`c ≥ 11` — and `c ≤ 13` by the imported `R(3,5) = 14` — or every
degree is 22 and every codegree is 10: the conference parameters
`srg(45,22,10,11)`.  This dichotomy formulation is Proposition 3.1
of spectral_interlacer, "Local structure of a hypothetical
(5,5)-good conference graph on 45 vertices" (rStation 2026,
unrefereed) — credited, not ours.  In the free C₃ orbit family a
witness pair is, up to orbit permutation, per-orbit rephasing and
complement, internal `((0,0),(0,1))` or cross `((0,0),(1,0))` with
red witness edge (single-orbit phase reflection is *not* a family
symmetry; all three internal pairs of an orbit share colour and
codegree, which is what makes the internal normal form work).
Seven branches therefore cover the family: `internal-{11,12,13}`,
`cross-{11,12,13}`, `conf` (`goodman_sat.py`).

**PURE (Lean, `Goodman45.lean`, core only, exit 0,
`-DwarningAsError=true`, axioms `[propext, Classical.choice,
Quot.sound]`):** `goodman_dichotomy` (the arithmetic split from
the identity as explicit hypothesis), `redDeg_eq_orbitDeg`
(phase-independent degree `2zᵢ + Σ_{j≠i} sᵢⱼ`),
`internalCodeg_eq` (internal codegree `1 + Σⱼ pairCount(eᵢⱼ·)`,
complement pattern if `zᵢ` blue), `cross_sum_eq` (★:
`Σ𝒹 commonRed((i,0),(j,𝒹)) = 2(zᵢ+zⱼ)sᵢⱼ + Σ_{k≠i,j} sᵢₖsⱼₖ`),
and `conf_cross_eq` (conference corollary
`2(zᵢ+zⱼ)sᵢⱼ + Σ_{k≠i,j} sᵢₖsⱼₖ + sᵢⱼ = 33`).
`check_goodman.py` independently validates the identity, the
dichotomy, all orbit formulas, the WLOG normalisation and the
encoder semantics on random colorings, with conference-parameter
boundary and all-red/perturbed falsifier controls; it passes under
`python3` and `python3 -O`.

**Computational residue (not a bound; full table in
`cert_goodman.json`):** every branch resisted the allotted runs —
CaDiCaL 300–330 s UNKNOWN on all seven branches (814,296 K5
clauses; conf encoding 283,035 vars / 1,393,831 clauses), Glucose
UNKNOWN on cross-13, CaDiCaL with `--codeg13` (mono codegree
≤ 13 on all 330 pair types, 304,662 vars / 1,470,930 clauses)
UNKNOWN at 420 s on internal-13, cross-13, internal-11 and conf
(the `--deg-sort` encoding in those runs was vacuous — ITotalizer
rhs literals are only implied by the sum, verified by brute
force; corrected in code, not rerun), CP-SAT with all redundant linear constraints
(codegree ≤ 13 on all 330 pair types, Goodman type-sum, ★,
internal pairCount) OOM-killed in presolve on cross-13, and the
`s`-matrix-only conference relaxation UNKNOWN at 120 s.  No
coloring at 43–45 was found and no branch is UNSAT.  The exact
wall is now branch-shaped: decide one of the seven instances
(cube-and-conquer on z-count/degree cubes with DRAT logging is
the concrete next step; `--codeg13 --deg-sort` redundant
constraints and `--zcount/--deg0/--deg1` cubes are in
`goodman_sat.py`), or exhibit a (5,5)-good coloring.  Until then
the published window `43 ≤ R(5,5) ≤ 46` is unchanged.

## Deg-23/24 DRAT wall (Dec 22 2026)

Internal-13 deg0=23/24 each split into exactly four row-type
cubes; six are UNSAT at <=1,697 conflicts, leaving exactly the
a=1, b=9 types (1,9,0,4) and (1,9,1,3) UNKNOWN at 30,000
conflicts. Calibration DRUP proof (deg0=20): 46,333 lines,
1,995,594 bytes, ~710 bytes/conflict -- storage is not the wall,
independent verification is. A bound=0 `CardEnc` top-regression
bug was caught and fixed in `goodman_sat.py`. No branch closed.
Detail: `DRAT-WALL.md`, `cert_drat_wall.json`, `drat_probe.py`,
`check_drat_wall.py`.

## Replay

```sh
python3 novel/498-ramsey-r55/check_ramsey498.py
python3 -O novel/498-ramsey-r55/check_ramsey498.py
python3 novel/498-ramsey-r55/check_goodman.py
python3 -O novel/498-ramsey-r55/check_goodman.py
python3 novel/498-ramsey-r55/check_drat_wall.py
python3 -O novel/498-ramsey-r55/check_drat_wall.py
cd novel/498-ramsey-r55
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o Ramsey498.olean Ramsey498.lean
ls Chunk*.lean | xargs -P 4 -I{} sh -c \
  'LEAN_PATH=. lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o $(basename {} .lean).olean {}'
LEAN_PATH=. lean +leanprover/lean4:v4.36.0 -DwarningAsError=true Main.lean
LEAN_PATH=. lean +leanprover/lean4:v4.36.0 -DwarningAsError=true Goodman45.lean
```

CI: `.github/workflows/ramsey498.yml` (exact-head, axiom audit).
