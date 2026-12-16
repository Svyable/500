# Erdős #588 mechanism extraction + clone targets

Date: 2026-12-16. Lane: mechanism/clone scan only. No replay, no
registration check, no upstream action.

Donor: `tokengr1nder/Erdos588@aebd8ab627eee5789942ed4939baf9f8d441126b`
(Apache-2.0 original contributions; adapts Epoch Research's Erdős 101
Lean proof, CC BY 4.0; FC statement/definitions Apache-2.0). Upstream
FC PR #10616 open, reports standard axioms only, Palomar registration
pending per PR body. Label: **CLAIM, verified-as-stated by donor +
upstream PR checks; not independently rebuilt by us.** The mathematics
below is read from the pinned source (README, `Cap.lean`,
`From588.lean`, `Geometry/Basic.lean`, `Geometry/DenseAt.lean`,
`Sweep/Core.lean`, `Sweep/Phase.lean`, `Solution.lean`,
`Official.lean`, `formalization.yaml`), not re-proved.

Statement (FC-exact): for every fixed `k ≥ 4`, `f_k(n) = o(n^2)`,
where `f_k(n)` is the max number of lines containing exactly `k` of
`n` points in `ℝ^2` with no `k+1` collinear. No rate. `k = 3` is
false (`f_3(n) ~ n^2/6`, cubic curve).

## Mechanism diagram in words

```
failure of ∀k≥4 o(n²)
  │  Cap.lean: choose ONE fixed K ≥ 4, density q>0,
  │  arbitrarily large A, no K+1 collinear, |A|² < q · rich_K(A)
  ▼
shear + dualize (From588.lean)
  │  point (v,h) ↦ wire y = v·t + h   (v = x₁ + c·x₂ injective)
  │  rich line (exactly K points) ↦ site z=(t,y), sites distinct
  │  mark ANY 4 of the K points on the line (slot : Fin 4 ↪ W)
  │  carry cap: EVERY crossing (t,y) has ≤ K wires through it
  ▼
FourDiagram interface (Geometry/Basic.lean) — density δ=1/q, zero loss
  │  vel_inj, pos_inj, slot, on_wire, cap
  │  two shared wires determine the site (eq_of_two / pair_inj)
  ▼
sweep (Sweep/Core.lean + Sweep/Phase.lean)
  │  allowable sequence; event block = concurrent wires, |block| ≤ K
  │  boundary loss of an m-block charged m(m−1) = ordered pairs;
  │  each ordered wire pair crosses at most once ⇒ total ≤ n²
  │  averaging over shifts s<k: ∃s, k·boundaryMass(s) ≤ n²
  ▼
exclusion (Solution.lean, Epoch 101 core)
     stationary limit → gauge descent → algebraic periods →
     projective chart → broad/hyperplane cases → dense additive
     tables → PacketObstruction avoids ≤3K last-step choices →
     contradiction. Hence ¬DenseFailure, hence o(n²) for each fixed k.
```

## Exact lemma interfaces

1. **Cap selection** (`Cap.denseAtCap`, `Cap.ambientCap`,
   `ambientCap_of_failure`): `denseAtCap k := 4 ≤ k ∧ ∃ q>0, ∀ N,
   ∃ A, N ≤ |A| ∧ NonCollinearFor (k+1) A ∧ |A|² < q·richLineCount A k`.
   Failure of the full `∀k≥4` statement selects a single
   noncomputable `ambientCap = K` once, before `n → ∞`. Every later
   constant may depend on `K`; nothing is uniform in `k`, no rate.
2. **Wire** (`From588.speed/shear/diagram`): shear parameter `c`
   avoiding finitely many bad values makes `speed c x = x₁ + c·x₂`
   injective on `A`. Wire of point `x` is `y = speed(c,x)·t + x₂`;
   velocities distinct (`vel_inj`), so two wires cross at most once.
   A determined line is `dualLine c z` for a unique site `z`
   (`site`, `pos_inj`): rich lines become distinct crossings.
3. **Marking rule** (`From588.marks`): arbitrary 4-subset
   (`exists_subset_card_eq`), `slot : R → Fin 4 ↪ W`. No extremal or
   canonical choice — any four witnesses. Needs `4 ≤ |pointsOnLine|`,
   from `ambientCap_four.trans` rich: **this is where `k ≥ 4` enters
   the construction**, and `k=3` is genuinely false, so four is the
   minimal rigid mark (two wires pin the site; four give the
   cross-ratio/additive-table constraints the exclusion consumes).
4. **Concurrency cap carried** (`FourDiagram.cap`,
   `From588.line_bound`): `∀ t y, #{w | vel w·t + off w = y} ≤ K` —
   at *every* crossing, not only rich sites, proved from
   `NonCollinearFor (K+1)` via the dual line. Rich lines have
   exactly `K` points (≥K by richness, ≤K by cap). Crops and
   permutations preserve `cap` and all four names.
5. **Density interface** (`DenseAt/DenseFailure`,
   `denseFailure_of_cap`): `∃ δ>0, ∀ N, ∃ n≥N`, a `FourDiagram` on
   `n` wires with `≥ δn²` sites. Density loss is zero (`δ=1/q`);
   only four witnesses per site are named.
6. **Boundary charging** (`Sweep.Tape`, `Sweep.phase_exists`,
   `bad_phases_le`): tape = allowable sequence, `block t` =
   concurrent wires at event `t`, `block_le : |block t| ≤ K`,
   `pairs_le : Σ_t |block t|·(|block t|−1) ≤ n²` (ordered pairs,
   each crosses once). A block of size `m` straddles a rank-band
   boundary in at most `m−1` of `k` phases (`bad_phases_le`, needs
   `m−1 < k`, i.e. band width `k ≥ K` — cap enters here); weighting
   by `m` gives `m(m−1)`, exactly the ordered-pair count. Averaging:
   `∃ s<k, k·mass(boundarySteps k s) ≤ n²`. **This is the
   generalization step**: at `K=4` boundary loss is trivially
   bounded; for large fixed `K` the pair charge absorbs it with a
   `K`-independent total. Later rank/sampling estimates may depend
   on `K`.
7. **Exclusion** (`Solution.not_denseFailure`): Epoch 101 core —
   stationary ergodic drawing, gauge descent, algebraic periods,
   projective chart, two cases giving dense additive tables,
   `PacketObstruction` avoiding at most `3K` last-step choices per
   start/earlier step (**fixed `K` essential**: `3K` forbidden
   choices is finite avoidance only because `K` does not grow with
   `n`), finite polynomial certificates, original four marked
   positions retained.
8. **Asymptotic step** (`Main.erdos_588_proved`,
   `Official.erdos_588`): pure contradiction —
   `¬productStatement → denseAtCap K → DenseFailure → False`;
   transport product-plane ↔ Euclidean statement
   (`OfficialBridge`). No explicit rate is extracted.

**Where fixed-`k` is used:** cap chosen once (1); band width `k≥K`
with `K`-dependent rank estimates (6); `3K` finite avoidance (7).
Diagonal `k(n)→∞` is not covered and not needed: the trivial pair
bound `f_k·k(k−1) ≤ n(n−1)` already wins for growing `k`; the whole
content is fixed `k`. **Where `k≥4` is used:** marking (3) plus the
exclusion's four-point rigidity; `k=3` falsified by cubic curve.

## Clone scan — plan inherits, status never

Abstracted plan: **mark a small rigid subset (4), carry the full
concurrency cap `K` as a separate fixed parameter, charge boundary
losses to pairs that meet at most once.** Ranked for Sven's lanes:

### 1. Erdős 460(iii) — phase averaging / in-window ScaleBlock (best clone)

The sweep interface (`Tape` + `phase_exists`, ~100 lines) is
self-contained combinatorics, and 460's surviving route is exactly a
phase/boundary problem: `k`-proportional in-window ScaleBlock,
choose a good shift/scale, boundary mass small. Clone: blocks =
offset sets killed in a band, phases = shifts of the window,
boundary mass = rough weight straddling band edges.

- **Bridge lemma to prove:** a 460 `Tape` instance — blocks `B_t`
  with `|B_t| ≤ K` (cap analog: bounded offsets per band event) and
  pair budget `Σ_t |B_t|(|B_t|−1) ≤ C·(window pair count)`, yielding
  `∃ shift s<k, k·boundaryMass(s) ≤ pair budget`.
- **Falsifier/kill:** wire pairs cross *once ever*; 460 pairs
  `(offset, prime)` recur with period `p` (#284 periodicity), so
  inside a window of length `L ≫ p` the same pair is charged many
  times and `pairs_le` fails unless the window is `≤` period or the
  charge is normalized by `L/p`. Kill criterion: exhibit windows
  where `Σ_t offDiag(B_t) / (distinct pairs)` grows unboundedly at
  the `k`-proportional scale — the greedy-adversary falsification of
  window-free ScaleBlock is already this control in embryo. If the
  ratio is bounded at `k`-proportional windows, the clone is live
  and `phase_exists` ports nearly verbatim.

### 2. Erdős 652 — bipartite distinct distances / rich circles (geometry-native, dualization wall)

Rich-circle analog: no `K+1` concircular, mark 4 on each rich
circle, cap `K`, charge boundary to pairs (two circles cross ≤2
times, still bounded). Would feed `α(k)→∞` incidence side.

- **Bridge lemma to prove:** a dualization sending points to
  1-parameter wires and rich circles to crossings with cap preserved
  (inversion does this only for circles through one fixed point —
  which collapses back to #588).
- **Falsifier/kill:** a point lies on a 2-parameter family of
  circles, so there is no wire; three marks determine a circle but
  `eq_of_two`/allowable-sequence sweep has no analogue. Kill unless
  the configuration is restricted (circles through a fixed point, or
  equal-radius/unit-distance where centers dualize to circles again).
  Exact wall: **no 1-parameter dual**, plan dies at step 2, before
  charging. Status: do not burn until a dualization is named.

### 3. Kleitman e(21,4) / matching — pair-charging already native (low marginal value)

Mark-4 + cap has a formal analog (no 4 pairwise disjoint = cap;
trigger rows = marked subsets; dual slack charged to pairs), and
pair-charging is already the native language (T5 rows, LP dual).

- **Bridge lemma to prove:** a boundary-averaging statement turning
  the computational LP optimum (gap 4,609→0, primal = P indicator)
  into an exact dual certificate with pair-charged support.
- **Falsifier/kill:** `phase_exists` gives *existence of a good
  shift by averaging*, not an exact certificate; e21's wall is
  exact dual + Lean bridge, which averaging does not produce. Kill
  criterion: if dual support must be exact/rational with bounded
  denominator, the clone contributes nothing beyond existing
  pair-counting. Rank last.

### Scanned and rejected

- **241** (B₃ / square energy): additive, no wires or crossings;
  mark-4 has no rigidity meaning. No clone.
- **FC answer-sorry 819/321/1186/513/188**: none is incidence
  geometry (Sidon-type, Ramsey-type, van der Waerden density,
  max-term constant, plane partition). No wire dual. No clone.
- **Rich planes in ℝ³** (not a live lane): dual planes meet in a
  line, two wires do not pin a site; `eq_of_two` needs three.
  Named only as the shape a future incidence lane would face.

## Exact walls

- Donor proof not independently rebuilt here; registration
  unconfirmed (PR #10616 says pending). Mechanism extraction is
  source-read, label CLAIM/verified-as-stated, donor credit Epoch
  Research (101 core) + tokengr1nder (generalization), AI agents
  credited by donor.
- Clone 1 wall: pair recurrence vs pair-crosses-once.
- Clone 2 wall: no 1-parameter dual for circles.
- Clone 3 wall: averaging ≠ exact certificate.
- Nothing here inherits #588's proof status; each clone earns its
  own bridge lemma or dies by its falsifier.
