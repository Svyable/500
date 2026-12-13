# Atlas 476 lane #6 · Two-row wall, third-row exchange, char-5 residual

**Verdict: NOT SOLVED.** Rank-six Rota basis (arbitrary matroids, and
characteristics 2, 3, 5) remains open. This packet pins the exact wall
for the coupled two-row exchange and the exact char-5 residual; it
does not close either.

## The six obstruction boards and why two rows cannot close them

Under the two-block hypothesis (`Blocks` in `Rota.lean`), failure of
two-row completion is exactly classified (`failure_iff`, Lean): common
balanced labels `f` on row X, `g` on row Y, and an odd-weight word `v`
with board `j` equal to `{(x,y) : g(y) = v_j ⊕ f(x)}` for all six
columns. **Wall (Lean, `Wall.lean: two_row_wall`):** in sign form,
balanced `F, G` (product −1) and odd `S` (product −1) admit no
permutations with `G(q j) = S j · F(p j)` — products give `−1 = 1`.
Permuting only the last two rows therefore *never* closes an odd
board; **a swap in a third row is necessary**, not an artifact of the
proof. Census (exact checker): all 640 (odd `v`, balanced `f`) pairs
incompletable; all 640 even pairs completable — parity is the whole
obstruction at board level, and even is the sharp boundary.

## Coupled exchange closes them (existing Lean, sharp example)

`rota_nearby` (Lean, `Rota.lean`): under `Blocks` on the six boards
plus the `Nearby` five-element tests, one swap in a chosen third row
through a pivot column, coupled with permuting the last two rows,
always completes to six bases, for arbitrary matroids. The F₁₁
example (`example.py`, replayed by `check_wall.py`) is sharp in the
relevant sense: identity boards are exactly the odd obstruction
(three reversed, three aligned, no extra edges), two-row completion
impossible, and exactly 12 of 20 one-swap third-row exchanges close —
so the third row must move, but not every move works; `Nearby` is the
sufficient test separating them. A counterexample to rank-six Rota
must evade `Blocks`+`Nearby` for every layout, row order and pivot
(sparse boards, e.g. six parallel copies of one basis, already evade
`Blocks` while having easy cyclic solutions).

## Characteristic-5 residual: MUB sextuples exactly

Marked-contraction identity (written + computational, see
`novel/476-rota-char5`): two-mark value `1 − tr(QᵢᵃQⱼᵇ)` in char 5.
**Algebra core (Lean, `Wall.lean`):** `1 − t = 0 ↔ t = 1` in `ZMod 5`,
so a sextuple undecided by two marks is pairwise mutually unbiased;
three-mark discriminant: `s + s⁻¹ + 3 = 0` multiplied by `s ≠ 0`
is `(s−1)² = 0` in char 5 (discriminant `9−4=5=0`), and Lean proves
`(s−1)² = 0 ↔ s = 1` (inverse form censused in the checker), so under pairwise MUB, three marks decide
unless every triple trace is 1. Coefficients `c₆ = 199065600` vanish
mod 2, 3, 5 (Lean boundary check), so chars 2/3 need a different
identity entirely.

Labels: wall + char-5 algebra **Lean** (exit 0, `-DwarningAsError`,
axioms ⊆ standard three, zero sorry); census + F₁₁ replay
**computational** exact checker (`check_wall.py`, `python3 -O`);
exchange theorem existing Lean in `Rota.lean`; marked identity
written/computational in the char5 packet, not reproved here.
Run `bash check.sh`. No Palomar/upstream/external action.

## Residual / exact flip

1. **Matroid:** layouts evading `Blocks`+`Nearby` everywhere. Flip:
   a sparse-board analogue of `failure_iff` (boards with minimum
   degree < 3) plus an exchange that closes it, or a propagation
   argument covering sparse and dense boards uniformly.
2. **Char 5:** pairwise MUB sextuples with all triple traces 1 (and
   higher rigidity). Flip: construct one (tensor-product MUB triples
   in dim 2⊗3 are the first computation) and test decomposition
   directly, or prove the rigidity ladder contradictory for six bases.
3. **Char 2/3:** an identity whose coefficients are not all divisible
   by 2 resp. 3; marked diagonal forms provably cannot supply it.
