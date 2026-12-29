# The sharp cost of joining two signed weighted paths

How many previously assigned signs must change after one more column arrives?
For two paths joined at their ends the answer depends sharply on the allowed slack.
Write R(ε) for the largest, over instances and feasible old signings, of the minimum
number of old signs changed. New signs are free. For **0 < ε ≤ 1/512** the result is

$$
\frac{\pi}{2\,2^{1/4}\sqrt{\varepsilon}}-11 < R(\varepsilon)
 < \frac{\pi}{2\,2^{1/4}\sqrt{\varepsilon}}.
$$

The theorem proves existence of a finite maximizing integer. Multiplication by
√ε and squeezing identifies the unique leading coefficient. The additive
constant 11 is an explicit uniform error, with no claim of optimality.

[Theorem and proof](Sharp.lean) · [Underlying path problem](Phase.lean) ·
[Self-contained reference](PathChallenge.lean) · [Literature comparison](PRIOR.md)

## Model

Each edge is a column supported on its two endpoints, with the sum of squared
entries at most one. Each column gets a sign. Every vertex requires its absolute
signed sum to be at most √2 + ε. Insertion joins two disjoint paths at their ends,
with an independently chosen weight at each end of the new column. Both the old
and new states must be feasible. This is worst-case repair from an existing
signing, without restricting how it was chosen. It differs from choosing the
old signing in anticipation of one particular update.

Multiply all entries by √2, giving the budget 2+d with d=√2 ε. Signs of old
entries can be normalized by multiplying rows and columns by signs. Choose a
root row sign, fix the next column sign to make its incident entry nonnegative,
then the next row sign to make the other entry nonnegative. Continue down each
path, choosing freely at zero. Apply the same column changes to both signings,
so the edit distance is unchanged. The bridge sign absorbs one of its entry
signs, leaving a relative polarity. Swap arms to put its lighter end first.
These elementary identifications explain the normalized Lean model. They are
not a separate formal theorem about arbitrary matrix representations.

## Proof

An arm has incoming and outgoing magnitudes aᵢ,bᵢ from the bridge out,
with b₋₁=1. A length m repair can be forced exactly when some m-edge arm has

$$
 b_{i-1}+a_i>2+d \quad(0\le i<m).
$$

Indeed choose the bridge sign to oppose the heavier endpoint load. The light
entry has magnitude at most one. If needed, reverse signs of the light arm up
to the first joint where the inequality fails. Internal absolute sums are
unchanged and that joint tolerates either sign. Conversely duplicate a rigid
arm. Equal versus opposite bridge polarities force reversal of one whole arm,
regardless of which feasible signs are chosen. This is the earlier
[exact criterion](https://github.com/Svyable/500/blob/b305c5941d92b2c846a9e81a8f544c1c82776eb1/research/path-signing-recourse/Phase.lean).

Put r=√d, so 0 < r ≤ 1/16. Start at x=0. One step takes x=1−bᵢ₋₁
to y=1−bᵢ. Write Δ=y−x and L=r²+xy. Rigidity and the disk constraint
give Δ>L, hence the deficits increase. The crucial exact identity is

$$
 \arctan(y/r)-\arctan(x/r)=\arctan(r\Delta/L).
$$

**Upper bound.** Each step gains at least arctan r. The last deficit is at
most one. Thus (m+1) arctan r ≤ π/2. Since arctan r ≥ r/(1+r²) and
πr/2 < 1, this gives mr < π/2.

**Lower bound.** Use s=r²+r⁴ and take a=1+x+s, b=√(2−a²), y=1−b.
Every joint is strictly forced, even in the presence of ties elsewhere.
While x ≤ 1/5 the step exists and x ≤ y ≤ 1/3. The identity

$$
 \Delta=L+\Delta^2/2+r^4+sx+s^2/2
$$

makes the error summable. From L ≥ 2rx, s ≤ 2r² and L ≥ r²,
the last three terms together are at most 2rL. First obtain Δ ≤ 2L,
then Δ ≤ (1+2r+Δ)L. Thus the angle after i steps is at most
ir(1+2r) + rx. If ir+10r ≤ π/2 this forces x ≤ 1/5. Otherwise the
complementary angle is at most 5r, contradicting ir ≤ 2 and x ≤ 1/3.
Induction constructs every length satisfying mr+10r ≤ π/2. The first
unattainable integer is one beyond the maximum, giving the extra unit of error.

## Verification and scope

The single target is Phase.sharpPi. Run bash check.sh in this directory with
elan and Python 3. The script builds with warnings fatal, checks named axiom
lists, replays both modules against their imports, and checks the named
transitive export in NanoDa. The replay uses leanchecker in separate processes.
The integer controls check small arms separately. The Comparator reference carries
a complete proof to keep it free of placeholders. Its statement and definitions
are at the top for review. Its proof reproduces the needed development from the
two source files, so it is not an independent mathematical derivation. A changed
error bound tests whether Comparator actually enforces the statement.

For a mechanical preflight use comparator.json at the repository root. No registry submission or acceptance is claimed.
