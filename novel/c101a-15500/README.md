# Erdős #617 · A uniform cutoff of 15,500

**Theorem.** For every integer $r\ge15{,}500$, every coloring of the edges of $K_{r^2+1}$ with $r$ available colors has an $(r+1)$-vertex set on which some color is missing. The coloring may omit colors globally. In the notation of [Tao's C101a](https://teorth.github.io/optimizationproblems/constants/101a.html), the least uniform cutoff satisfies $R\le15{,}500$.

This covers the 1,500 additional integers from 15,500 through 16,999 relative to [the 17,000 submission](https://github.com/teorth/optimizationproblems/pull/846). The full [Erdős–Gyárfás conjecture](https://github.com/google-deepmind/formal-conjectures/blob/44b2fec0f6569f6c28d3f21218df1d903f960496/FormalConjectures/ErdosProblems/617.lean#L42-L47) asks for $R=3$. There is no claim here about priority or the optimal cutoff.

## What changed

The starting point is [wanli1145's 17,000 proof](https://github.com/wanli1145/erdos-617-cutoff-17000/tree/a25bdef7621d8f5017abedc499c74dc741a4c023). We keep its load cap, signed block-size estimates and separate light-row costs. These build on [Rob Sneiderman's 20,000 proof](https://github.com/Robby955/erdos-617-fixed-cases/tree/8936756814f61542811d4b2652d630baee9da950/cutoff-20000), including the two-row rank exchange, and [André Röhrig's fractional matching estimates](https://github.com/AndreRoehrig/optimization-constants-certificates/tree/08f9d3795bdcbfa2bdba6e7b618c4f0b4083fdf8/balanced-coloring-200000). See [the 17,000 argument](https://github.com/wanli1145/erdos-617-cutoff-17000/blob/a25bdef7621d8f5017abedc499c74dc741a4c023/paper/PROOF.md) for the downstream estimates.

The new step is [a one-fifth theorem](Pair.md) on the two largest pivot deficits, proved in [Fifth.lean](Fifth.lean). Two changes work together. A count in all other parts forces a lower bound on the number of outsiders assigned to the most deficient part. In each part we first charge only a bounded subset of the marked outsiders. The lower bound on assignments then rules out truncation. This avoids the earlier need to bound every marked set in advance.

For $r\ge10{,}000$, under the pivot and missing-pair hypotheses, the two largest integer deficits satisfy $m+n>r/5$. The prior credit was $0.162r$. The new argument has its own [16 rational bands](check_pair.py). This intermediate lemma alone gives no cutoff at 10,000.

## Why 21 tests suffice

Assume there is no witness. The pivot reduction supplies $r$ nonnegative normalized deficits $d_i=1-|C_i|/r$ with total less than one. Set aside the two guaranteed rows. The sum on the rest is less than $0.8$. A rank-17 test with parameters $(A,a)$ succeeds if some 17 rows leave total at most $A$ and individual deficits at most $a$ outside. The initial pair can be enlarged to 17, so the first total budget is available.

If the current total budget is available, choose the 17 heaviest rows. Failure forces at least 18 deficits strictly greater than $a$. Even if both original rows occur among these 18, at least 16 remain. The next step always starts from the same original pair.

* For tests 1 through 20, take 15 additional rows. The next total budget is $0.8-15a$. This is the next line of [cases.txt](cases.txt).
* After test 20 the budget is $0.1445849615$. If test 21 also fails, take 16 additional rows. The residual sum would be less than $0.8-16(0.0520117187)=-0.0321874992$, contradicting nonnegativity.

Thus one test succeeds. For each test [profiles.txt](profiles.txt) supplies a complete sequence of growth intervals. The 267 intervals use 1,068 fitted profiles. The least terminal charge among the 21 sequences is $1.0073435681>1$. Growth cannot cross an entire sequence since total mass is at most one. The inherited frame and partition argument then contradicts failure of the coloring conclusion. In Lean this is the chain from `CaseA.seed_exists` through `frame`, `state` and `impossible` in the regenerated `Bound.lean`.

## Proof and verification

[Atlas617.lean](Atlas617.lean) gives the Formal Conjectures formulation with the lower endpoint raised to 15,500. The generated `Balanced15500.missing` works for arbitrary finite vertex types and unordered nonloop edges. `colors` counts colors on increasing pairs and `cutoff` bounds the least uniform threshold. All three and the wrapper are unconditional. The numerical optimizer is outside the proof. Lean checks the explicit rational witnesses by arithmetic in each field of every band.

[prepare.py](prepare.py) takes a local copy of the pinned prepared project. It checks upstream hashes, copies only required sources, replaces the two-row proof, lowers the uniform size parameters, regenerates all tables and the selector, and checks the [93 output hashes](sources.sha256). Two broad imports are narrowed and a third file now imports the field lemma explicitly. The earlier template and comparison files are excluded. The independent rational checks use Python 3.11+ and its standard library. The build uses Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The external files are reconstructed from their authors' repositories.

From this directory on Linux, use a fresh output directory. Upstream preparation downloads two pinned archives. Its `--sne` and `--roe` switches also accept local copies.

```sh
here="$PWD"
tmp="$(mktemp -d)"
git clone https://github.com/wanli1145/erdos-617-cutoff-17000.git "$tmp/wan"
git -C "$tmp/wan" checkout --detach a25bdef7621d8f5017abedc499c74dc741a4c023
(cd "$tmp/wan" && python3 -IBS prepare.py)
python3 -IBS prepare.py "$tmp/wan/project" --out "$tmp/atlas"
cd "$tmp/atlas/lean"
sha256sum -c "$here/sources.sha256"
ulimit -s 65536
export LEAN_NUM_THREADS=2
lake exe cache get
lake build +Atlas617
lake env python3 -IBS "$here/replay.py" --jobs 2
```

[replay.py](replay.py) checks the six axiom reports against `propext`, `Classical.choice` and `Quot.sound`, then replays each of the 90 project modules individually with Lean's kernel. This is a project-module audit against imported Mathlib. The donor's external verifier reports apply to its original target only.

Prepared with OpenAI Codex for Svyable's Proof Atlas.
