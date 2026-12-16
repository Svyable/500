# Erdős–Kleitman matching numbers: e(13,4), e(14,4), e(17,4)

Standalone statement and proof snapshot. `e(n, s)` is the largest family of subsets of an `n`-element set with no `s` pairwise disjoint members. `Challenge.lean` states, over `Finset (Finset (Fin n))`, that `e(13,4) = 7936`, `e(14,4) = 15992` and `e(17,4) = 128888`, each as `IsGreatest`. `Solution.lean` proves all three with only `propext`, `Classical.choice` and `Quot.sound`.

**What is claimed.** `e(13,4) = 7936` and `e(17,4) = 128888`; no earlier source stating either value was found. `e(14,4) = 15992` is already a theorem of Frankl and Kupavskii ([arXiv:1701.04107](https://arxiv.org/abs/1701.04107), Theorem 1, `s = 4`, `n = sm + s − 2`); it is formalized here, not claimed as new. Chi, Kupavskii, Sokolov and Wang ([arXiv:2612.09792](https://arxiv.org/abs/2612.09792), Theorem 1.3) settle `e(ms + c, s)` for `s ≥ s0(m)` with no explicit `s0`, and the Frankl–Kupavskii range for the attaining family needs `s ≥ (m+3)ℓ + 3` or `ℓ = 2, s ≥ 5`; neither covers `s = 4` at `n = 13` or `n = 17`. The proved values agree with the candidate family `P(m, s, ℓ)` there. This is not a claim of historical priority.

**How the proof is organised.**

- `E13.lean`, `E14.lean`, `E17*.lean` are the core-Lean certificate files, copied unchanged from Svyable/500 at `44d40d3b15ff61688130fccd0577fd37c82dcb36` (merged in PR #173 and earlier). Each proves, for duplicate-free lists of bitmasks below `2^n` with no four distinct masks pairwise `&&& = 0`, that the length is at most the value and that one list attains it. The upper bound is (i,j)-compression to a shifted family plus an integer LP-dual certificate decided by the kernel (`decide +kernel`, no `native_decide`).
- `Bridge.lean` (Mathlib) is the independent check of the bitmask model: it proves that `dec n m = {i : Fin n | bit i of m is set}` is a bijection from masks below `2^n` onto `Finset (Fin n)` with `Disjoint (dec n a) (dec n b) ↔ a &&& b = 0`, and derives the `IsGreatest` statement from the bitmask statement for every `n` and value.
- `Solution.lean` applies the bridge to the three certificates. It does not import `Challenge`; `Challenge`'s `sorry` placeholders are statement fixtures.

Python checkers for the certificates (`check_e13.py`, `check_e14.py`, `check_e17.py`) stay in Svyable/500 under `novel/`; they are not needed for the Lean proof.

**Replay.** Run `./check.sh`, or by hand: `lake exe cache get`, build the modules one at a time (the `e(17,4)` chunks are memory-heavy), `lake build Solution`, then `lake comparator --paranoid --config=comparator.json` (`comparator-e13-e14.json` checks the two smaller values alone). The full replay of the `e(17,4)` certificate needs a lot of memory; CI adds swap for it. CI does the same on every push to this branch.

Licence: Apache-2.0 for this snapshot (see `LICENSE`). AI-assisted.
