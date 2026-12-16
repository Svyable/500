# Six integer tiles defeat the ω(m) Helly bound at a prescribed least period

Standalone statement and proof snapshot. `Challenge.lean` states `Atlas426.Newman.Grid.counterexample`: there are six distinct integer tiles of size `m = 3990 = 2·3·5·7·19` such that every subfamily of at most `ω(3990) = 5` of them shares a complement of **least** period `P = 3990 · 3991 = 15924090`, but all six do not. Hence the Helly number for this property at `m = 3990` is at least 6. `Solution.lean` proves it with only `propext`, `Classical.choice` and `Quot.sound`.

**What this is not.** It is not a resolution of the Coven–Meyerowitz T2 conjecture, and it does not contradict T2. All six tiles also tile with `3990ℤ`, so they share an ordinary common complement; only the prescribed least period fails. The exact Helly number at 3990 is not determined, and no minimality of 3990 is claimed. No historical priority claim is made.

**Construction.** Index the tiles by a row `i ∈ {2, 3}` and a column `j ∈ {5, 7, 19}`. For `0 ≤ x < 3990` the tile points are `3991x + 9799440·[i ∤ x] + 6120660·[j ∤ x]`. Deleting cell `(a, b)` leaves five tiles with the explicit common complement `{z : z ≡ (3990/a)[307 ∤ z] + (3990/b)[13 ∤ z] (mod 3990)}`, which has least period `P` (`deletion`, `least`). Coprime dilation shows that any common complement of all six with period `P` has period `3990·13` or `3990·307`, so its least period is smaller (`failure`).

**Files.** All `.lean` files except `Challenge.lean` and `Solution.lean` are copied unchanged from Svyable/500 PR #169 at `4cee6051958c92ef7a7d45622ace776dca0f5d5c` (`novel/426-period-spectrum/`), keeping only the modules `Grid.lean` needs. `Tiles` and `Fundamental` in `Challenge.lean` are copied verbatim from `Dilation.lean` and `Spectrum.lean`, and `Works` from `Grid.lean`. `Solution` does not import `Challenge`; the `sorry` there is a statement fixture.

**Replay.** Run `./check.sh`, or `lake exe cache get`, `lake --wfail build Solution`, then `lake comparator --paranoid --config=comparator.json`. CI does the same on every push to this branch.

Licence: Apache-2.0 for this snapshot (see `LICENSE`). AI-assisted.
