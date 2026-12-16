# Erdős #241 — counting API

Label: **THEOREM (classical counting core)** + **conditional interface**.
No upper bound with constant `(7/2)^(1/3)` or White's `1.5155…` is
claimed; the analytic input is an explicit hypothesis.

FC statement (live main, research open): `f(N) ~ N^(1/3)` for `B₃`
sets `A ⊆ [1,N]`; generalization `|A| ~ N^(1/r)` open for `r ≥ 3`,
known `r = 2`. Green 2001: `f(N) ≤ ((7/2)^(1/3)+o(1))N^(1/3)`.
White 2024 (published, not ours): `μ₂² ≥ 0.574636066`, giving
`f(N) ≤ ((2/0.574636066)^(1/3)+o(1))N^(1/3)`, cube root `≈1.5154643`
(note `1.515464` itself undershoots; checker verifies exact rationals).

## Proved (`CountingAPI.lean`, exit 0, `-DwarningAsError`, standard axioms)

| Theorem | Statement |
|---|---|
| `IsBr` / `f` | FC-exact definitions |
| `card_le_f`, `exists_maximizer` | extremal API: candidates bounded by `f`, maximizer attained |
| `isBr_of_succ` | padding: `B_{r+1} ⇒ B_r` (nonempty) |
| `choose_le` | `C(m+r-1, r) ≤ rN+1-r` for `B_r` `A⊆[1,N]`, all `r` (stars-and-bars via `Sym`) |
| `cube_le` | `m³ ≤ 18N` for `B₃` |
| `diffCount_le_one_of_isB2` | Sidon energy input: nonzero difference ≤1 ordered representation |
| `white_benchmark_cube`, `white_cube_lt_green` | `2/0.574636066 ≤ 1.5155³ < 7/2` exact |
| `fc_white_of_input` | conditional: FC White variant ≡ `GreenWhiteInput 0.574636066` |
| `not_isB3_123`, `f_zero`, empty/singleton | falsifier + boundary controls |

## Exact wall

`GreenWhiteInput c` from `μ₂² ≥ c`: Green's Theorem 12 low-frequency
energy + Parseval + smoothing assembly. Draft #103 square-energy
route: uniform bound open, wall `γ < 16/25` counting lemma or `S > 1`
falsifier. Clone inherits plan, never status.

## Replay

```sh
python3 -O check_counting.py
lake exe cache get
lake env lean -DwarningAsError=true CountingAPI.lean
```
