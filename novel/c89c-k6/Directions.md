# Four independent probabilities cannot improve the sign split

Use the [same K₆ construction](README.md), replacing q in the four
directions 1, 3, 6 and 14 by x, y, z and w in [0,1]. Keep the phase
table and all other probabilities fixed. Write D for the monochromatic
density multiplied by 2⁵⁵ and m for the mean of the four probabilities.

**Claim.** D(x,y,z,w) ≥ D(m,m,m,m), with equality exactly on the diagonal.

The univariate optimum from the original calculation therefore survives
this four-parameter relaxation. No new global upper bound follows and
the optimality result does not extend here to different phase tables.

## Why averaging works

The exact recount gives a constant plus a polynomial in the sum,
a term 165150720 xyzw, and four copies of the same single-variable
function. The only negative coefficients outside the powers of the sum
are −1692794880 x² and −151388160 x³ for each variable. The blue
contribution includes 14537195520 (1−x)² and higher convex powers.

Write x=a+d and y=a−d. Replacing x and y by a saves at least

    (2·14537195520 − 2·1692794880 − 6·151388160 a − 165150720 zw) d²
    ≥ 24615321600 d².

Average the first and second pairs, then average across pairs twice.
The savings can vanish only if all four inputs agree.

## Evidence boundary

The exact enumeration is external to Lean. The parity and orbit
reductions in count.cpp still apply because each direction is preserved.
Encode the four soft edge counts in base 16. No count exceeds 15.
The Python check expands the proposed polynomial coefficient by
coefficient, then passes the collapsed histogram to the original verifier.

```bash
set -eo pipefail
g++ -std=c++17 -O3 directions.cpp -o directions
./directions | python3 verify_directions.py | python3 verify.py
```

With Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
[Directions.lean](Directions.lean) proves the real polynomial inequality
and equality criterion. It does not formalize the enumeration or limit.
