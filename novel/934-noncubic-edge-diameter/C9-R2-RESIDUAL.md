# C9 seven-spoke residual frames: independent finite preflight

This is **not** an exclusion of all 48-edge cubic obstructions, not a verified
finite certificate, and not an upstream conjecture closure. The exact base
native endpoint bridge is #645 at 40159f73e83b8723e34de58c0bb7cf44f28d5187.
The actual m7 reduction and loss-five proof are checked separately. A count
of candidate frames is not a count of proved declarations.

## Pair-frame enumeration

For zero direct-spoke edges and exactly two shared children, canonical double
spoke masks are D={0,1}, D={0,2}, D={0,3}. The two shared-child label sets are
unordered distinct two-element subsets of the actual representative labels.
The independent finite preflight applies these necessary conditions:

1. Every far cycle-edge/spoke-edge demand on the bare core is paid by a
   common child of a pair of representatives.
2. The two representatives of each child are distinct, their bare-core
   distance is at least four, and two distinct children cannot repeat the
   same pair. A shorter path and the child path would form a cycle of
   length at most five.
3. Each representative occurs in at most 3 minus its cycle-label
   multiplicity shared-child masks. The remaining slots determine the
   number of singleton children. The active order 32 fixes six empty labels
   when there are seven spokes and two shared children.

The independent enumeration gives 36 pair frames (3,21,12). The raw-label
multi-parent loss is the sum of the label multiplicities of the two pairs.
The existing exact tariff bounds loss by 5. Two frames have loss 6; 34 stay.
For each cycle-edge index i, compute the existing Boolean per-index tariff
capacity on the fixed child multiset:
```
sum over children y: (3−q_y) * [raw labels meet {i−1,i,i+1,i+2}]
                   + 2*(3−q_y) * [raw labels meet {i,i+1}].
```
All capacities must be at least 18 outer edges. Nine further frames fail
this exact inequality. The independent surviving count is 25 (3,15,7).
The initial optimistic far check and cheapest-slot tariff did not further
reduce those 25. The labels below are representative indices; e.g. 07/37
means child {0,7} and child {3,7}. Indices are modulo nine.

## Candidate ledger

| D | Two masks | Raw loss | Min per-index tariff | Independent disposition |
|---|---|---:|---:|---|
| 01 | 26/37 | 4 | 18 | remaining outer completion |
| 01 | 27/37 | 4 | 19 | remaining outer completion |
| 01 | 27/38 | 4 | 18 | remaining outer completion |
| 02 | 02/37 | 6 | 16 | raw-loss >5 |
| 02 | 02/38 | 6 | 16 | raw-loss >5 |
| 02 | 07/37 | 5 | 18 | loss-five incidence contradiction (written; unverified) |
| 02 | 07/38 | 5 | 18 | loss-five incidence contradiction (written; unverified) |
| 02 | 13/37 | 4 | 16 | per-index 2:16 |
| 02 | 13/38 | 4 | 16 | per-index 2:16 |
| 02 | 15/37 | 4 | 20 | remaining outer completion |
| 02 | 15/38 | 4 | 20 | remaining outer completion |
| 02 | 17/37 | 4 | 20 | remaining outer completion |
| 02 | 17/38 | 4 | 20 | remaining outer completion |
| 02 | 18/37 | 4 | 19 | remaining outer completion |
| 02 | 18/38 | 4 | 18 | remaining outer completion |
| 02 | 28/37 | 5 | 18 | loss-five incidence contradiction (written; unverified) |
| 02 | 28/38 | 5 | 18 | loss-five incidence contradiction (written; unverified) |
| 02 | 35/37 | 4 | 16 | per-index 3:16 |
| 02 | 35/38 | 4 | 16 | per-index 3:16 |
| 02 | 37/38 | 4 | 18 | remaining outer completion |
| 02 | 37/57 | 4 | 18 | remaining outer completion |
| 02 | 37/58 | 4 | 20 | remaining outer completion |
| 02 | 38/57 | 4 | 19 | remaining outer completion |
| 02 | 38/58 | 4 | 20 | remaining outer completion |
| 03 | 02/16 | 5 | 15 | per-index 3:15 |
| 03 | 06/16 | 5 | 17 | per-index 3:17 |
| 03 | 13/16 | 5 | 17 | per-index 3:17 |
| 03 | 15/16 | 4 | 19 | remaining outer completion |
| 03 | 15/26 | 4 | 18 | remaining outer completion |
| 03 | 16/18 | 4 | 18 | remaining outer completion |
| 03 | 16/25 | 4 | 17 | per-index 3:17 |
| 03 | 16/26 | 4 | 19 | remaining outer completion |
| 03 | 16/28 | 4 | 19 | remaining outer completion |
| 03 | 16/35 | 5 | 15 | per-index 3:15 |
| 03 | 16/58 | 4 | 19 | remaining outer completion |
| 03 | 16/68 | 4 | 18 | remaining outer completion |

No outer completion exclusion of the 21 listed "remaining outer completion"
frames is asserted here. This is narrower than the original 30 surviving
m7 frames in C9-PRICE-TARIFF-WRITTEN.md, since the previous actual no-r1 and no-t1
proofs now remove their cases from the r2 preflight. The four loss-five rows
have an incidence argument below, which must not be counted as kernel checked
until its separate native source gate passes.

## Written loss-five contradiction

Let q count distinct spoke parents, ℓ count raw cycle labels, d=3−q total
outer degree, L the positive-label children and Z the blank children.
Let M_y be the sum of ℓ over outer neighbors of y. The m7 r2 equations
give |Z|=6, |L|=10, Σq=12, Σℓ=14, Σ(q−1)_+=2. The raw multi-parent
loss S=Σ(q−1)_+ℓ is at most five. Suppose S=5.

Define H={y∈L:ℓ_y≥2}. For every outer vertex,
```
[ y∈H ] d_y + 2(q_y−1)_+ ℓ_y + 2q_y ≤ 2ℓ_y + 5(q_y−1)_+.
```
For q=0, ℓ=0; for q=1, d=2 and ℓ≥1, so the inequality is exactly
the distinction ℓ=1 versus ℓ≥2. For q=2, d=1, ℓ≥2 and the inequality
is equality. Thus Σ_{H} d≤4. In particular at most four high-to-blank
incidences are available.

The exact global tariff gives Σ q_y M_y≤2 under S=5. Every positive
neighbor contributes at least one unit to M, so the total ordered
positive-positive incidences satisfy Σ_{L}deg_L≤2. Both L and Z have total
outer degree 18 (L: 3*10−12, Z: 3*6). By equality of cross incidences,
Σ_{Z}deg_Z=Σ_{L}deg_L≤2.

At least two blank vertices have no high neighbor. For any such blank z
its price ℓ_z+M_z=M_z≤3 because all positive neighbors have ℓ=1, and
direct-path labels vanish. Each positive neighbor x has ℓ_x=1, q_x=1,
d_x=2. If x has no positive neighbor then M_x=0 and price(x)=1; the
edge price condition requires the sum ≥5, contradiction. Thus x touches
one positive child and one blank (degree two), and is a marked low.
Marked-low-to-blank incidences are at most two because every marked low
has a positive-positive incidence, and Σ_Ldeg_L≤2. Yet the ≥2 no-high
blanks have ≥6−2=4 positive-neighbor incidences, all marked low.
Contradiction. This proves S=4, once formalized on actual native imports.

Scalar boundary controls: the necessary inequality 3n ≤ k+m with
n≥2, blank-internal k≤2 and marked-low m≤2 is impossible. Relax m to 4
and n=2,k=2 satisfies the scalar inequality; relax the high-neighbor
cap to 5 so n=1 and k=m=2 satisfies it; relax k to 4 and n=2,m=2
satisfies it. These are boundary controls on the scalar ledger only,
not graphical realizations.

## Remaining proof work

Prove typed canonical frame generation, actual coverage of the 36-entry
independent ledger (including exact degree-slot and path-girth proof),
transport the per-index certificate to each concrete frame and produce
kernel-checked outer completion search certificates for the 21 residual
loss-four frames. The current OuterCertChecker already proves sound
far/degree/girth and branch coverage rules, but the earlier complete
streamed count is not a kernel replay of these frames.
