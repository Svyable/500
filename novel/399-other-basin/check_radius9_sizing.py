#!/usr/bin/env python3
"""Radius-nine sizing for B<=1 exclusion around code32 (Atlas #399).

Exact inputs are the replayed b1_cover totals at d=6,7,8 (check.sh).
Extrapolation is a sizing estimate, NOT a theorem: d=9 is unrun.
Controls: shard sums at d=6 (splitmix32 partition, measured) must equal
the unsharded totals exactly; a mutated shard row must break the sum.
"""
from fractions import Fraction

ROWS = {  # d: (pools, poolTot, poolMax, dfsNodes, found)
    6: (427496, 2701556, 72, 15967567, 0),
    7: (2116675, 17581648, 112, 229677146, 0),
    8: (8013670, 94506771, 156, 3301264610, 0),
}
# Measured d=6, 4 hash shards: (pools, poolTot, dfsNodes, found)
SHARDS6 = [
    (107147, 674945, 3881247, 0),
    (106716, 674315, 4056660, 0),
    (107088, 678697, 4040724, 0),
    (106545, 673599, 3988936, 0),
]


def main() -> None:
    if not __debug__:
        pass  # explicit checks below, -O safe
    pools, pool_tot, _, nodes, found = ROWS[6]
    sums = tuple(sum(s[i] for s in SHARDS6) for i in range(4))
    if sums != (pools, pool_tot, nodes, found):
        raise SystemExit(f"FAIL shard sums {sums}")
    # Falsifier: mutating any shard count breaks exactness.
    bad = [list(s) for s in SHARDS6]
    bad[0][2] += 1
    if tuple(sum(s[i] for s in bad) for i in range(4)) == sums:
        raise SystemExit("FAIL falsifier: mutated shard still sums")
    # Balance: max/min DFS share within 10% at d=6.
    shares = [Fraction(s[2], nodes) for s in SHARDS6]
    if max(shares) > Fraction(11, 40) or min(shares) < Fraction(9, 40):
        raise SystemExit(f"FAIL shard balance {shares}")
    # Growth ratios are stable for DFS nodes (14.38x, 14.37x).
    r7 = Fraction(ROWS[7][3], ROWS[6][3])
    r8 = Fraction(ROWS[8][3], ROWS[7][3])
    if abs(float(r7 - r8)) > 0.05:
        raise SystemExit("FAIL DFS growth instability")
    est9_nodes = ROWS[8][3] * r8
    est9_pools = Fraction(ROWS[8][0] ** 2, ROWS[7][0])
    est9_pool_tot = Fraction(ROWS[8][1] ** 2, ROWS[7][1])
    print(f"d9 estimate pools~{float(est9_pools):,.0f} "
          f"poolTot~{float(est9_pool_tot):,.0f} "
          f"dfsNodes~{float(est9_nodes):,.0f}")
    # Leaf plan: 64 shards -> per-leaf nodes; d=8 whole run fit in the
    # 13m14s exact-head check (which also replays d<=7 + Lean), so a
    # 64-leaf d=9 at ~14.4x nodes is ~0.22x d=8 nodes per leaf.
    per_leaf = est9_nodes / 64
    print(f"64 leaves: ~{float(per_leaf):,.0f} dfsNodes/leaf "
          f"= {float(per_leaf / ROWS[8][3]):.3f}x the whole d=8 run")
    if not (Fraction(1, 5) < per_leaf / ROWS[8][3] < Fraction(1, 4)):
        raise SystemExit("FAIL leaf sizing")
    print("radius9 sizing PASS (estimate only; d=9 unrun, no claim)")


if __name__ == "__main__":
    main()
