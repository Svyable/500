#!/usr/bin/env python3
"""Independent checker for the other-basin 32-set (Atlas #399/#378).

Positive / falsifier / boundary controls with explicit guards (no bare
assert, so it is meaningful under `python3 -O`).  This checker verifies
the finite witnesses; the radius-eight exchange exclusion is replayed
by exchange.cpp in check.sh, and the Lean certificates by OtherBasin.lean.
"""
import itertools
from collections import Counter

CODE32 = [243, 4237, 4424, 5522, 6795, 9061, 10385, 13725, 17206, 18328,
          21770, 21990, 25561, 27044, 27654, 28920, 32490, 33639, 34559,
          35472, 38458, 40405, 41690, 42472, 44466, 47920, 49186, 50667,
          54085, 54120, 56063, 56868]
# Earlier rung (seed 23): B=3, inter=1.
CODE32_B3 = [360, 2536, 4067, 5169, 5207, 6795, 10762, 12344, 13608,
             15991, 16820, 19337, 20852, 22593, 26137, 27845, 28677,
             31690, 32490, 34089, 35112, 38098, 39168, 40891, 42815,
             43746, 47678, 49016, 50910, 55055, 55711, 57345]
# Intermediate rung found earlier in the same search (seed 11): B=5, inter=3.
CODE32_B5 = [234, 2869, 5765, 6921, 8818, 10555, 11228, 11804, 12253,
             13608, 16946, 21003, 21194, 22116, 24607, 25895, 27413,
             29154, 34091, 35112, 39223, 40405, 44349, 47802, 47920,
             48908, 49185, 50307, 53410, 54570, 56423, 57345]
SEED31 = [0, 2257, 4067, 4424, 5692, 7038, 10312, 12047, 13725, 17449,
          18401, 21003, 21680, 22233, 25650, 27413, 28920, 32735, 33605,
          35229, 38926, 40405, 41241, 42471, 44466, 47434, 49394, 50424,
          54571, 55747, 57111]
CORE30 = [w for i, w in enumerate(CODE32) if i not in (9, 16)]


def guard(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def dig(w):
    return tuple((w // 3 ** i) % 3 for i in range(10))


DIG = {w: dig(w) for w in set(CODE32 + CODE32_B3 + CODE32_B5 + SEED31
                               + [24850, 244, 0, 29524, 59048])}


def rainbow_count(a, b, c):
    da, db, dc = DIG[a], DIG[b], DIG[c]
    return sum(1 for t in range(10) if len({da[t], db[t], dc[t]}) == 3)


def bad_triples(code):
    return [(i, j, k) for i, j, k in itertools.combinations(range(len(code)), 3)
            if rainbow_count(code[i], code[j], code[k]) == 0]


def main():
    # Positive controls: the headline witness.
    guard(len(CODE32) == 32 and len(set(CODE32)) == 32, "code32 size/distinct")
    guard(all(0 <= w < 3 ** 10 for w in CODE32), "code32 bounded")
    bad = bad_triples(CODE32)
    guard(bad == [(9, 14, 17), (16, 28, 29)],
          f"code32 bad triples {bad}")
    flat = [i for t in bad for i in t]
    guard(len(flat) == len(set(flat)) == 6, "bad triples pairwise disjoint")
    guard(set(CODE32) & set(SEED31) == {4424, 13725, 28920, 40405, 44466},
          "intersection with seed31 has five words")
    profiles = [sorted(Counter(dig(w)[t] for w in CODE32).values())
                for t in range(10)]
    guard(all(p[0] >= 8 and p[-1] <= 13 for p in profiles),
          f"column profiles balanced-ish {profiles}")

    # Deletion core: 30 trifferent, and 30 is deletion-optimal.
    guard(len(CORE30) == 30 and bad_triples(CORE30) == [], "core30 trifferent")
    for d in range(2):
        for s in itertools.combinations(range(32), d):
            guard(not all(set(s) & set(t) for t in bad),
                  f"deletion set {s} unexpectedly hits all bad triples")
    guard(all(set((9, 16)) & set(t) for t in bad), "(9,16) hits all bad")

    # Intermediate rung and seed controls.
    guard(len(bad_triples(CODE32_B3)) == 3, "B3 rung bad count")
    guard(len(set(CODE32_B3) & set(SEED31)) == 1, "B3 rung intersection")
    guard(len(bad_triples(CODE32_B5)) == 5, "B5 rung bad count")
    guard(len(set(CODE32_B5) & set(SEED31)) == 3, "B5 rung intersection")
    guard(bad_triples(SEED31) == [], "seed31 trifferent")
    guard(len(bad_triples(SEED31 + [24850])) == 8,
          "seed31 + best extra word has B=8")

    # Falsifier controls: mutants must be rejected.
    mutant = [244] + CODE32[1:]
    guard(len(bad_triples(mutant)) != 2, "one-word mutant changes B")
    guard(len(set([243] + CODE32)) == 32, "duplicate mutant not distinct")
    guard(rainbow_count(CODE32[9], CODE32[14], CODE32[17]) == 0,
          "witness triple is bad")
    guard(rainbow_count(243, 243, 4237) == 0, "repeated word never triffers")

    # Boundary controls.
    guard(bad_triples([]) == [] and bad_triples([0]) == []
          and bad_triples([0, 59048]) == [], "tiny codes have B=0")
    guard(rainbow_count(0, 29524, 59048) == 10,
          "all-zero/all-one/all-two triple rainbows everywhere")
    # B<=1 neighbourhood sharpness: radius-one neighbour with B=2
    # (9061 -> 2257), so the computational B<=1 exclusion at radius
    # one cannot be improved to B<=2.  Pool-necessity spot check:
    # every word of that neighbour outside the retained core has
    # badPairs <= 2 against the core, and the retained core (code32
    # minus 9061) still has B=2, so it is pruned for B<=1.
    neighbor = sorted((set(CODE32) - {9061}) | {2257})
    guard(len(neighbor) == 32 and len(bad_triples(neighbor)) == 2,
          "radius-one neighbour has B=2")
    guard(len(set(neighbor) & set(CODE32)) == 31, "neighbour inter=31")
    core31 = [w for w in CODE32 if w != 9061]
    guard(len(bad_triples(core31)) == 2, "core31 retains both bad triples")
    DIG[2257] = dig(2257)
    bp = sum(1 for a, b in itertools.combinations(core31, 2)
             if rainbow_count(2257, a, b) == 0)
    guard(bp == 0, f"2257 badPairs vs core31 is {bp}, expected 0")
    print("PASS other-basin verify: B=2 disjoint bad triples, inter=5, "
          "core30 trifferent deletion-optimal, B3/B5 rungs, seed controls, "
          "mutant/boundary controls")


if __name__ == "__main__":
    main()
