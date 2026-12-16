#!/usr/bin/env python3
"""Independent mirror of Verifier.lean's concrete enumeration.

combos(k, lo) in Lean generates increasing k-lists with entries in
[lo, 25) lexicographically; allEdges = combos(8, 0) as edges;
eEdges = allEdges filtered by nonThrB (some coordinate < tau).
Cross-checks against itertools.combinations (independent generator),
exact counts, and boundary/falsifier controls.  Explicit raises so
python3 -O cannot strip the checks.
"""
import itertools
import sys

TAU = tuple(3 * k + 2 for k in range(8))


def combos(k, lo):
    if k == 0:
        yield ()
        return
    for x in range(lo, 25):
        for m in combos(k - 1, x + 1):
            yield (x,) + m


def non_thr(e):
    return any(e[k] < TAU[k] for k in range(8))


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def main():
    # Small-case exact controls (positive + boundary).
    require(list(combos(0, 7)) == [()], "combos 0")
    require(list(combos(1, 23)) == [(23,), (24,)], "combos 1 boundary")
    require(list(combos(2, 23)) == [(23, 24)], "combos 2 boundary")
    require(list(combos(3, 24)) == [], "combos empty past end")
    # Falsifier: non-increasing / out-of-range tuples never generated.
    small = set(combos(3, 20))
    require((20, 20, 21) not in small and (24, 23, 22) not in small
            and (20, 21, 25) not in small, "falsifier tuples present")
    require((20, 21, 22) in small and (22, 23, 24) in small, "small members")

    # Full (8,25) enumeration vs itertools, streaming.
    n_all = n_e = 0
    ctrl_c = tuple(2 * k for k in range(8))
    ctrl_in_e = tau_in_all = tau_in_e = False
    for got, want in itertools.zip_longest(
            combos(8, 0), itertools.combinations(range(25), 8)):
        require(got == want, f"enumeration mismatch {got} vs {want}")
        n_all += 1
        if non_thr(got):
            n_e += 1
            if got == ctrl_c:
                ctrl_in_e = True
            if got == TAU:
                tau_in_e = True
        if got == TAU:
            tau_in_all = True
    require(n_all == 1081575, f"|allEdges|={n_all} != C(25,8)=1081575")
    require(n_e == 961400, f"|eEdges|={n_e} != 961400 (checker variable count)")
    require(ctrl_in_e, "ctrlC not in eEdges")
    require(tau_in_all and not tau_in_e, "tau boundary wrong")
    print(f"enum ok: |allEdges|={n_all} |eEdges|={n_e} "
          f"threshold={n_all - n_e} ctrlC in E, tau in All\\E")
    return 0


if __name__ == "__main__":
    sys.exit(main())
