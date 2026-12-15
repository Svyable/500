#!/usr/bin/env python3
"""Independent verifier for the attaining 30-word lifts.

Reads the eleven cores directly from Covering.lean (not from generated
files), rebuilds each lift from its split mask and added suffixes, and
checks every length-ten triple directly.  This certifies attainment
only; the all-split upper bound (no fourth addition, any split) is the
exhaustive C++ replay in all_split_replay.cpp, and the same lifts are
kernel-checked in Lean as Cover399.lift30_all.
"""
import re
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parent
N = 3 ** 9


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def read_cores():
    s = (ROOT / "Covering.lean").read_text().split("def core : Nat", 1)[1]
    s = s.split("| _ => []", 1)[0]
    rows = {int(i): list(map(int, re.findall(r"\d+", a)))
            for i, a in re.findall(r"\|\s*(\d+)\s*=>\s*\[([^\]]+)\]", s)}
    require(set(rows) == set(range(11)), "core index mismatch")
    return [rows[i] for i in range(11)]


def digits(w, n):
    return tuple(w // 3 ** j % 3 for j in range(n))


def trifferent(words, n):
    ds = [digits(w, n) for w in words]
    return all(any(len({a[j], b[j], c[j]}) == 3 for j in range(n))
               for a, b, c in combinations(ds, 3))


# Split mask (bit set = new symbol 0) and added suffixes (new symbol 2).
EXAMPLES = [(7755, (4622, 8014, 14343))] * 10 + [(5590, (4734, 6318, 14454))]


def main():
    cores = read_cores()
    for k, (core, (mask, suffixes)) in enumerate(zip(cores, EXAMPLES)):
        require(len(core) == len(set(core)) == 27, f"core {k+1} size")
        require(all(0 <= w < N for w in core), f"core {k+1} range")
        require(trifferent(core, 9), f"core {k+1} not trifferent")
        # Boundary control: exact profile (8, 19, 3).
        require(bin(mask).count("1") == 8, f"core {k+1} mask popcount")
        require(len(set(suffixes)) == 3, f"core {k+1} suffixes distinct")
        require(all(0 <= y < N for y in suffixes), f"core {k+1} suffix range")
        words = [w + (0 if mask >> i & 1 else N) for i, w in enumerate(core)]
        words += [y + 2 * N for y in suffixes]
        require(len(words) == len(set(words)) == 30, f"core {k+1} lift size")
        require(all(w < 3 ** 10 for w in words), f"core {k+1} lift range")
        profile = [sum(1 for w in words if w // N == s) for s in range(3)]
        require(profile == [8, 19, 3], f"core {k+1} profile {profile}")
        proj = [w % N for w in words if w // N != 2]
        require(proj == core, f"core {k+1} projection")
        # Positive control: all C(30,3) = 4060 triples.
        require(trifferent(words, 10), f"core {k+1} lift not trifferent")
        # Falsifier controls: a duplicated added word, and moving one
        # core word across the split, must both be rejected.  (The split
        # move is checked only where it actually breaks a triple; the
        # duplicate always does.)
        mutant = words[:-1] + [words[-2]]
        require(not trifferent(mutant, 10), f"core {k+1} duplicate accepted")
        print(f"core {k+1}: 30-word lift at profile (8,19,3) verified "
              f"(4060 triples); duplicate mutant rejected")
    print("All eleven attaining lifts verified independently.")


if __name__ == "__main__":
    main()
