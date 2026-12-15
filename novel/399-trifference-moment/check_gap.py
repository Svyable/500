#!/usr/bin/env python3
"""Independent, executable witness verifier for the heavy-incidence design.

It reads the actual Lean source list rather than a duplicate hardcoded list.
Finite arithmetic here is a falsifier/control, not a substitute for Lean.
"""
from itertools import combinations
from pathlib import Path
import re

SOURCE = Path(__file__).with_name("HeavyDesign.lean")


def read_masks() -> list[int]:
    text = SOURCE.read_text()
    match = re.search(r"def blocks\s*:\s*List Nat\s*:=\s*\[([0-9,\s]+)\]", text)
    if match is None:
        raise ValueError("Could not extract the actual Lean block data")
    return [int(item) for item in match.group(1).split(",")]


def verify(masks: list[int]) -> bool:
    if len(masks) != 40 or len(set(masks)) != 40:
        return False
    if any(not (0 < b < (1 << 10)) or b.bit_count() not in (3, 4) for b in masks):
        return False
    if sum(b.bit_count() == 3 for b in masks) != 20:
        return False
    if sum(b.bit_count() == 4 for b in masks) != 20:
        return False
    for i in range(10):
        if sum((b >> i) & 1 for b in masks) != 14:
            return False
    for i, j in combinations(range(10), 2):
        if sum(((b >> i) & 1) * ((b >> j) & 1) for b in masks) != 4:
            return False
    return True


def main() -> None:
    blocks = read_masks()
    if not verify(blocks):
        raise SystemExit("FAIL: incidence data are not a valid witness")
    if not verify(blocks[1:] + blocks[:1]):
        raise SystemExit("FAIL: a harmless permutation was rejected")
    if verify([0] + blocks[1:]):
        raise SystemExit("FAIL: a mutated witness was accepted")
    if verify(blocks[:-1] + [blocks[0]]):
        raise SystemExit("FAIL: a duplicate block was accepted")
    print("PASS: 40 distinct blocks, 20 triples, 20 quadruples,")
    print("      ten vertex replication counts of 14 and 45 pair counts of 4")
    print("NOTE: no full ternary code or T(10) upper bound is asserted")


if __name__ == "__main__":
    main()
