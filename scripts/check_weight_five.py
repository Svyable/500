# SPDX-License-Identifier: Apache-2.0
"""Cross-check the integer certificate in NoWeightFive.lean using only Python.

Rebuild the inequalities from the quaternary Krawtchouk generating function.
Read the generated trees and match each subtree's hypothesis to its actual
path in refutes18. The row formulas and atom order are fixed here, not read
from Lean. This script checks their arithmetic independently. Only Lean checks
the source semantics, the bridge from stabilizer codes and the final theorem.
"""

import argparse
import math
import re
from dataclasses import dataclass
from pathlib import Path


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def kraw(i, j):
    """Coefficient of x^i in (1 + 3x)^(18-j) (1 - x)^j."""
    return sum((-1)**m * math.comb(j, m) * 3**(i-m) * math.comb(18-j, i-m)
               for m in range(i + 1))


def problem():
    """Each row stores 19 coefficients followed by the upper bound."""
    indices = range(19)
    unit = [[int(i == j) for j in indices] for i in indices]
    mac = [[kraw(i, j) for j in indices] for i in indices]
    shadow = [[(-1)**j * row[j] for j in indices] for row in mac]

    # QWE.LP.Certificate.stdRows at cbfd7adc, in its original row order.
    rows = [unit[0] + [1], [-1] + [0]*18 + [-1]]
    rows.extend([-v for v in row] + [0] for row in unit)
    diff = [[2**18 * unit[i][j] - 2**4 * mac[i][j] for j in indices]
            for i in indices]
    rows.extend(row + [0] for row in diff)
    rows.extend([-v for v in row] + [0] if i < 6 else [0]*20
                for i, row in enumerate(diff))
    rows.extend([-v for v in row] + [0] for row in shadow)
    rows.append([-v for v in unit[5]] + [-1])  # Assume A₅ ≥ 1.

    # Each numerator divided by its denominator is integral for a code.
    atoms = [(row, 1) for row in unit]
    atoms.extend((row, 2**14) for row in shadow + mac)
    return rows, atoms


@dataclass
class Counts:
    joins: int = 0
    splits: int = 0
    leaves: int = 0
    terms: int = 0


class Cursor:
    """Recognize the generated syntax only. Reject unexpected tokens."""

    def __init__(self, source):
        self.source = source
        self.pos = 0

    def take(self, pattern):
        match = re.compile(r"\s*" + pattern).match(self.source, self.pos)
        require(match, f"expected {pattern!r} at offset {self.pos}")
        self.pos = match.end()
        return match.groups()

    def finish(self):
        require(not self.source[self.pos:].strip(), "trailing tree data")


def check_leaf(cursor, rows, counts):
    (terms,) = cursor.take(r"\[(\(\d+, \d+\)(?:, \(\d+, \d+\))*)\]")
    total = [0]*20
    for index, weight in re.findall(r"\((\d+), (\d+)\)", terms):
        require(int(index) < len(rows), "row index out of range")
        row = rows[int(index)]
        multiplier = int(weight)
        for j, value in enumerate(row):
            total[j] += multiplier * value
        counts.terms += 1
    # A nonnegative linear combination must give 0 ≤ a negative integer.
    require(total[:-1] == [0]*19 and total[-1] < 0,
            f"bad certificate at leaf {counts.leaves}")
    counts.leaves += 1


SUBTREE = re.compile(
    r"^def sub(\d+) : SplitTree :=\s+([^\n]+)\n\n"
    r"theorem sub\1_check : checkTree atoms18 ([^\n]+) sub\1 = true := by\s+"
    r"decide \+kernel$", re.MULTILINE)
ROOT = "theorem refutes18 : Refutes atoms18 rows18 :="
END = "/-- **No weight-5 stabilizer.**"


def verify(source):
    rows, atoms = problem()
    subtrees = SUBTREE.findall(source)
    require(len(subtrees) == 301, "expected 301 checked subtrees")
    require(source.count(ROOT) == source.count(END) == 1, "missing or duplicate root")
    root = Cursor(source.split(ROOT)[1].split(END)[0])
    counts = Counts()

    def visit(cursor, path):
        # The top tree combines checked subtrees using refutes_split.
        # Each lower tree uses SplitTree constructors directly.
        top = cursor is root
        (node,) = cursor.take(r"\((refutes_split|checkTree_sound)" if top
                              else r"\((\.split|\.leaf)")
        if node == "checkTree_sound":
            (number,) = cursor.take(r"_ _ sub(\d+)_check")
            require(int(number) == counts.joins < len(subtrees), "unexpected subtree")
            name, body, hypothesis = subtrees[counts.joins]
            require(name == number and hypothesis == path, f"bad handoff {number}")
            counts.joins += 1
            child = Cursor(body)
            visit(child, None)
            child.finish()
        elif node == ".leaf":
            check_leaf(cursor, rows, counts)
        else:
            index, value = cursor.take(r"(\d+) \((-?\d+)\)")
            if top:
                cursor.take(r"\(by decide \+kernel\)")
            require(int(index) < len(atoms), "atom index out of range")
            coeff, den = atoms[int(index)]
            counts.splits += 1
            # Follow both exhaustive alternatives X ≤ v and X ≥ v + 1.
            for side, row in [
                ("L", coeff + [den * int(value)]),
                ("R", [-v for v in coeff] + [-den * (int(value) + 1)]),
            ]:
                rows.append(row)
                visit(cursor, f"(ext{side} atoms18 {path} {index} ({value}))" if top else None)
                rows.pop()
        cursor.take(r"\)")

    visit(root, "rows18")
    root.finish()
    require((counts.joins, counts.splits, counts.leaves) == (301, 530, 531),
            f"incomplete traversal {counts}")
    return counts


def reject_mutation(source, before, after, expected):
    require(before in source, "mutation target missing")
    try:
        verify(source.replace(before, after, 1))
    except ValueError as error:
        if str(error) != expected:
            raise
        return
    raise ValueError(f"accepted mutation of {before!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    default = Path(__file__).resolve().parents[1] / "novel/qec-18-4-6-no-weight-five/NoWeightFive.lean"
    parser.add_argument("source", type=Path, nargs="?", default=default)
    source = parser.parse_args().source.read_text(encoding="utf-8")
    counts = verify(source)
    print(f"Verified {counts.leaves} leaves, {counts.splits} splits, "
          f"{counts.joins} subtree handoffs and {counts.terms} integer terms.")
    reject_mutation(source, "(0, 877658112)", "(0, 877658113)", "bad certificate at leaf 0")
    reject_mutation(source, "(refutes_split 1 (0)", "(refutes_split 1 (1)", "bad handoff 0")
    print("Rejected a changed leaf multiplier and a changed root split.")


if __name__ == "__main__":
    main()
