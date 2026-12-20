"""Independent radius-three check by all transpositions, without the Lean cut."""
from itertools import combinations
from pathlib import Path
import re


def main():
    text = Path(__file__).with_name("TwentyOneCore.lean").read_text().split("def goal21")[0]
    square = [list(map(int, row.split(","))) for row in re.findall(r"#v\[([\d,]+)\]", text)]
    rows = range(21)
    assert len(square) == 21
    assert all(sorted(line) == list(rows) for line in [*square, *zip(*square)])
    start = tuple(rows)
    goal = (1, 2, 0) + start[3:]

    def holes(p):
        return set(rows) - {square[i][p[i]] for i in rows}

    def swap(p, i, j):
        q = list(p)
        q[i], q[j] = q[j], q[i]
        return tuple(q)

    def ball(p):
        seen = front = {p}
        for _ in range(3):
            nxt = set()
            for state in front:
                for i, j in combinations(rows, 2):
                    q = swap(state, i, j)
                    if q not in seen and len(holes(q)) <= 2:
                        nxt.add(q)
            seen = seen | nxt
            front = nxt
        return seen

    assert holes(start) == holes(goal) == {20}
    left, right = ball(start), ball(goal)
    assert (len(left), len(right)) == (7291, 7610)
    assert left.isdisjoint(right)
    assert {p[:3] for p in left}.isdisjoint(p[:3] for p in right)
    p = start
    for i, j in [(3, 16), (16, 20), (0, 9), (1, 2), (2, 9), (0, 9), (16, 20), (3, 16)]:
        p = swap(p, i, j)
        assert len(holes(p)) <= 2
    assert p == goal
    print("Radius-three balls disjoint on first three columns. Eight swaps verified.")


if __name__ == "__main__":
    main()
