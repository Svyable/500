#!/usr/bin/env python3
"""Independent integer certificate checker for e(13,4).

No solver, search heuristic, float or third-party package used.
The certificate contains one partition per internal/terminal node,
preorder, with no branch recorded if its forced exclusions exceed budget.
"""
from functools import lru_cache
from pathlib import Path
import sys

N = 13
FULL = (1 << N) - 1
positions = [tuple(i for i in range(N) if mask >> i & 1)
             for mask in range(FULL + 1)]


def require(ok, message):
    if not ok:
        raise ValueError(message)


@lru_cache(None)
def force_out(a):
    """Every subset obtained by first deleting and then shifting right.

    If b has k elements, the k smallest elements of a are the
    easiest witnesses: each must be at most the corresponding b.
    Shift largest first to avoid interference among elements.
    """
    dom = positions[a]
    out = 0
    for b, row in enumerate(positions):
        if len(row) <= len(dom) and all(x <= y for x, y in zip(dom, row)):
            out |= 1 << b
    return out


def verify(rows, maximum_missing=255, only_witness=None):
    count = pruned = max_depth = witness_leaves = 0
    cursor = iter(rows)

    def visit(missing, depth):
        nonlocal count, pruned, max_depth, witness_leaves
        try:
            raw = next(cursor).strip()
        except StopIteration as exc:
            raise ValueError("incomplete certificate") from exc
        if raw == "W":
            require(only_witness is not None and missing == only_witness
                    and missing.bit_count() == maximum_missing,
                    "unexpected witness leaf")
            count += 1
            witness_leaves += 1
            max_depth = max(max_depth, depth)
            return
        p = tuple(map(int, raw.split()))
        c = 0
        require(len(p) == 4, ("wrong number of blocks", p))
        for b in p:
            require(0 < b <= FULL and not c & b, ("not disjoint nonempty blocks", p))
            require(not ((missing >> b) & 1), ("already met partition", p))
            c |= b
        require(c == FULL, ("not a partition", p))
        count += 1
        max_depth = max(max_depth, depth)
        for b in p:
            nxt = missing | force_out(b)
            if nxt.bit_count() > maximum_missing:
                pruned += 1
            else:
                require(nxt != missing, "no progress")
                visit(nxt, depth + 1)

    visit(1, 0)  # The empty subset is already excluded.
    require(next(cursor, None) is None, "trailing certificate data")
    return count, pruned, max_depth, witness_leaves


def test():
    # Independent local closure control: erase members, then replace i by i+1.
    for a in [0, 1, 7, 11, 573, 1132, FULL]:
        q = [a]
        seen = {a}
        for b in q:
            for i in positions[b]:
                d = b ^ (1 << i)
                for z in [d] + ([d | (2 << i)] if i + 1 < N and
                                 not b >> (i + 1) & 1 else []):
                    if z not in seen:
                        seen.add(z)
                        q.append(z)
        require(force_out(a) == sum(1 << b for b in seen), ("closure discrepancy", a))

    # Check the lower construction exactly; disjointness ruled out by weight.
    lower = [a for a, p in enumerate(positions)
             if len(p) + (a & 3).bit_count() >= 4]
    require(len(lower) == 7936 and len(positions) - len(lower) == 256,
            "lower construction count")
    only_witness = sum(1 << a for a, row in enumerate(positions)
                       if len(row) + (a & 3).bit_count() < 4)
    require(only_witness.bit_count() == 256, "witness omission count")
    require(sum(2 if i < 2 else 1 for i in range(N)) == 15,
            "ground set weight")

    # Empty-set case: a uniformly permuted (4,4,5) partition must meet
    # the missing sets: 2*m4/C(13,4) + m5/C(13,5) >= 1,
    # hence m4+m5 >= ceil(C(13,4)/2) = 358, not 715.
    from math import comb
    require(comb(13, 4) == 715 and comb(13, 5) == 1287 and 2*255 < 715,
            "empty-set exclusion")

    rows = Path(__file__).with_name("certificate.tsv").read_text().splitlines()
    stats = verify(rows)
    for bad, budget in [(rows[:-1],255), (["1 2 3 8187"] + rows[1:],255), (rows,256)]:
        try:
            verify(bad, budget)
        except ValueError:
            pass
        else:
            raise ValueError("positive/negative control failed")
    more = Path(__file__).with_name("extremal.tsv").read_text().splitlines()
    eq = verify(more, 256, only_witness)
    require(eq[3] == 1, ("wrong number of witness leaves", eq))
    for wrong in [only_witness ^ 1, 0]:
        try:
            verify(more, 256, wrong)
        except ValueError:
            pass
        else:
            raise ValueError("wrong witness was accepted")
    print(f"Equality: {eq[0]} nodes, {eq[1]} cost-pruned children, "
          f"depth {eq[2]}, one witness leaf.")
    print(f"e(13,4) = 7936; exact certificate: {stats[0]} nodes, "
          f"{stats[1]} cost-pruned children, depth {stats[2]}.")


if __name__ == "__main__":
    test()
