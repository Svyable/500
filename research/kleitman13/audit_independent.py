#!/usr/bin/env python3
"""Independent audit of the e(13,4)=7936 certificates.

Written from the certificate semantics stated in README.md, not from
check.py: a shifted upset family with no four distinct pairwise disjoint
members and empty set omitted; omitting A forces every B with |B| <= |A|
and a_i <= b_i componentwise (subsets and rightward shifts); each
certificate row partitions [13] into four nonempty blocks, at least one
of which is omitted.  The upper tree must force >=256 omissions on every
path (budget 255); the extremal tree must force >=257 omissions or end
at exactly the weighted witness's omission set (budget 256, W leaf).

Falsifiers (truncation, mutation, wrong budget, wrong witness) must all
be rejected.  Explicit checks only: safe under `python3 -O`.
"""
import hashlib
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
FULL = (1 << 13) - 1
EXPECTED_SHA = {
    "certificate.tsv": "6acb75958048604151a8a7ffea7b074146af2a3984901d6cfe0b5011971a1581",
    "extremal.tsv": "8f1d1b29667c0bcb2026fe03d55a2f6796c5c01de0331882e5acc88366132458",
}


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def coords(mask):
    return [i for i in range(13) if mask >> i & 1]


_cache = {}


def force_out(a):
    """Bitmask over the 8192 subset indices forced omitted by omitting a."""
    if a in _cache:
        return _cache[a]
    A = coords(a)
    out = 0

    def rec(i, lo, mask):
        nonlocal out
        out |= 1 << mask
        if i == len(A):
            return
        for b in range(max(lo, A[i]), 13):
            rec(i + 1, b + 1, mask | (1 << b))

    rec(0, 0, 0)
    _cache[a] = out
    return out


def elementary_closure(a):
    """Closure under deleting an element and rightward-shifting one."""
    seen = {a}
    stack = [a]
    while stack:
        m = stack.pop()
        for i in range(13):
            if m >> i & 1:
                d = m & ~(1 << i)
                if d not in seen:
                    seen.add(d)
                    stack.append(d)
                for j in range(i + 1, 13):
                    if not (m >> j & 1):
                        s = d | (1 << j)
                        if s not in seen:
                            seen.add(s)
                            stack.append(s)
    out = 0
    for m in seen:
        out |= 1 << m
    return out


def witness_omissions(heavy=(0, 1)):
    out = 0
    for mask in range(8192):
        w = sum(2 if i in heavy else 1 for i in coords(mask))
        if w < 4:
            out |= 1 << mask
    return out


def check(lines, budget, allow_w, wit):
    stats = {"nodes": 0, "pruned": 0, "w": 0, "depth": 0}
    pos = 0
    sys.setrecursionlimit(100000)

    def rec(state, depth):
        nonlocal pos
        stats["depth"] = max(stats["depth"], depth)
        require(pos < len(lines), "certificate exhausted")
        if lines[pos] == "W":
            require(allow_w, "W leaf in upper certificate")
            require(state == wit, "W leaf state is not the witness omissions")
            pos += 1
            stats["w"] += 1
            return
        blocks = [int(x) for x in lines[pos].split()]
        pos += 1
        stats["nodes"] += 1
        require(len(blocks) == 4, f"row is not four blocks: {blocks}")
        union = 0
        for b in blocks:
            require(0 < b <= FULL, f"bad block {b}")
            require(not union & b, "blocks overlap")
            union |= b
            require(not (state >> b) & 1, "vacuous query: block already omitted")
        require(union == FULL, "blocks do not partition the ground set")
        for b in blocks:
            child = state | force_out(b)
            if child.bit_count() >= budget + 1:
                stats["pruned"] += 1
            else:
                rec(child, depth + 1)

    rec(force_out(0), 0)
    require(pos == len(lines), f"trailing rows: consumed {pos}/{len(lines)}")
    return stats


def expect_reject(name, fn):
    try:
        fn()
    except (ValueError, IndexError):
        print(f"falsifier rejected: {name}")
        return
    raise SystemExit(f"FALSIFIER ACCEPTED: {name}")


def main():
    # Propagation formula == elementary delete/right-shift closure.
    tests = [m for m in range(8192) if m.bit_count() <= 3]
    tests += [0b1111111111111, 0b1010101010101, 0b1111000011110, 0b0001111111000]
    for m in tests:
        require(force_out(m) == elementary_closure(m), f"propagation mismatch at {m}")
    print(f"propagation OK on {len(tests)} masks")

    wit = witness_omissions()
    require(wit.bit_count() == 256, "witness omission count != 256")
    # Every witness member has weight >= 4; total ground weight is 15 < 16,
    # so four pairwise disjoint members cannot exist.
    for mask in range(8192):
        if not (wit >> mask) & 1:
            w = sum(2 if i < 2 else 1 for i in coords(mask))
            require(w >= 4, "witness member of weight < 4")
    print("witness OK: 7936 members, weight >= 4 each, total weight 15")

    data = {}
    for name, sha in EXPECTED_SHA.items():
        raw = (HERE / name).read_bytes()
        require(hashlib.sha256(raw).hexdigest() == sha, f"{name} sha256 mismatch")
        data[name] = [ln.strip() for ln in raw.decode().splitlines() if ln.strip()]

    upper = check(data["certificate.tsv"], 255, False, wit)
    require(upper == {"nodes": 4062, "pruned": 12187, "w": 0, "depth": 18},
            f"upper stats {upper}")
    print(f"upper certificate OK: {upper}  (every path forces >= 256 omissions)")

    extremal = check(data["extremal.tsv"], 256, True, wit)
    require(extremal == {"nodes": 6471, "pruned": 19413, "w": 1, "depth": 20},
            f"extremal stats {extremal}")
    print(f"extremal certificate OK: {extremal}  (unique W leaf = witness)")

    lines = data["certificate.tsv"]
    expect_reject("truncated upper certificate",
                  lambda: check(lines[:-1], 255, False, wit))
    mutated = lines[:]
    first = [int(x) for x in mutated[0].split()]
    first[0] += 1
    mutated[0] = " ".join(map(str, first))
    expect_reject("mutated first partition",
                  lambda: check(mutated, 255, False, wit))
    expect_reject("upper certificate at false budget 256",
                  lambda: check(lines, 256, False, wit))
    expect_reject("extremal certificate, wrong heavy pair",
                  lambda: check(data["extremal.tsv"], 256, True,
                                witness_omissions(heavy=(0, 2))))
    print("E13_INDEPENDENT_AUDIT_PASS")


if __name__ == "__main__":
    main()
