#!/usr/bin/env python3
"""Pack cert.json into Lean packedGroups literal (CertDefs.lean format).

Base 65536, least-significant value first. Row encodings:
  monoShift 0,m,m',w | monoUpset 1,m,m',w | upper 3,m,w
  shadow 2,nTerms,terms...,5,shadows...,5,trig...,5,(pathLen,path...)...,w
Shadow paths are one-step shift-down chains from terms[trig[i]] to
shadows[i], derived here and re-verified (also under python3 -O).
With --check, verifies the packed literal in CertDefs.lean decodes to
exactly cert.json rows; otherwise prints the literal to stdout.
"""
import json, re, sys

N = 16
BASE = 65536
ROWS_PER_CHUNK = 5
CHUNKS_PER_GROUP = 40

def elems(m):
    return [i for i in range(N) if m >> i & 1]

def require(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")

def shift_path(t, w):
    """One-step shift-down path from mask t to componentwise-<= mask w."""
    cur = elems(t)
    target = elems(w)
    require(len(cur) == len(target)
            and all(a <= b for a, b in zip(target, cur)),
            f"no shift path {t} -> {w}")
    path = []
    mask = t
    for j in range(len(cur)):
        while cur[j] > target[j]:
            i = cur[j] - 1
            require(not (mask >> i & 1), "path collision")
            mask ^= (1 << i) ^ (1 << cur[j])
            cur[j] = i
            if mask != w:
                path.append(mask)
    require(mask == w, "path endpoint")
    return path

def encode_row(row):
    kind = row[0]
    if kind == "monoShift":
        vals = [0, row[1], row[2], row[3]]
    elif kind == "monoUpset":
        vals = [1, row[1], row[2], row[3]]
    elif kind == "upper":
        vals = [3, row[1], row[2]]
    elif kind == "shadow":
        _, terms, shadows, trig, w = row
        vals = [2, len(terms)] + list(terms) + [5] + list(shadows) \
            + [5] + list(trig) + [5]
        for s, ti in zip(shadows, trig):
            p = shift_path(terms[ti], s)
            vals += [len(p)] + p
        vals += [w]
    else:
        raise SystemExit(f"FAIL: unknown kind {kind}")
    require(all(0 <= v < BASE for v in vals), f"packed value >= {BASE}: {row}")
    return vals

def pack(cert):
    chunks = []
    rows = cert["rows"]
    for s in range(0, len(rows), ROWS_PER_CHUNK):
        part = rows[s:s + ROWS_PER_CHUNK]
        vals = []
        for row in part:
            vals += encode_row(row)
        packed = 0
        for v in reversed(vals):
            packed = packed * BASE + v
        chunks.append((len(part), packed))
    groups = [chunks[s:s + CHUNKS_PER_GROUP]
              for s in range(0, len(chunks), CHUNKS_PER_GROUP)]
    return groups

def literal(groups):
    lines = ["def packedGroups : List (List (Nat × Nat)) :="]
    glines = []
    for g in groups:
        items = ", ".join(f"({c}, {p:#x})" for c, p in g)
        glines.append(f"  [{items}]")
    lines.append("  [" + ",\n".join(x.strip() for x in glines) + "]")
    return "\n".join(lines)

def decode(groups):
    rows = []
    for g in groups:
        for count, packed in g:
            vals = []
            s = packed
            while s:
                vals.append(s % BASE)
                s //= BASE
            pos = 0
            def pop():
                nonlocal pos
                v = vals[pos] if pos < len(vals) else 0
                pos += 1
                return v
            for _ in range(count):
                kind = pop()
                if kind == 0:
                    rows.append(["monoShift", pop(), pop(), pop()])
                elif kind == 1:
                    rows.append(["monoUpset", pop(), pop(), pop()])
                elif kind == 2:
                    terms = [pop() for _ in range(pop())]
                    shadows = [pop() for _ in range(pop())]
                    trig = [pop() for _ in range(pop())]
                    paths = []
                    for _ in range(pop()):
                        paths.append([pop() for _ in range(pop())])
                    w = pop()
                    for s_, ti, p in zip(shadows, trig, paths):
                        require(p == shift_path(terms[ti], s_),
                                "packed path mismatch")
                    rows.append(["shadow", terms, shadows, trig, w])
                else:
                    rows.append(["upper", pop(), pop()])
    return rows

def main():
    check = "--check" in sys.argv
    with open("cert.json") as f:
        cert = json.load(f)
    groups = pack(cert)
    require(decode(groups) == cert["rows"], "roundtrip mismatch")
    if check:
        src = open("CertDefs.lean").read()
        m = re.search(r"def packedGroups[^\n]*\n(.*?)\n\ndef certRows",
                      src, re.S)
        require(m, "packedGroups not found in CertDefs.lean")
        pairs = [(int(c), int(p, 16))
                 for c, p in re.findall(r"\((\d+), (0x[0-9a-f]+)\)", m.group(1))]
        flat = [cp for g in groups for cp in g]
        require(pairs == flat, "CertDefs.lean packedGroups != cert.json")
        print(f"PASS pack rows={len(cert['rows'])} chunks={len(flat)} "
              f"groups={len(groups)}")
    else:
        print(literal(groups))

if __name__ == "__main__":
    main()
