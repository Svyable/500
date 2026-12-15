#!/usr/bin/env python3
"""Deterministic certificate producer; every generated witness is checked by Lean."""
from pathlib import Path
from itertools import combinations, product
import re
import sys

ROOT = Path(__file__).resolve().parent
N = 3**9
BLOCK = 729

def require(cond, msg):
    if not cond:
        raise AssertionError(msg)

def read_cores():
    s = (ROOT / "Covering.lean").read_text().split("def core : Nat", 1)[1]
    s = s.split("| _ => []", 1)[0]
    rows = {int(i): list(map(int, re.findall(r"\d+", a)))
            for i, a in re.findall(r"\|\s*(\d+)\s*=>\s*\[([^\]]+)\]", s)}
    require(set(rows) == set(range(11)), "core index mismatch")
    for i, row in rows.items():
        require(len(set(row)) == len(row) == 27, f"size {i}")
        require(all(0 <= w < N for w in row), f"range {i}")
    return [rows[i] for i in range(11)]

def trits(w):
    return tuple(w // 3**j % 3 for j in range(9))

def neighbours(w, r):
    """Enumerate Hamming balls by changed coordinate sets, not by testing masks."""
    t = trits(w)
    for k in range(r+1):
        for I in combinations(range(9), k):
            for replacements in product(*[tuple(a for a in range(3) if a != t[j])
                                          for j in I]):
                yield w + sum((a-t[j])*3**j for j,a in zip(I,replacements))

def generate(output):
    output.mkdir(parents=True, exist_ok=True)
    cores = read_cores()
    (output/"cores.txt").write_text("".join(" ".join(map(str,row))+"\n" for row in cores))
    for i,C in enumerate(cores):
        words = list(map(trits,C))
        require(all(any(len({a[j],b[j],c[j]})==3 for j in range(9))
                    for a,b,c in combinations(words,3)), f"trifference {i}")
        witness = [-1]*N
        radius3 = set()
        for j,w in enumerate(C):
            for h in neighbours(w,4):
                if witness[h] < 0:
                    witness[h] = j
            radius3.update(neighbours(w,3))
        require(min(witness)>=0, f"radius four fails {i}")
        far = next(h for h in range(N) if h not in radius3)
        # A second, direct digit-agreement check independently validates all entries.
        for h,j in enumerate(witness):
            require(sum(a==b for a,b in zip(words[j],trits(h)))>=5,
                    f"witness {i},{h}")
        require(max(sum(a==b for a,b in zip(t,trits(far))) for t in words)==5,
                f"radius three boundary {i}")
        lines = ["import Covering", "", "namespace Cover399",
                 "set_option maxRecDepth 100000",
                 "set_option maxHeartbeats 0", "",
                 f"theorem known_cover_{i} : Covers (core {i}) := by",
                 "  apply blocks_cover",
                 "  intro b hb",
                 "  have cases : " + " ∨ ".join(f"b = {b}" for b in range(27)) + " := by omega",
                 "  rcases cases with " + " | ".join("rfl" for _ in range(27))]
        for b in range(27):
            packed = sum(witness[BLOCK*b+j] << (5*j) for j in range(BLOCK))
            lines.append(f"  · exact ⟨{packed}, by decide +kernel⟩")
        lines += ["", f"theorem known_far_{i} : ∃ h : Nat, h < 19683 ∧ "
                   f"∀ w ∈ core {i}, hits 9 w h ≤ 5 := by",
                   f"  exact ⟨{far}, by decide +kernel⟩",
                   "", "end Cover399",
                   f"#print axioms Cover399.known_cover_{i}",
                   f"#print axioms Cover399.known_far_{i}"]
        (output/f"Cert{i:02}.lean").write_text("\n".join(lines)+"\n")
        print(f"core {i+1}: 19683 masks covered; radius-three counterexample {far}; "
              f"{N-len(radius3)} masks not covered by radius three")
    print("216513 witnesses and 32175 trifferent triples independently checked.")

if __name__=="__main__":
    generate(Path(sys.argv[1]))
