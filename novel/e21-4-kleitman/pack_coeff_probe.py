#!/usr/bin/env python3
"""Pack coefficient contributions of cert.json for the e21 trie probe.

The coefficient-floor check is the unmeasured half of the Lean bridge:
159,145 signed contributions (mono rows contribute +W at the mask and
-W at its shift-down; other rows +W per mask) over 82,160 small masks,
every total >= D = 1000.  This probe packs the contributions of three
8192-mask blocks (block 0 = worst block, 9,207 contributions; block 2;
block 64) as base-2^37 codes

    code = (delta + 2^23) * 8192 + (mask % 8192),   |delta| <= 8,212,603 < 2^23

four codes per Nat literal, so E21CoeffProbe.lean can fold them into a
depth-13 binary trie (the e17 CTree design) and kernel-`decide` the
floor scan.  Soundness does not depend on this script: the Lean file
re-verifies the floor from the decoded contributions alone.  What this
script checks: literals in the Lean file match cert.json exactly,
decode round-trips, block statistics, the boundary mask (coefficient
exactly 1000) used for the falsifier, and trie node counts (sharing).
Explicit raises only; safe under `python3 -O`.

Usage: pack_coeff_probe.py          # check literals vs cert.json
       pack_coeff_probe.py --emit   # regenerate E21CoeffProbe.lean
"""
import json
import os
import re
import sys
from collections import Counter, defaultdict

BLOCK = 8192
OFFSET = 1 << 23
CODE_BASE = 1 << 37
CODES_PER_LIT = 4
CHUNKS = [0, 2, 64]
HERE = os.path.dirname(os.path.abspath(__file__))


def require(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def contributions(cert):
    out = []
    for r in cert["rows"]:
        k, ms, W = r["kind"], r["masks"], r["weight"]
        if k == "mono_shift":
            out.append((ms[0], W))
            out.append((ms[1], -W))
        else:
            out.extend((m, W) for m in ms)
    return out


def pack_block(contribs, block):
    codes = []
    for m, d in contribs:
        if m // BLOCK == block:
            require(abs(d) < OFFSET, "delta out of offset range")
            codes.append((d + OFFSET) * BLOCK + (m % BLOCK))
    require(all(0 <= c < CODE_BASE for c in codes), "code out of base")
    lits = []
    for i in range(0, len(codes), CODES_PER_LIT):
        grp = codes[i:i + CODES_PER_LIT]
        grp = grp + [(OFFSET * BLOCK)] * (CODES_PER_LIT - len(grp))
        lit = sum(c << (37 * j) for j, c in enumerate(grp))
        # round-trip
        s, dec = lit, []
        for _ in range(CODES_PER_LIT):
            dec.append(s % CODE_BASE)
            s //= CODE_BASE
        require(dec == grp and s == 0, "literal decode mismatch")
        lits.append(lit)
    return codes, lits


def trie_nodes(masks, depth=13):
    """Nodes in LSB-first binary trie of local masks (prefix sharing)."""
    seen = set()
    for m in masks:
        for d in range(depth + 1):
            seen.add((d, m & ((1 << d) - 1)))
    return len(seen)


def probe_data(cert):
    contribs = contributions(cert)
    require(len(contribs) == 159145, f"contribution count {len(contribs)}")
    agg = defaultdict(int)
    for m, d in contribs:
        agg[m] += d
    small = [m for m in range(1 << 21) if bin(m).count("1") <= 6]
    require(len(small) == 82160, "small mask count")
    require(min(agg[m] for m in small) == 1000, "coeff floor not exactly 1000")
    blocks = Counter(m // BLOCK for m, _ in contribs)
    require(blocks.most_common(1)[0] == (0, 9207), "block 0 not worst/9207")
    data = {"contribs": contribs, "agg": agg, "blocks": blocks, "chunks": {}}
    for b in CHUNKS:
        codes, lits = pack_block(contribs, b)
        masks = [m % BLOCK for m, _ in contribs if m // BLOCK == b]
        data["chunks"][b] = {
            "codes": codes, "lits": lits, "ncontrib": len(codes),
            "distinct": len(set(masks)), "nodes": trie_nodes(set(masks)),
        }
    # Boundary mask in block 0: coefficient exactly 1000 (falsifier target).
    boundary = min(m for m in small if m < BLOCK and agg[m] == 1000)
    data["boundary"] = boundary
    return data


LEAN_HEAD = """/-!
# e(21,4) — coefficient-trie throughput probe (worst blocks)

Labels exact: **PROBE** = bounded blocks of the exact dual
certificate's coefficient contributions (`cert.json`, 81,141 rows,
`D = 1000`, 159,145 signed contributions over 82,160 small masks)
folded into a depth-13 binary trie and floor-scanned by kernel
`decide`; **CANDIDATE** = `e(21,4) = 2,078,148` is still not a Lean
theorem in this repo.  This file does **not** prove the shifted
bound, the full coefficient floor, compression, or `e(21,4)`.

What it proves, for mask blocks 0 (worst block: 9,207 contributions),
2, and 64 (block = `mask / 8192`, 247 nonempty blocks of 256):

* `coeffChunk{0,2,64}_true`: every popcount-`≤ 6` mask in the block
  receives total coefficient `≥ 1000` from the packed contributions,
  via the e17 `CTree` design (cloned proof plan, re-proved here;
  status not inherited) and the generic `checkTree_spec`.
* `boundary_lookup`: a block-0 mask sits exactly at the floor
  (coefficient `= 1000`), and `mutated_rejected`: subtracting 1 from
  it makes the floor scan `false` — the check discriminates at the
  boundary, it does not merely pass.
Trie sharing (packer-measured): block 0 has 9,207 contributions to
4,096 distinct masks in a 9,907-node trie (11,623 `countNodes`
slots including empty children) — 2.25 contributions per leaf.

Contributions are packed base-`2^37` codes
`(delta + 2^23) * 8192 + mask % 8192`, four per Nat literal, generated
from `cert.json` by `pack_coeff_probe.py`, which also verifies the
literals match.  Soundness of the floor statements does not depend on
the packer, only on the decoded contributions.  The remaining bridge
obligation this probe does **not** discharge: linking the packed
contribution list to `contribOf certRows` once all rows are packed
(the e17 architecture filters `contribOf certRows` per chunk; at e21
scale that re-filtering is the thing to avoid — see README).
Throughput measurements are recorded in `README.md`.
-/

set_option maxRecDepth 1000000

namespace E21Coeff

/-- Popcount of the low `d` bits, recursing with the trie. -/
def pcBits : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, m => m % 2 + pcBits d (m / 2)

/-! ## Coefficient trie (depth 13 within an 8192-mask block), e17 design -/

inductive CTree where
  | empty
  | leaf (v : Int)
  | node (l r : CTree)

def lookup : Nat → CTree → Nat → Int
  | 0, .leaf v, _ => v
  | n + 1, .node l r, m =>
      if m % 2 = 0 then lookup n l (m / 2) else lookup n r (m / 2)
  | _, _, _ => 0

def update : Nat → CTree → Nat → Int → CTree
  | 0, .leaf v, _, c => .leaf (v + c)
  | 0, .empty, _, c => .leaf c
  | n + 1, .node l r, m, c =>
      if m % 2 = 0 then .node (update n l (m / 2) c) r
      else .node l (update n r (m / 2) c)
  | n + 1, .empty, m, c =>
      if m % 2 = 0 then .node (update n .empty (m / 2) c) .empty
      else .node .empty (update n .empty (m / 2) c)
  | _, t, _, _ => t

def countNodes : CTree → Nat
  | .empty => 1
  | .leaf _ => 1
  | .node l r => 1 + countNodes l + countNodes r

/-! ## Packed contributions: base-`2^37` codes, four per literal -/

/-- Apply one code `(delta + 2^23) * 8192 + localMask`. -/
def applyCode (t : CTree) (code : Nat) : CTree :=
  update 13 t (code % 8192) ((code / 8192 : Int) - 8388608)

def applyLit (t : CTree) (lit : Nat) : CTree :=
  let t := applyCode t (lit % 137438953472)
  let t := applyCode t ((lit / 137438953472) % 137438953472)
  let t := applyCode t ((lit / 137438953472 ^ 2) % 137438953472)
  applyCode t ((lit / 137438953472 ^ 3) % 137438953472)

def buildTree (lits : List Nat) : CTree :=
  lits.foldl applyLit .empty

/-- Floor scan by trie traversal: `p` is the popcount already fixed
(block high bits plus path bits).  An absent subtree is rejected
exactly when the rest-zero mask in it is small (`p ≤ 6`), since that
mask would have coefficient 0.  Traversal visits each trie node
once; the naive per-mask scan re-forces the tree expression at every
mask in the kernel and measured ~3x slower on block 64. -/
def checkTree : Nat → Nat → CTree → Bool
  | 0, p, .leaf v => decide (p ≤ 6 → (1000 : Int) ≤ v)
  | 0, p, .empty => decide (6 < p)
  | 0, _, .node _ _ => false
  | _ + 1, p, .empty => decide (6 < p)
  | _ + 1, _, .leaf _ => false
  | d + 1, p, .node l r => checkTree d p l && checkTree d (p + 1) r

theorem checkTree_spec :
    ∀ (d : Nat) (t : CTree) (p m : Nat), m < 2 ^ d →
      checkTree d p t = true → p + pcBits d m ≤ 6 →
      (1000 : Int) ≤ lookup d t m := by
  intro d
  induction d with
  | zero =>
      intro t p m _ hcheck hpc
      cases t with
      | empty =>
          simp only [checkTree, decide_eq_true_eq] at hcheck
          simp only [pcBits] at hpc
          omega
      | leaf v =>
          simp only [checkTree, decide_eq_true_eq] at hcheck
          simp only [pcBits] at hpc
          exact hcheck (by omega)
      | node l r => simp [checkTree] at hcheck
  | succ d ih =>
      intro t p m hm hcheck hpc
      cases t with
      | empty =>
          simp only [checkTree, decide_eq_true_eq] at hcheck
          simp only [pcBits] at hpc
          omega
      | leaf v => simp [checkTree] at hcheck
      | node l r =>
          simp only [checkTree, Bool.and_eq_true] at hcheck
          have hm2 : m / 2 < 2 ^ d := by
            have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
              rw [Nat.pow_succ]; omega
            omega
          by_cases hpar : m % 2 = 0
          · have hlook : lookup (d + 1) (.node l r) m = lookup d l (m / 2) := by
              simp [lookup, hpar]
            rw [hlook]
            exact ih l p (m / 2) hm2 hcheck.1 (by
              simp only [pcBits, hpar] at hpc; omega)
          · have hpar1 : m % 2 = 1 := by omega
            have hlook : lookup (d + 1) (.node l r) m = lookup d r (m / 2) := by
              simp [lookup, hpar]
            rw [hlook]
            exact ih r (p + 1) (m / 2) hm2 hcheck.2 (by
              simp only [pcBits, hpar1] at hpc; omega)

"""


def emit(data):
    parts = [LEAN_HEAD]
    for b in CHUNKS:
        lits = data["chunks"][b]["lits"]
        body = ",\n    ".join(hex(x) for x in lits)
        parts.append(f"def chunk{b}Lits : List Nat :=\n  [{body}]\n\n")
    bnd = data["boundary"]
    nodes0 = data["chunks"][0]["nodes"]
    # countNodes counts .empty children too; compute exact Lean count in python
    parts.append(f"""theorem coeffChunk0_true :
    checkTree 13 0 (buildTree chunk0Lits) = true := by
  decide +kernel

theorem coeffChunk2_true :
    checkTree 13 1 (buildTree chunk2Lits) = true := by
  decide +kernel

theorem coeffChunk64_true :
    checkTree 13 1 (buildTree chunk64Lits) = true := by
  decide +kernel

/-- Boundary control: mask {bnd} sits exactly at the floor. -/
theorem boundary_lookup :
    lookup 13 (buildTree chunk0Lits) {bnd} = 1000 := by
  decide +kernel

/-- Falsifier control: one unit below the floor at the boundary mask
and the scan rejects. -/
theorem mutated_rejected :
    checkTree 13 0 (update 13 (buildTree chunk0Lits) {bnd} (-1))
      = false := by
  decide +kernel

#print axioms checkTree_spec
#print axioms coeffChunk0_true
#print axioms coeffChunk2_true
#print axioms coeffChunk64_true
#print axioms boundary_lookup
#print axioms mutated_rejected

end E21Coeff
""")
    return "".join(parts)


def lean_nodes(data):
    """Exact countNodes of block-0 trie (empty children counted).

    Present internal nodes at remaining depth d are distinct low
    (13-d)-bit prefixes of present masks; each contributes itself
    plus empty-child slots where no mask continues that way."""
    masks = set(m % BLOCK for m, _ in data["contribs"] if m // BLOCK == 0)
    total = len(masks)  # leaves
    for d in range(1, 14):
        prefixes = set(m & ((1 << (13 - d)) - 1) for m in masks)
        children = set(m & ((1 << (14 - d)) - 1) for m in masks)
        total += len(prefixes) + (2 * len(prefixes) - len(children))
    return total


def main():
    cert = json.load(open(os.path.join(HERE, "cert.json")))
    require(len(cert["rows"]) == 81141, "cert row count pin")
    data = probe_data(cert)
    lean_path = os.path.join(HERE, "E21CoeffProbe.lean")
    if "--emit" in sys.argv:
        with open(lean_path, "w") as f:
            f.write(emit(data))
        print("emitted E21CoeffProbe.lean")
    matched = False
    if os.path.exists(lean_path):
        text = open(lean_path).read()
        for b in CHUNKS:
            m = re.search(rf"def chunk{b}Lits : List Nat :=\s*\[(.*?)\]",
                          text, re.S)
            require(m is not None, f"chunk{b}Lits not found")
            found = [int(h, 16) for h in re.findall(r"0x[0-9a-f]+", m.group(1))]
            require(found == data["chunks"][b]["lits"],
                    f"chunk{b}Lits do not match cert.json contributions")
        require(f"lookup 13 (buildTree chunk0Lits) {data['boundary']} = 1000"
                in text, "boundary mask pin mismatch")
        matched = True
    stats = " ".join(
        f"block{b}:contrib={data['chunks'][b]['ncontrib']},"
        f"distinct={data['chunks'][b]['distinct']},"
        f"trie_nodes={data['chunks'][b]['nodes']},"
        f"lits={len(data['chunks'][b]['lits'])}" for b in CHUNKS)
    print(f"PASS pack_coeff_probe contribs=159145 blocks_nonempty="
          f"{len(data['blocks'])} boundary_mask={data['boundary']} "
          f"chunk0_lean_nodes={lean_nodes(data)} {stats} "
          f"matches_E21CoeffProbe={matched}")


if __name__ == "__main__":
    main()
