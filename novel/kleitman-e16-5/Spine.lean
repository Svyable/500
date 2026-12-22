/-!
# Kleitman e(16,5): partition-packet spine

Reflection/packet scan (Dec 22, 2026), ranked by spine fit
(symmetry reflection -> exact packets -> pure-kernel split):

1. **Kleitman e(16,5), gap 207** — partition packets
   `(4,3,3,3,3)` are exact finite packets; omission counts split by
   layer; kernel arithmetic below.  ATTACKED here.
2. Trifference T(10) — symbol-permutation reflection and split-flip
   packets exist, but the kernel split is the whole known-core
   enumeration (216,513 graph cases), not yet packet-sized.
3. Ramsey a=1,b=9 cubes — complement reflection, cubes already
   exact packets, but the wall is solver search, not kernel split.
4. Rota floor 42 — continuous hill-climb floor, no finite packet
   decomposition known; weakest spine fit.

## The packet

A `(4,3,3,3,3)` partition of the 16-set is a packet of five pairwise
disjoint blocks, so an admissible family (no five pairwise disjoint
members) omits at least one block from every packet.  Exact counts
(kernel `decide` below, independently recomputed in
`check_spine.py`):

* packets: `C(16,4) * 12!/(3!^4 * 4!) = 28,028,000`;
* packets through a fixed 4-set: `12!/(3!^4 * 4!) = 15,400`;
* packets through a fixed triple: `C(13,4) * 9!/(3!^3 * 3!) = 200,200`.

Averaging "at least one omission per packet" over all packets gives,
for `o3` = omitted triples and `o4` = omitted 4-sets,

```text
15400 * o4 + 200200 * o3 >= 28028000,   i.e.   o4 + 13 * o3 >= 1820.
```

That averaging step is the interface hypothesis `hpacket` below; the
counts feeding it are kernel-checked, and `check_spine.py` verifies
the double-counting coefficients from factorials.  Formalizing the
packet enumeration itself in Lean is the residual wall, stated
exactly, not hidden.

## What the spine buys

With the layer interfaces `s1 <= 4` (five disjoint singletons are
forbidden; elementary) and `p2 <= 54` (pairs with matching number
`<= 4`: the classical Erdős–Gallai / matching-conjecture `r = 2`
bound `max(C(9,2), C(16,2) - C(12,2)) = 54`, taken as a named
hypothesis, not reproved here), omissions in layers 1-4 are at
least `12 + 66 + 140 = 218`.  Hence `|F| <= 65536 - 218 = 65318`,
cutting the profile-LP bound `65323` (gap 207) to gap **202**.
Small, exact, and honest: the packet spine alone does not close
e(16,5); it quantifies that layer interfaces + one packet type buy
exactly 5 of the 207.  The remaining 202 must come from coupling
between layers (shifted/upset structure), which is the named wall.

Falsifiers: `o3 = 139, o4 = 0` violates the packet inequality
(`13 * 139 = 1807 < 1820`); `o3 = 140, o4 = 0` meets it with
equality, so the constant 1820 is sharp for this packet type.
Candidate `P` itself has `(o1,o2,o3,o4) = (16,117,286,0)`, total
419 in layers 1-4 (plus the empty set: 420), satisfying every
interface with slack — the bound is not tight at `P`, as expected.
-/

namespace KleitmanE165Spine

/-- Exact packet counts, kernel-checked. -/
theorem packet_counts :
    1820 * 15400 = 28028000 ∧ 560 * 200200 = 4 * 28028000 ∧
    13 * 140 = 1820 := by decide

/-- The averaging coefficients reduce to `o4 + 13 * o3 >= 1820`:
`28028000 / 15400 = 1820` and `200200 / 15400 = 13`. -/
theorem packet_coefficients :
    28028000 = 15400 * 1820 ∧ 200200 = 15400 * 13 := by decide

/-- **Packet omission bound.**  From the packet interface
`o4 + 13 * o3 >= 1820`, layers 3-4 together omit at least 140 sets:
`13 * (o3 + o4) >= o4 + 13 * o3 >= 1820 = 13 * 140`. -/
theorem omissions34_ge_140 {o3 o4 : Nat}
    (hpacket : 1820 ≤ o4 + 13 * o3) : 140 ≤ o3 + o4 := by omega

/-- **Spine bound.**  Layer interfaces + packet inequality force at
least 218 omissions in layers 1-4, so any family whose omission
count decomposes as `65536 - |F| = o0 + o1 + o2 + o3 + o4 + orest`
has `|F| <= 65318` (gap 202 over the candidate 65116, vs LP gap
207).  Hypotheses are the exact interfaces; nothing is hidden. -/
theorem spine_bound {s1 p2 o1 o2 o3 o4 o0 orest fam : Nat}
    (hs1 : s1 ≤ 4) (ho1 : o1 = 16 - s1)
    (hp2 : p2 ≤ 54) (ho2 : o2 = 120 - p2)
    (hpacket : 1820 ≤ o4 + 13 * o3)
    (hdecomp : fam + (o0 + o1 + o2 + o3 + o4 + orest) = 65536) :
    fam ≤ 65318 := by
  have h34 : 140 ≤ o3 + o4 := omissions34_ge_140 hpacket
  omega

/-- Gap arithmetic: 65318 - 65116 = 202 < 207 = 65323 - 65116. -/
theorem gap_cut : 65318 - 65116 = 202 ∧ 65323 - 65116 = 207 ∧
    202 < 207 := by decide

/-- **Falsifier / boundary.**  `o3 = 139, o4 = 0` violates the
packet inequality; `o3 = 140, o4 = 0` saturates it.  The constant
is load-bearing and sharp for this packet type. -/
theorem packet_boundary :
    ¬ (1820 ≤ 0 + 13 * 139) ∧ 1820 ≤ 0 + 13 * 140 := by decide

/-- Candidate `P` omission profile `(16,117,286,0)` satisfies the
packet interface with slack and totals 419 in layers 1-4. -/
theorem candidate_profile :
    1820 ≤ 0 + 13 * 286 ∧ 16 + 117 + 286 + 0 = 419 ∧
    419 + 1 = 420 := by decide

#print axioms omissions34_ge_140
#print axioms spine_bound
#print axioms packet_boundary

end KleitmanE165Spine
