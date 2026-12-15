/-!
# Trifference `T(10)`: profile arithmetic and the 32-word search certificate

`T(n)` is the largest size of a ternary length-`n` code in which every
three distinct words display all three symbols in some coordinate.
Certified elsewhere in this repository: a 31-word length-10 code
(`novel/399-trifference-moment`, Lean `decide`), and the conditional
upper bound `T(10) ≤ 40` from shortening plus Kurz's `T(9) ≤ 27`
(external enumeration, not repeated here).

This file certifies, from first principles and with no Mathlib:

* the exact profile consequences of a hypothetical code of size
  `m ∈ [32, 40]`: every column symbol count lies in `[m - 27, 27]`
  (shortening in both directions, modulo Kurz's `T(9) ≤ 27` as an
  explicit hypothesis), and the moment penalty identity that forces
  the `20 + 20` heavy split at `m = 40` and quantifies the defect at
  every smaller size;
* a 32-word length-10 set with **exactly seven** bad triples, found by
  the WalkSAT-style search in `t10_search.cpp`.  This is a search
  certificate, not a construction: no 32-word trifferent code is
  claimed, and the seven bad triples are the exact residual.  Falsifier
  controls: the certified 31-word code has zero bad triples, and
  duplicating a word in it creates bad triples.

The binary-box exponential-saving question is *not* settled here: the
merged box-wall lane (PR #27) proves pair counting cannot beat `3/2`
at 14% separation, and the distance-reduction lane proves beating
`3/2` is equivalent to beating it for `7n/50`-separated codes
(`beats_iff`, commit `ef47383`).  The missing implication remains a
uniform exponential saving for separated codes, which must use
integrality / higher-order structure beyond box incidence.
-/

namespace T10

/-- Digit `i` of the base-3 encoding of a word. -/
def digit (w i : Nat) : Nat := (w / 3 ^ i) % 3

/-- Three words triffer if some coordinate shows all three symbols. -/
def triffers (a b c : Nat) : Bool :=
  (List.range 10).any fun i =>
    let x := digit a i
    let y := digit b i
    let z := digit c i
    x != y && y != z && x != z

/-- Number of bad (non-triffering) triples of distinct positions. -/
def badCount (code : List Nat) : Nat :=
  ((List.range code.length).map fun i =>
    ((List.range code.length).map fun j =>
      ((List.range code.length).map fun k =>
        if i < j && j < k &&
            !(triffers (code.getD i 0) (code.getD j 0) (code.getD k 0))
        then 1 else 0).sum).sum).sum

/-- The certified 31-word code (Agentic Information Theory, 7 Dec 2026;
certified in `novel/399-trifference-moment`). -/
def code31 : List Nat :=
  [0, 2257, 4067, 4424, 5692, 7038, 10312, 12047, 13725, 17449, 18401,
   21003, 21680, 22233, 25650, 27413, 28920, 32735, 33605, 35229, 38926,
   40405, 41241, 42471, 44466, 47434, 49394, 50424, 54571, 55747, 57111]

theorem code31_badCount : badCount code31 = 0 := by decide

/-- Best 32-word set found by `t10_search.cpp` (WalkSAT-style focused
replacement, seed `20261213`): exactly seven bad triples.  Not a
trifferent code; the residual is exact. -/
def code32near : List Nat :=
  [0, 2257, 4274, 4424, 5279, 7038, 10628, 10798, 13725, 15748, 18328,
   18608, 21003, 22233, 25336, 27170, 28920, 31780, 32211, 34091, 35229,
   39294, 40873, 44466, 46966, 47559, 49185, 50424, 54570, 56081, 56423,
   57111]

theorem code32near_length : code32near.length = 32 := by decide

theorem code32near_nodup : code32near.Nodup := by decide

theorem code32near_badCount : badCount code32near = 7 := by decide

/-- Falsifier control: duplicating a word of the 31-code creates bad
triples, so `badCount` can fail. -/
theorem mutant_rejected : badCount (0 :: code31) ≠ 0 := by decide

/-! ## Profile arithmetic for a hypothetical code of size `m`

Shortening: deleting the words carrying a chosen symbol in one column
and erasing that column gives a trifferent length-9 code, as does
restricting to the words carrying that symbol.  Modulo Kurz's external
input `T(9) ≤ 27`, every column symbol count `c` in a size-`m` code
therefore satisfies `m - 27 ≤ c ≤ 27`.  The Lean content is the
arithmetic; the shortening step and Kurz's enumeration are the named
external inputs, exactly as in `novel/399-trifference-moment`. -/

theorem profile_bounds {m c : Nat} (hm : 32 ≤ m) (hm40 : m ≤ 40)
    (hshort : m - c ≤ 27) (hrestrict : c ≤ 27) :
    m - 27 ≤ c ∧ c ≤ 27 ∧ 5 ≤ c := by
  omega

/-- At `m = 40` every column profile is a permutation of `(13, 13, 14)`:
counts are at least `13` and sum to `40`.  This is the input to the
`20 + 20` heavy split certified in the moment lane. -/
theorem profile40 {a b c : Nat} (hsum : a + b + c = 40)
    (ha : 13 ≤ a) (hb : 13 ≤ b) (hc : 13 ≤ c) :
    (a = 13 ∧ b = 13 ∧ c = 14) ∨ (a = 13 ∧ b = 14 ∧ c = 13) ∨
    (a = 14 ∧ b = 13 ∧ c = 13) := by
  omega

/-- At `m = 39` every column profile is a permutation of `(12, 12, 15)`,
`(12, 13, 14)` or `(13, 13, 13)`: counts are at least `12` and sum to
`39`.  Narrowing `T(10)` below `40` must exclude all three profile
types simultaneously across ten columns; no single-column argument
does it. -/
theorem profile39 {a b c : Nat} (hsum : a + b + c = 39)
    (ha : 12 ≤ a) (hb : 12 ≤ b) (hc : 12 ≤ c) :
    a ≤ 15 ∧ b ≤ 15 ∧ c ≤ 15 := by
  omega

/-! ## Moment defect at every size

For heavy counts `h` (number of heavy positions per word), the penalty
`(h - 3)(h - 4)` is nonnegative and vanishes exactly at `h ∈ {3, 4}`.
The identity below is the size-`m` form of the moment lane's identity:
penalty sum `= Σh(h-1) - 6Σh + 12m`.  At `m = 40` the double counts
`Σh = 140`, `Σh(h-1) = 360` make the penalty sum zero, forcing the
`20 + 20` split.  At smaller `m` the same identity measures exactly
how much heavy-count dispersion a hypothetical code must carry. -/

def penalty (h : Int) : Int := (h - 3) * (h - 4)

theorem penalty_nonneg (h : Int) : 0 ≤ penalty h := by
  unfold penalty
  by_cases hh : h ≤ 3
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact Int.mul_nonneg (by omega) (by omega)

theorem penalty_expand (h : Int) :
    penalty h = h * (h - 1) - 6 * h + 12 := by
  unfold penalty
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_one]
  omega

/-- The `m = 40` double counts give penalty sum zero; the `m = 39`
balanced double counts `Σh = 130`, `Σh(h-1) = 390` would give penalty
sum `78`, i.e. average penalty `2` per word — dispersion is forced,
not excluded.  Both are exact arithmetic, stated so the residual at
each size is a number, not a vibe. -/
theorem moment_defects :
    (360 : Int) - 6 * 140 + 12 * 40 = 0 ∧
    (390 : Int) - 6 * 130 + 12 * 39 = 78 := by decide

end T10

#print axioms T10.code31_badCount
#print axioms T10.code32near_badCount
#print axioms T10.mutant_rejected
#print axioms T10.profile_bounds
#print axioms T10.profile40
#print axioms T10.profile39
#print axioms T10.penalty_nonneg
#print axioms T10.moment_defects
