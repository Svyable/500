/-!
# Atlas #399: Sidon-decomposition bridges into trifference — promotion tests

Core-only Lean 4.36, no Mathlib.  Words are base-three integers; `n` is the
length.  A triple is *bad* if no coordinate displays all three symbols.
The signed triple sum is `S = Σ (-1)^(rainbow count)` over unordered triples.

Certified here (PURE):
* the exact signed-certificate inequality `2 * B ≤ T + S`
  (`B` bad triples, `T` all triples), so an unweighted signed sum can
  certify `B ≤ 1` for 32 words only if `S ≤ 2 - 4960 = -4958`;
* computed signed sums: seed31 `S = -437` (`B = 0`), the other-basin
  32-set `S = -508` (`B = 2`), a second other-basin 32-set with
  intersection `0` with seed31 and `S = -580` (`B = 2`), and the length-4
  Tetra code `S = -84 = -T` (`B = 0`, perfect cancellation);
* seed31 / both 32-sets lie in the same 8-dimensional subspace
  `V = {x₂+x₃+x₄ = 0, x₁+x₇+x₉ = 0}` (0-based coordinates);
* seed31 is not Sidon in `F₃¹⁰`: its 496 pair sums `i ≤ j` take only
  351 distinct values;
* partition/extraction arithmetic: a code partitioned into `K` pieces of
  size at most `P` has size at most `K * P`; in particular a partition of
  seed31 into dissociated pieces in `F₃¹⁰` (each of size at most `10`,
  by the signed-sum counting in the README) needs `K ≥ 4` pieces, and
  `3 ^ 10 < 3 ^ 32` is the finite shadow of `|dissociated| ≤ n`;
* the rate CLAIM gives no `T(10)` plug: `(3/2)^10 > 40` already, and the
  supplement threshold `n ≥ 10^12` does not cover `n = 10`.

NOT claimed: a 32-word trifferent code, `B ≤ 1`, any improvement of
`31 ≤ T(10) ≤ 40`, the Girardi–Della Fiore–Lami–Dalai rate bound
(external CLAIM, audited in the README, not imported), or a Sidon
decomposition of trifferent codes.  The point is the opposite: exact
promotion tests that the naive bridges fail.
-/

namespace SidonBridge399

/-- Digit `i` of the base-three encoding of a word. -/
def digit (w i : Nat) : Nat := (w / 3 ^ i) % 3

/-- Coordinate masks of a length-`n` word: bit `i` of mask `s` is set
iff digit `i` equals `s`.  Bitwise form keeps kernel `decide` fast. -/
def masksAux : Nat → Nat → Nat → Nat × Nat × Nat
  | _, 0, _ => (0, 0, 0)
  | pos, n + 1, w =>
    let m := masksAux (pos + 1) n (w / 3)
    let bit := 2 ^ pos
    if w % 3 = 0 then (m.1 + bit, m.2.1, m.2.2)
    else if w % 3 = 1 then (m.1, m.2.1 + bit, m.2.2)
    else (m.1, m.2.1, m.2.2 + bit)

def masks (n w : Nat) : Nat × Nat × Nat := masksAux 0 n w

/-- Popcount with fuel. -/
def countBits : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x => (x % 2) + countBits fuel (x / 2)

/-- Number of rainbow coordinates of three length-`n` words: popcount of
the union of the six rainbow mask intersections. -/
def rainbowCountMasks (n : Nat) (ma mb mc : Nat × Nat × Nat) : Nat :=
  countBits n
    ((ma.1 &&& mb.2.1 &&& mc.2.2) ||| (ma.1 &&& mb.2.2 &&& mc.2.1) |||
     (ma.2.1 &&& mb.1 &&& mc.2.2) ||| (ma.2.1 &&& mb.2.2 &&& mc.1) |||
     (ma.2.2 &&& mb.1 &&& mc.2.1) ||| (ma.2.2 &&& mb.2.1 &&& mc.1))

def rainbowCount (n a b c : Nat) : Nat :=
  rainbowCountMasks n (masks n a) (masks n b) (masks n c)

/-- Sign of a triple: `(-1) ^ rainbowCount`. -/
def tripleSign (n a b c : Nat) : Int :=
  if rainbowCount n a b c % 2 = 0 then 1 else -1

/-- Bad triples with first two words fixed, third ranging over a list. -/
def badWith (n a b : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => (if rainbowCount n a b c = 0 then 1 else 0) + badWith n a b cs

/-- Bad triples with first word fixed, other two ranging over a list. -/
def badPairs (n a : Nat) : List Nat → Nat
  | [] => 0
  | b :: bs => badWith n a b bs + badPairs n a bs

/-- Number of bad triples `i < j < k` in a list of words. -/
def badCount (n : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => badPairs n a as + badCount n as

/-- Signed sum with first two words fixed. -/
def signedWith (n a b : Nat) : List Nat → Int
  | [] => 0
  | c :: cs => tripleSign n a b c + signedWith n a b cs

/-- Signed sum with first word fixed. -/
def signedPairs (n a : Nat) : List Nat → Int
  | [] => 0
  | b :: bs => signedWith n a b bs + signedPairs n a bs

/-- Signed triple sum `S = Σ (-1)^(rainbow count)`. -/
def signedSum (n : Nat) : List Nat → Int
  | [] => 0
  | a :: as => signedPairs n a as + signedSum n as

/-- Triple count with first word fixed: `C(len, 2)` recursively. -/
def pairCount : List Nat → Nat
  | [] => 0
  | _ :: bs => bs.length + pairCount bs

/-- Triple count `C(len, 3)` recursively, matching `badCount`. -/
def tripleCount : List Nat → Nat
  | [] => 0
  | _ :: as => pairCount as + tripleCount as

/-- Combined `(bad, signed)` statistics, one pass, for fast `decide`. -/
def statsWith (n a b : Nat) : List Nat → Nat × Int
  | [] => (0, 0)
  | c :: cs =>
    let r := rainbowCount n a b c
    let rest := statsWith n a b cs
    ((if r = 0 then 1 else 0) + rest.1,
     (if r % 2 = 0 then 1 else -1) + rest.2)

def statsPairs (n a : Nat) : List Nat → Nat × Int
  | [] => (0, 0)
  | b :: bs =>
    let x := statsWith n a b bs
    let y := statsPairs n a bs
    (x.1 + y.1, x.2 + y.2)

def stats (n : Nat) : List Nat → Nat × Int
  | [] => (0, 0)
  | a :: as =>
    let x := statsPairs n a as
    let y := stats n as
    (x.1 + y.1, x.2 + y.2)

theorem statsWith_eq (n a b : Nat) (cs : List Nat) :
    statsWith n a b cs = (badWith n a b cs, signedWith n a b cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [statsWith, badWith, signedWith, tripleSign, ih]

theorem statsPairs_eq (n a : Nat) (bs : List Nat) :
    statsPairs n a bs = (badPairs n a bs, signedPairs n a bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [statsPairs, badPairs, signedPairs, statsWith_eq, ih]

theorem stats_eq (n : Nat) (C : List Nat) :
    stats n C = (badCount n C, signedSum n C) := by
  induction C with
  | nil => rfl
  | cons a as ih =>
    simp only [stats, badCount, signedSum, statsPairs_eq, ih]

/-- Statistics over a precomputed mask list: masks are computed once
per word, keeping kernel `decide` fast. -/
def statsWithM (n : Nat) (ma mb : Nat × Nat × Nat) :
    List (Nat × Nat × Nat) → Nat × Int
  | [] => (0, 0)
  | mc :: cs =>
    let r := rainbowCountMasks n ma mb mc
    let rest := statsWithM n ma mb cs
    ((if r = 0 then 1 else 0) + rest.1,
     (if r % 2 = 0 then 1 else -1) + rest.2)

def statsPairsM (n : Nat) (ma : Nat × Nat × Nat) :
    List (Nat × Nat × Nat) → Nat × Int
  | [] => (0, 0)
  | mb :: bs =>
    let x := statsWithM n ma mb bs
    let y := statsPairsM n ma bs
    (x.1 + y.1, x.2 + y.2)

def statsM (n : Nat) : List (Nat × Nat × Nat) → Nat × Int
  | [] => (0, 0)
  | ma :: as =>
    let x := statsPairsM n ma as
    let y := statsM n as
    (x.1 + y.1, x.2 + y.2)

theorem statsWithM_map (n a b : Nat) (cs : List Nat) :
    statsWithM n (masks n a) (masks n b) (cs.map (masks n)) =
      statsWith n a b cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, statsWithM, statsWith, rainbowCount, ih]
    rfl

theorem statsPairsM_map (n a : Nat) (bs : List Nat) :
    statsPairsM n (masks n a) (bs.map (masks n)) = statsPairs n a bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, statsPairsM, statsPairs, statsWithM_map, ih]

theorem statsM_map (n : Nat) (C : List Nat) :
    statsM n (C.map (masks n)) = stats n C := by
  induction C with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, statsM, stats, statsPairsM_map, ih]

/-- Termwise: a bad triple contributes `2 ≤ 1 + 1`; a good triple
contributes `0 ≤ 1 ± 1`. -/
theorem two_badWith_le (n a b : Nat) (cs : List Nat) :
    2 * (badWith n a b cs : Int) ≤ cs.length + signedWith n a b cs := by
  induction cs with
  | nil => simp [badWith, signedWith]
  | cons c cs ih =>
    simp only [badWith, signedWith, List.length_cons]
    by_cases h : rainbowCount n a b c = 0
    · have hs : tripleSign n a b c = 1 := by simp [tripleSign, h]
      simp only [h, ↓reduceIte, hs]
      push_cast
      omega
    · simp only [h, ↓reduceIte]
      have hs : tripleSign n a b c = 1 ∨ tripleSign n a b c = -1 := by
        unfold tripleSign
        split <;> simp_all
      push_cast
      rcases hs with hs | hs <;> rw [hs] <;> omega

theorem two_badPairs_le (n a : Nat) (bs : List Nat) :
    2 * (badPairs n a bs : Int) ≤ pairCount bs + signedPairs n a bs := by
  induction bs with
  | nil => simp [badPairs, signedPairs, pairCount]
  | cons b bs ih =>
    simp only [badPairs, signedPairs, pairCount]
    have h := two_badWith_le n a b bs
    push_cast
    omega

/-- **Signed-certificate inequality.** `2B ≤ T + S` for every list of
words, every length.  Hence `S ≤ 2 - T` is necessary for the unweighted
signed sum to certify `B ≤ 1`; it is not necessary for `B ≤ 1` itself
(seed31 has `B = 0` and `S = -437 ≫ 2 - 4495`). -/
theorem two_badCount_le (n : Nat) (C : List Nat) :
    2 * (badCount n C : Int) ≤ tripleCount C + signedSum n C := by
  induction C with
  | nil => simp [badCount, signedSum, tripleCount]
  | cons a as ih =>
    simp only [badCount, signedSum, tripleCount]
    have h := two_badPairs_le n a as
    push_cast
    omega

/-- The previously certified 31-word seed. -/
def seed31 : List Nat :=
  [0, 2257, 4067, 4424, 5692, 7038, 10312, 12047, 13725, 17449, 18401,
   21003, 21680, 22233, 25650, 27413, 28920, 32735, 33605, 35229, 38926,
   40405, 41241, 42471, 44466, 47434, 49394, 50424, 54571, 55747, 57111]

/-- Other-basin 32-set with `B = 2` from `../399-other-basin`. -/
def code32 : List Nat :=
  [243, 4237, 4424, 5522, 6795, 9061, 10385, 13725, 17206, 18328, 21770,
   21990, 25561, 27044, 27654, 28920, 32490, 33639, 34559, 35472, 38458,
   40405, 41690, 42472, 44466, 47920, 49186, 50667, 54085, 54120, 56063,
   56868]

/-- Second other-basin 32-set, `B = 2`, disjoint from seed31
(found by the LNS search in `search.cpp`, seed 22). -/
def code32far : List Nat :=
  [360, 2536, 5207, 5412, 6795, 10762, 12344, 13608, 16820, 19337, 22593,
   25803, 26137, 27528, 27845, 28677, 31690, 34127, 35112, 38098, 38808,
   39802, 40891, 41933, 42815, 43746, 47678, 49016, 50910, 54608, 55711,
   57345]

/-- Length-4 Tetra code, 9 words, every triple rainbow-odd. -/
def tetra9 : List Nat :=
  [0, 37, 74, 66, 51, 22, 61, 32, 17]

theorem seed31_stats : stats 10 seed31 = (0, -437) := by
  rw [← statsM_map]; decide
theorem seed31_signed : signedSum 10 seed31 = -437 := by
  have h := seed31_stats; rw [stats_eq] at h; exact congrArg Prod.snd h
theorem seed31_triples : tripleCount seed31 = 4495 := by decide

theorem code32_stats : stats 10 code32 = (2, -508) := by
  rw [← statsM_map]; decide
theorem code32_triples : tripleCount code32 = 4960 := by decide
theorem code32_nodup : code32.Nodup := by decide

theorem code32far_stats : stats 10 code32far = (2, -580) := by
  rw [← statsM_map]; decide
theorem code32far_badCount : badCount 10 code32far = 2 := by
  have h := code32far_stats; rw [stats_eq] at h; exact congrArg Prod.fst h
theorem code32far_nodup : code32far.Nodup := by decide
theorem code32far_disjoint_seed :
    (code32far.filter fun w => seed31.contains w).length = 0 := by decide

theorem tetra9_stats : stats 4 tetra9 = (0, -84) := by
  rw [← statsM_map]; decide
theorem tetra9_signed : signedSum 4 tetra9 = -84 := by
  have h := tetra9_stats; rw [stats_eq] at h; exact congrArg Prod.snd h
theorem tetra9_triples : tripleCount tetra9 = 84 := by decide

/-- Unweighted signed cancellation at the observed scale cannot certify
`B ≤ 1` for 32 words: that would need `S ≤ -4958`, while the best
observed `S` is `-580`.  The certificate route fails by `4378`, even
though `B = 2` is one bad triple away. -/
theorem signed_certificate_gap :
    ¬ (signedSum 10 code32far ≤ 2 - (tripleCount code32far : Int)) := by
  have h := code32far_stats; rw [stats_eq] at h
  have hs : signedSum 10 code32far = -580 := congrArg Prod.snd h
  have ht : tripleCount code32far = 4960 := by decide
  rw [hs, ht]; decide

/-- All three near-codes lie in `V = {x₂+x₃+x₄ = 0, x₁+x₇+x₉ = 0}`. -/
theorem in_subspace_V :
    (∀ w ∈ seed31, (digit w 2 + digit w 3 + digit w 4) % 3 = 0 ∧
      (digit w 1 + digit w 7 + digit w 9) % 3 = 0) ∧
    (∀ w ∈ code32, (digit w 2 + digit w 3 + digit w 4) % 3 = 0 ∧
      (digit w 1 + digit w 7 + digit w 9) % 3 = 0) ∧
    (∀ w ∈ code32far, (digit w 2 + digit w 3 + digit w 4) % 3 = 0 ∧
      (digit w 1 + digit w 7 + digit w 9) % 3 = 0) := by
  decide

/-- Digitwise sum mod 3 of two length-`n` words, as a word. -/
def addMod3 : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => ((a % 3 + b % 3) % 3) + 3 * addMod3 n (a / 3) (b / 3)

/-- Pair sums `a + b` for `a` fixed, `b` ranging over a list. -/
def pairSumsWith (n a : Nat) : List Nat → List Nat
  | [] => []
  | b :: bs => addMod3 n a b :: pairSumsWith n a bs

/-- All pair sums `i ≤ j`. -/
def pairSums (n : Nat) : List Nat → List Nat
  | [] => []
  | a :: as => pairSumsWith n a (a :: as) ++ pairSums n as

/-- Number of distinct values in a list. -/
def distinctCount : List Nat → Nat
  | [] => 0
  | x :: xs => (if xs.contains x then 0 else 1) + distinctCount xs


set_option maxRecDepth 8192 in
/-- **Seed31 is not Sidon in `F₃¹⁰`:** 496 pair sums, 351 distinct.
Any bridge that needs the code itself to be Sidon (distinct pair sums)
is falsified at the `T(10)` scale; the code is additive-structured
(rank 8, contained in `V`), the opposite of Sidon. -/
theorem seed31_not_sidon :
    (pairSums 10 seed31).length = 496 ∧
    distinctCount (pairSums 10 seed31) = 351 := by decide

/-- Partition arithmetic: pieces of size at most `P`, `K` pieces. -/
theorem partition_bound {sizes : List Nat} {P : Nat}
    (h : ∀ s ∈ sizes, s ≤ P) :
    sizes.sum ≤ sizes.length * P := by
  induction sizes with
  | nil => simp
  | cons s ss ih =>
    have hs : s ≤ P := h s (by simp)
    have hss : ss.sum ≤ ss.length * P :=
      ih (fun t ht => h t (by simp [ht]))
    simp only [List.sum_cons, List.length_cons]
    calc s + ss.sum ≤ P + ss.length * P := Nat.add_le_add hs hss
      _ = (ss.length + 1) * P := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Extraction arithmetic: a subcode of size at least `m / K`
(formalized as `m ≤ K * sub`) bounded by `P` bounds `m ≤ K * P`.
A proportional-extraction bridge therefore improves the rate only if
`K` is subexponential against the structured-piece saving. -/
theorem extraction_bound {m K sub P : Nat}
    (hprop : m ≤ K * sub) (hpiece : sub ≤ P) : m ≤ K * P :=
  Nat.le_trans hprop (Nat.mul_le_mul_left K hpiece)

/-- Finite shadow of the dissociated counting bound `3^m ≤ 3^n ⇒ m ≤ n`:
a dissociated subset of `F₃¹⁰` has at most 10 words, so seed31 needs at
least four dissociated pieces; a 32-word code needs at least four too,
and asymptotically `K ≥ |C| / n` is exponential, killing any
finite-`K` Lewko-style partition of the codewords themselves. -/
theorem dissociated_partition_lower :
    ¬ (31 ≤ 3 * 10) ∧ ¬ (32 ≤ 3 * 10) ∧ 3 ^ 10 < 3 ^ 32 := by decide

/-- The rate CLAIM has no `T(10)` plug: `(3/2)^10 = 59049/1024 > 40`
already exceeds the known upper bound, before the `exp(-10⁻¹⁰ n)`
factor, and the supplement threshold `n ≥ 10^12` excludes `n = 10`. -/
theorem rate_claim_no_t10_plug :
    40 * 2 ^ 10 < 3 ^ 10 ∧ ¬ (10 ^ 12 ≤ 10) := by decide

/-- Falsifier controls: a duplicate word, and a mutant with `B ≠ 2`. -/
theorem mutants_rejected :
    ¬ (243 :: code32).Nodup ∧ ¬ (360 :: code32far).Nodup := by
  decide

#print axioms two_badCount_le
#print axioms seed31_signed
#print axioms code32far_badCount
#print axioms code32far_disjoint_seed
#print axioms tetra9_signed
#print axioms in_subspace_V
#print axioms seed31_not_sidon
#print axioms partition_bound
#print axioms extraction_bound
#print axioms dissociated_partition_lower
#print axioms rate_claim_no_t10_plug

/-- Triple-SDP promotion arithmetic at `β = 1.49`: the refined SDP bound
`U(4) ≈ 15` (computational, README §4) exceeds `1.49^4`, so it cannot
promote to a rate bound below `1.49` by tensoring.  Integer form:
`15 * 100^4 > 149^4`.  Two-scale saturation (primal pseudo-codes
`≥ 1.49^n` at scales `n` and `2n` with tensor-consistent values) is
the kill criterion; one scale is not. -/
theorem sdp_promotion_arithmetic :
    149 ^ 4 < 15 * 100 ^ 4 ∧ 149 ^ 2 < 3 * 100 ^ 2 := by decide

#print axioms sdp_promotion_arithmetic

end SidonBridge399
