/-
Lane F core (core-only Lean 4.36, no imports).

Two open problems, neither solved here:
* Erdős 273 main (p ≥ 5): parity-split structure of a hypothetical
  covering, pool restrictions, allocation/overlap budgets.
* Erdős 460 pointwise: cumulative-deficit dichotomy (bounded deficit
  vs same-endpoint unbounded family criterion) and rough forcing.

All statements are exact; hypotheses are named, never assumed away.
-/

namespace LaneF

/-- Elementary primality (core-only; no Mathlib). -/
def Prime' (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Congruence of naturals, as an integer equation. -/
def Cong (m x r : Nat) : Prop :=
  ∃ s : Int, (x : Int) = (r : Int) + (m : Int) * s

/-- A finite list of residue classes `(residue, modulus)` covers `ℕ`. -/
def Covers (L : List (Nat × Nat)) : Prop :=
  ∀ x : Nat, ∃ rm ∈ L, Cong rm.2 x rm.1

/-! ## Erdős 273: pool restrictions

Halved moduli are `q = (p-1)/2`, i.e. `2q+1` is prime.  For every
`1 < r < 2q+1`, `r ∤ 2q+1`; in particular `q ≢ 1 (mod 3)` for
`q > 1` (the exception `q = 1` is exactly `p = 3`, the modulus-2
class of the `p ≥ 3` variant) and `q ≢ 2 (mod 5)` for `q > 2`
(the exception `q = 2` is `p = 5`). -/

theorem not_dvd_two_mul_add_one {q r : Nat} (hr : 1 < r)
    (hlt : r < 2 * q + 1) (hp : Prime' (2 * q + 1)) :
    ¬ r ∣ 2 * q + 1 := by
  intro hdvd
  rcases hp.2 r hdvd with h | h <;> omega

theorem pool_mod_three {q : Nat} (hq : 1 < q)
    (hp : Prime' (2 * q + 1)) : q % 3 ≠ 1 := by
  intro hmod
  apply not_dvd_two_mul_add_one (r := 3) (by omega) (by omega) hp
  omega

theorem pool_mod_five {q : Nat} (hq : 2 < q)
    (hp : Prime' (2 * q + 1)) : q % 5 ≠ 2 := by
  intro hmod
  apply not_dvd_two_mul_add_one (r := 5) (by omega) (by omega) hp
  omega

/-- Boundary falsifiers: the two exceptions are real.  `q = 1`
(`p = 3`, modulus `2`) has `q % 3 = 1`; `q = 2` (`p = 5`) has
`q % 5 = 2`.  Dropping the size hypotheses above is false. -/
theorem pool_exceptions : (1 : Nat) % 3 = 1 ∧ (2 : Nat) % 5 = 2 := by
  decide

/-! ## Erdős 273: parity split

Every modulus `p - 1` with `p ≥ 5` is even.  A covering by even
moduli splits into two coverings by the halved moduli, one per
parity of the residue; the halved residue is `r / 2`.  Conversely,
two halved coverings reassemble into an even-modulus covering.
If the original moduli are distinct, the two halved systems use
disjoint modulus sets, so at most one side can use `q = 2`
(`p = 5`); the other side is a distinct-modulus covering with all
`q ≥ 3` and `2q + 1` prime.  That side is the whole problem. -/

theorem parity_side {L : List (Nat × Nat)} (hcov : Covers L)
    (heven : ∀ rm ∈ L, ∃ q, rm.2 = 2 * q)
    (eps : Nat) (heps : eps < 2) (t : Nat) :
    ∃ rm ∈ L, rm.1 % 2 = eps ∧ Cong (rm.2 / 2) t (rm.1 / 2) := by
  obtain ⟨rm, hmem, s, hs⟩ := hcov (2 * t + eps)
  obtain ⟨q, hq⟩ := heven rm hmem
  have hcast : ((2 * q : Nat) : Int) = 2 * (q : Int) := by simp
  have hx : ((2 * t + eps : Nat) : Int) = 2 * (t : Int) + (eps : Int) := by
    simp
  rw [hq, hcast, Int.mul_assoc] at hs
  rw [hx] at hs
  have hpar : rm.1 % 2 = eps := by omega
  refine ⟨rm, hmem, hpar, s, ?_⟩
  have hdiv : rm.2 / 2 = q := by omega
  rw [hdiv]
  omega

/-- Converse, pointwise: if both halved sides cover (side `eps`
covers every `t` by a class `(r, q)` lifted to `(2r + eps, 2q)`),
then the lifted classes cover every `x`.  Together with
`parity_side` this is the exact equivalence; disjointness of the
two `q`-sets is the only extra condition for distinctness. -/
theorem parity_reassemble
    {A : Nat → List (Nat × Nat)}
    (hside : ∀ eps, eps < 2 → ∀ t, ∃ rq ∈ A eps, Cong rq.2 t rq.1)
    (x : Nat) :
    ∃ eps, eps < 2 ∧ ∃ rq ∈ A eps, Cong (2 * rq.2) x (2 * rq.1 + eps) := by
  obtain ⟨rq, hmem, s, hs⟩ := hside (x % 2) (Nat.mod_lt x (by omega)) (x / 2)
  refine ⟨x % 2, Nat.mod_lt x (by omega), rq, hmem, s, ?_⟩
  have hx : x = 2 * (x / 2) + x % 2 := by omega
  have hcast : ((2 * rq.2 : Nat) : Int) = 2 * (rq.2 : Int) := by simp
  rw [hcast, Int.mul_assoc]
  have h2 : ((2 * rq.1 + x % 2 : Nat) : Int) =
      2 * (rq.1 : Int) + ((x % 2 : Nat) : Int) := by simp
  rw [h2]
  have hxI : (x : Int) = 2 * ((x / 2 : Nat) : Int) + ((x % 2 : Nat) : Int) := by
    have h := congrArg (fun n : Nat => (n : Int)) hx
    rw [Int.natCast_add, Int.natCast_mul] at h
    exact h
  rw [hxI, hs]
  omega

/-- Distinctness transfer: if the original moduli are pairwise
distinct, no halved modulus can appear on both sides.  Stated for
two classes: equal halved moduli with the same residue parity
force equal original moduli; with opposite parity they are the
`q = 2`-style collision that distinctness forbids across sides. -/
theorem halved_collision {L : List (Nat × Nat)} {rm₁ rm₂ : Nat × Nat} {q : Nat}
    (hdistinct : ∀ a ∈ L, ∀ b ∈ L, a.2 = b.2 → a = b)
    (h₁ : rm₁ ∈ L) (h₂ : rm₂ ∈ L)
    (hm₁ : rm₁.2 = 2 * q) (hm₂ : rm₂.2 = 2 * q)
    (hpar : rm₁.1 % 2 ≠ rm₂.1 % 2) : False := by
  have hEq : rm₁ = rm₂ := hdistinct rm₁ h₁ rm₂ h₂ (by rw [hm₁, hm₂])
  apply hpar
  rw [hEq]

/-! ## Erdős 273: allocation and overlap budgets (scaled integers)

Scale densities by a common period `L`: class `q ∣ L` has weight
`L / q`.  A covering side has weight `> L` (Mirsky–Newman
strictness is the written input; `≥ L` is counting).  Hence a
two-sided covering needs total pool weight `> 2L`, and the excess
`weight - L` is exactly the overlap budget: the sum over points
of `(coverage count - 1)`.  In particular the number of points
covered at least twice is at most the excess. -/

theorem allocation_budget {L wA wB : Nat}
    (hA : L < wA) (hB : L < wB) : 2 * L < wA + wB := by omega

theorem allocation_impossible {L wA wB wTot : Nat}
    (hpart : wA + wB ≤ wTot) (htot : wTot ≤ 2 * L) :
    ¬ (L < wA ∧ L < wB) := by omega

/-- Overlap budget: for coverage counts `cs` over one period,
`∑ (c - 1) = ∑ c - length`, and the number of points with
`c ≥ 2` is at most `∑ (c - 1)` when every `c ≥ 1`. -/
theorem overlap_budget (cs : List Nat) (hpos : ∀ c ∈ cs, 1 ≤ c) :
    (cs.filter (fun c => 2 ≤ c)).length ≤ (cs.map (fun c => c - 1)).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc : 1 ≤ c := hpos c (by simp)
    have ih' := ih (fun d hd => hpos d (by simp [hd]))
    by_cases h2 : 2 ≤ c
    · have hf : (List.filter (fun c => 2 ≤ c) (c :: cs)).length =
          (cs.filter (fun c => 2 ≤ c)).length + 1 := by
        simp [h2]
      rw [hf]
      simp only [List.map_cons, List.sum_cons]
      omega
    · have hf : (List.filter (fun c => 2 ≤ c) (c :: cs)).length =
          (cs.filter (fun c => 2 ≤ c)).length := by
        simp [h2]
      rw [hf]
      simp only [List.map_cons, List.sum_cons]
      omega

theorem overlap_identity (cs : List Nat) (hpos : ∀ c ∈ cs, 1 ≤ c) :
    (cs.map (fun c => c - 1)).sum + cs.length = cs.sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc : 1 ≤ c := hpos c (by simp)
    have ih' := ih (fun d hd => hpos d (by simp [hd]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-! ## Erdős 460: cumulative-deficit dichotomy

Scaled-integer form.  Per dyadic block: target `t`, gain `s`,
penalty `pen`, deficit `d = max (t - s - pen) 0`.  The telescope
`t ≤ d + s + pen` summed over blocks gives both directions:
bounded total deficit forces gain to track the harmonic target,
and a same-endpoint family whose gain + penalty falls short of
the target by an unbounded margin has unbounded deficit for
every fixed shape.  Neither side is proved for the actual
greedy gains; that is the flip. -/

def posPart (x : Int) : Int := if 0 ≤ x then x else 0

theorem posPart_nonneg (x : Int) : 0 ≤ posPart x := by
  unfold posPart; split <;> omega

theorem le_posPart_add (t s pen : Int) :
    t ≤ posPart (t - s - pen) + s + pen := by
  unfold posPart; split <;> omega

theorem posPart_mono {x y : Int} (h : x ≤ y) :
    posPart x ≤ posPart y := by
  unfold posPart; split <;> split <;> omega

/-- Summed telescope over a list of blocks `(t, s, pen)`. -/
theorem deficit_telescope (blocks : List (Int × Int × Int)) :
    (blocks.map (fun b => b.1)).sum ≤
      (blocks.map (fun b => posPart (b.1 - b.2.1 - b.2.2))).sum +
      (blocks.map (fun b => b.2.1)).sum +
      (blocks.map (fun b => b.2.2)).sum := by
  induction blocks with
  | nil => simp
  | cons b blocks ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := le_posPart_add b.1 b.2.1 b.2.2
    omega

/-- Same-endpoint unbounded-family criterion: if at stage `j`
the (same-endpoint) target exceeds gain + penalty by at least
`j`, then the total deficit at stage `j` is at least `j`.
So `E_{c,C}` unbounded for every `c, C` follows from a family
with `gain + penalty ≤ target - j`; conversely bounded deficit
plus the telescope forces `gain ≥ target - O(1)`.  The two
outcomes are separated exactly by whether greedy gain tracks
the harmonic target at the same endpoint `n`. -/
theorem unbounded_of_shortfall
    (T G P D : Nat → Int)
    (htele : ∀ j, T j ≤ D j + G j + P j)
    (hshort : ∀ j, G j + P j + (j : Int) ≤ T j)
    (j : Nat) : (j : Int) ≤ D j := by
  have h1 := htele j
  have h2 := hshort j
  omega

theorem gain_of_bounded_deficit
    (T G P D B : Int) (htele : T ≤ D + G + P) (hD : D ≤ B) :
    T - B - P ≤ G := by omega

/-! ## Erdős 460: rough forcing / blocker localisation

If a prime `p` divides both offsets `n - a` and `n - a'` with
`a' ≤ a ≤ n`, then `p ∣ a - a'`, so `p ≤ a - a'` unless
`a = a'`.  Hence an offset with no prime divisor `≤ a`
(rough) can never be blocked by an earlier term or by the
anchor: rough offsets are forced into the greedy sequence.
Blockers in block `a ∈ [2^k, 2^{k+1})` satisfy `p < a < 2^{k+1}`
(via an earlier term `a' ≥ 1`) — reuse charges at block `k`
involve only owners `p < 2^{k+1}`. -/

theorem blocker_dvd_diff {n a a' p : Nat}
    (ha' : a' ≤ a) (ha : a ≤ n)
    (h1 : p ∣ n - a) (h2 : p ∣ n - a') : p ∣ a - a' := by
  have hdecomp : n - a' = (n - a) + (a - a') := by omega
  rw [hdecomp] at h2
  exact (Nat.dvd_add_iff_right h1).mpr h2

theorem blocker_le_diff {n a a' p : Nat}
    (ha' : a' < a) (ha : a ≤ n)
    (h1 : p ∣ n - a) (h2 : p ∣ n - a') : p ≤ a - a' :=
  Nat.le_of_dvd (by omega) (blocker_dvd_diff (by omega) ha h1 h2)

theorem rough_unblocked {n a a' p : Nat}
    (ha' : a' < a) (ha : a ≤ n)
    (hrough : a < p) (h1 : p ∣ n - a) : ¬ p ∣ n - a' := by
  intro h2
  have := blocker_le_diff ha' ha h1 h2
  omega

/-- Boundary falsifier: `p = a` via the anchor `a' = 0` can block
(`n = 6, a = 3, p = 3`: `3 ∣ 6 - 3` and `3 ∣ 6 - 0`), while
`p = a` via an earlier term `a' ≥ 1` cannot, since then
`p ≤ a - a' < a`.  The anchor/earlier distinction is sharp. -/
theorem anchor_boundary : (3 : Nat) ∣ 6 - 3 ∧ (3 : Nat) ∣ 6 - 0 := by
  decide

theorem earlier_boundary {n a a' p : Nat}
    (ha' : 1 ≤ a') (hlt : a' < a) (ha : a ≤ n) (hp : p = a)
    (h1 : p ∣ n - a) : ¬ p ∣ n - a' := by
  intro h2
  have hle := blocker_le_diff hlt ha h1 h2
  omega

end LaneF

-- Axiom audit (printed by the checker; standard axioms only).
#print axioms LaneF.pool_mod_three
#print axioms LaneF.parity_side
#print axioms LaneF.parity_reassemble
#print axioms LaneF.overlap_budget
#print axioms LaneF.deficit_telescope
#print axioms LaneF.unbounded_of_shortfall
#print axioms LaneF.rough_unblocked
