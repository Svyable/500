/-!
# Entropy-flag rank-loss spine (interface core)

Harvested mechanism, donor credit: Hoonseok Yoon,
`hoonseokyoon/erdos-hooley-delta` pin
`bede9e4a24888f9be8faa1dbd2a95299c33bcd53`, Apache-2.0,
`Rigidity/Separation.lean` + `Rigidity/Entropy.lean`.
External registered result; not ours, not independently replayed here.
This file does **not** import or reprove Yoon's theorem.  It extracts
the reusable interface shape only, in scaled-integer form
(stage quantities multiplied by a common denominator `D`, exactly
as in our matching/Kleitman dual certificates):

* a flag of stages, each with a nonnegative stage length;
* at every stage a subflag test loses `rankCost` dimensions and gains
  `cosetEntropy`;
* weak entropy is the weighted surplus
  `∑ stageLength * (cosetEntropy - rankCost) ≥ 0`;
* the quotient-chain argument telescopes: entropy paid at missing
  pivots is bounded by the drop of a potential, because conditioning
  on a refinement cannot increase the relevant conditional entropy
  (Yoon `entropyConditioning` / `quotientChain`, abstracted here as
  the hypothesis `gain i ≤ f i - f (i+1)`).

Clone target (plan, never status): matching / Kleitman packet spines,
where stages are layers or packets, a subflag test is a
compression/shifted subfamily, rank cost is codimension/omission rank,
and coset entropy is log-multiplicity of the packet fibres.  Weak
entropy there is exactly dual-feasibility surplus.  The falsifier is
a single stage/test with negative surplus that no later stage repays.
-/

namespace HooleyEntropyFlag

/-- Weighted sum of a stage quantity over explicit stage lengths. -/
def weighted : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | l :: ls, x :: xs => l * x + weighted ls xs

/-- Entropy surplus of a flag against one subflag test:
`∑ stageLength * (cosetEntropy - rankCost)`, Yoon's `entropySurplus`
with the three stage lists made explicit. -/
def surplus (lengths entropies costs : List Int) : Int :=
  weighted lengths (List.zipWith (· - ·) entropies costs)

/-- Stagewise payment implies weak entropy: if every stage length is
nonnegative and every stage's coset entropy pays its rank cost, the
weighted surplus is nonnegative. -/
theorem surplus_nonneg_of_stagewise :
    ∀ (lengths entropies costs : List Int),
      (∀ l ∈ lengths, 0 ≤ l) →
      (∀ p ∈ List.zip entropies costs, p.2 ≤ p.1) →
      lengths.length = entropies.length →
      entropies.length = costs.length →
      0 ≤ surplus lengths entropies costs := by
  intro lengths
  induction lengths with
  | nil =>
      intro entropies costs _ _ h1 h2
      simp [surplus, weighted]
  | cons l ls ih =>
      intro entropies costs hl hpay h1 h2
      cases entropies with
      | nil => simp at h1
      | cons e es =>
          cases costs with
          | nil => simp at h2
          | cons c cs =>
              have hl0 : 0 ≤ l := hl l (by simp)
              have hls : ∀ x ∈ ls, 0 ≤ x :=
                fun x hx => hl x (List.mem_cons_of_mem l hx)
              have hpay0 : c ≤ e := hpay (e, c) (by simp)
              have hpay' : ∀ p ∈ List.zip es cs, p.2 ≤ p.1 := by
                intro p hp
                exact hpay p (List.mem_cons_of_mem _ hp)
              have h1' : ls.length = es.length := by
                simpa using h1
              have h2' : es.length = cs.length := by
                simpa using h2
              have htail := ih es cs hls hpay' h1' h2'
              have hhead : 0 ≤ l * (e - c) :=
                Int.mul_nonneg hl0 (by omega)
              simp only [surplus, List.zipWith_cons_cons, weighted] at htail ⊢
              exact by omega

/-- Weighted surplus splits as weighted entropy minus weighted cost. -/
theorem weighted_sub (lengths entropies costs : List Int)
    (h1 : lengths.length = entropies.length)
    (h2 : entropies.length = costs.length) :
    weighted lengths (List.zipWith (· - ·) entropies costs)
      = weighted lengths entropies - weighted lengths costs := by
  induction lengths generalizing entropies costs with
  | nil =>
      cases entropies with
      | nil =>
          cases costs with
          | nil => simp [weighted]
          | cons c cs => simp at h2
      | cons e es => simp at h1
  | cons l ls ih =>
      cases entropies with
      | nil => simp at h1
      | cons e es =>
          cases costs with
          | nil => simp at h2
          | cons c cs =>
              have h1' : ls.length = es.length := by simpa using h1
              have h2' : es.length = cs.length := by simpa using h2
              simp only [List.zipWith_cons_cons, weighted]
              rw [ih es cs h1' h2']
              have : l * (e - c) = l * e - l * c := by
                rw [Int.mul_sub]
              omega

/-- Weak entropy, unfolded: weighted rank cost is paid by weighted
coset entropy.  This is the exact inequality a matching/Kleitman
dual certificate must supply stage by stage in aggregate. -/
theorem weighted_cost_le_entropy_of_surplus_nonneg
    (lengths entropies costs : List Int)
    (h : 0 ≤ surplus lengths entropies costs)
    (h1 : lengths.length = entropies.length)
    (h2 : entropies.length = costs.length) :
    weighted lengths costs ≤ weighted lengths entropies := by
  unfold surplus at h
  rw [weighted_sub lengths entropies costs h1 h2] at h
  omega

/-- Sum of the first `n` stage gains. -/
def gainSum (gain : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => gainSum gain n + gain n

/-- Quotient-chain telescope, Yoon `quotientChain` abstracted:
if the entropy paid at every stage is at most the drop of a
potential `f` (the conditional-entropy monotonicity step), then the
total paid over `n` stages is at most `f 0 - f n`.  In Yoon's flag
`f i = partitionEntropy (joint Q (A i)) - partitionEntropy (A i)`,
`f 0 = partitionEntropy Q`, `f n = 0`, so missing-pivot entropy is
bounded by the initial partition entropy. -/
theorem gainSum_le_potential_drop
    (gain f : Nat → Int) (n : Nat)
    (h : ∀ i, i < n → gain i ≤ f i - f (i + 1)) :
    gainSum gain n ≤ f 0 - f n := by
  induction n with
  | zero => simp only [gainSum]; omega
  | succ n ih =>
      have ih' := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have hn := h n (Nat.lt_succ_self n)
      simp only [gainSum]
      have : gainSum gain n + gain n ≤ (f 0 - f n) + (f n - f (n + 1)) :=
        by omega
      have heq : (f 0 - f n) + (f n - f (n + 1)) = f 0 - f (n + 1) := by omega
      rw [heq] at this
      exact this

/-- Falsifier control: a single unpaid stage makes surplus negative.
Rank loss that entropy does not pay cannot be hidden by notation. -/
theorem surplus_single_unpaid (l e c : Int) (hl : 0 < l) (h : e < c) :
    surplus [l] [e] [c] < 0 := by
  simp only [surplus, List.zipWith_cons_cons, List.zipWith_nil_right, weighted]
  have : l * (e - c) < 0 :=
    Int.mul_neg_of_pos_of_neg hl (by omega)
  omega

/-- Boundary control: exact payment gives surplus zero. -/
theorem surplus_single_exact (l e : Int) :
    surplus [l] [e] [e] = 0 := by
  simp only [surplus, List.zipWith_cons_cons, List.zipWith_nil_right, weighted]; omega

#print axioms surplus_nonneg_of_stagewise
#print axioms weighted_cost_le_entropy_of_surplus_nonneg
#print axioms gainSum_le_potential_drop
#print axioms surplus_single_unpaid
#print axioms surplus_single_exact

end HooleyEntropyFlag
