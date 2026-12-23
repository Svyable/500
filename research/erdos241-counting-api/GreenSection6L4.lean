import GreenLemma16

/-!
# Erdős #241 — Green (2001) §6, step L4: the `Σ R(d)²` identity

Classical formalisation (Green, *The number of squares and B_h[g] sets*,
Acta Arith. 100 (2001), §6 interval assembly). No priority claim, and
no `(7/2)^(1/3)` bound is claimed here: the remaining wall is the
named `GreenB3IntervalAssembly` implication (Theorem 12, PR #398,
plus the interval/parameter assembly). This file lands the exact
counting identity that lets Lemma 16 be consumed in §6.

Notation (ordered counts, matching `GreenLemma16.lean`):

* `R d = tripleCount A d = #{a + b - c = d}` — Green's `A ∗ A ∗ A`;
* `K h = diffCount A h = #{p - q = h}` — Green's `A ∗ A`;
* `quadCount A h = #{a + b - c - d = h}` — Green's `A ∗ A ∗ A ∗ A`.

**L4 identity** (`sum_tripleCount_sq_eq_sum_diffCount_mul_quadCount`):
for *every* finite `A ⊆ ℤ` (no `B₃` hypothesis is needed),

  `Σ_d R(d)² = Σ_h K(h) · quadCount(h)`.

Both sides count equal triples after a variable permutation:
the left side counts `a + b - c = a' + b' - c'`, i.e.
`a + b + c' = a' + b' + c`; the right side counts
`p - q = a₁ + b₁ - c₁ - d₁`, i.e. `p + c₁ + d₁ = q + a₁ + b₁`.
The explicit bijection is
`((a,b,c),(a',b',c')) ↦ ((a,a'),(b',c,b,c'))` with inverse
`((p,q),(a₁,b₁,c₁,d₁)) ↦ ((p,c₁,b₁),(q,a₁,d₁))`.

Checker-first: `check_green_section6_l4.py` verifies the identity on
all 128 subsets of `{-2,…,4}` (45 of them `B₃`), the bijection itself,
boundary cases (empty, singleton, `{0,1}` with value `20`), translation
invariance, and rejects 7 nearby wrong identities (shifted, truncated,
unsquared, coefficient-2, …). Note `Σ_s #{a+b+c=s}²` is *not* a
falsifier: it also counts equal triples, hence equals the left side.

Corollary for `B₃` sets, consuming Lemma 16
(`quadCount A h ≤ 2|A| (1 + K h)`):

  `Σ_d R(d)² ≤ 2|A| · Σ_h K(h) (1 + K(h)) ≤ 2|A| (|A|² + 2|A| (1+|A|))`.

What this does *not* do: it gives no lower bound for `Σ_d R(d)²`.
Green's §6 lower bound comes from the auxiliary interval of length
`u` together with Theorem 12 and the parameter choice `u, v, X`;
that assembly (`GreenB3IntervalAssembly`) remains the exact wall.
-/

open Finset

namespace GreenB3

/-- §6 notation `R(d) = #{a + b - c = d}` (Green's `A ∗ A ∗ A`). -/
def section6R (A : Finset ℤ) (d : ℤ) : ℕ := tripleCount A d

/-- §6 notation `K(h) = #{p - q = h}` (Green's `A ∗ A`). -/
def section6K (A : Finset ℤ) (h : ℤ) : ℕ := diffCount A h

/-- General fibre-square identity, any carrier:
`Σ_y #{p : f p = y}² = #{(p,q) : f p = f q}`.
(Generalises `sum_sq_fiber`, which is stated for `ℤ × ℤ`.) -/
theorem sum_sq_fiber_general {α : Type*} (S : Finset α) (f : α → ℤ) :
    (∑ y ∈ S.image f, ((S.filter fun p => f p = y).card) ^ 2)
      = ((S ×ˢ S).filter fun pq => f pq.1 = f pq.2).card := by
  classical
  have hmaps : Set.MapsTo (fun pq : α × α => f pq.1)
      ↑((S ×ˢ S).filter (fun pq => f pq.1 = f pq.2)) ↑(S.image f) := by
    intro pq hpq
    simp only [mem_coe, mem_filter, mem_product] at hpq
    exact mem_image_of_mem f hpq.1.1
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun y _ => ?_
  have hsq : ((S.filter fun p => f p = y).card) ^ 2
      = ((S.filter fun p => f p = y) ×ˢ (S.filter fun p => f p = y)).card := by
    rw [card_product]; ring
  rw [hsq]
  refine card_nbij' id id ?_ ?_ ?_ ?_
  · intro pq hpq
    simp only [mem_coe, mem_filter, mem_product, id_eq] at hpq ⊢
    obtain ⟨⟨hp, hy'⟩, ⟨hq, hy''⟩⟩ := hpq
    exact ⟨⟨⟨hp, hq⟩, by omega⟩, hy'⟩
  · intro pq hpq
    simp only [mem_coe, mem_filter, mem_product, id_eq] at hpq ⊢
    obtain ⟨⟨⟨hp, hq⟩, heq⟩, hy'⟩ := hpq
    exact ⟨⟨hp, hy'⟩, ⟨hq, by omega⟩⟩
  · intro pq _
    rfl
  · intro pq _
    rfl

/-- **Green §6, step L4.** For every finite `A ⊆ ℤ` (no `B₃` needed),

`Σ_d R(d)² = Σ_h K(h) · quadCount(h)`,

with `R = tripleCount`, `K = diffCount`, sums over the attained
values. Proof: both sides count equal triples; see the file header
for the explicit bijection. -/
theorem sum_tripleCount_sq_eq_sum_diffCount_mul_quadCount (A : Finset ℤ) :
    (∑ d ∈ (A ×ˢ A ×ˢ A).image (fun p => p.1 + p.2.1 - p.2.2),
        (tripleCount A d) ^ 2)
      = ∑ h ∈ (A ×ˢ A).image (fun p => p.1 - p.2),
          diffCount A h * quadCount A h := by
  classical
  -- Left side: pairs of triples with equal `a + b - c` value.
  have hL : (∑ d ∈ (A ×ˢ A ×ˢ A).image (fun p => p.1 + p.2.1 - p.2.2),
        (tripleCount A d) ^ 2)
      = (((A ×ˢ A ×ˢ A) ×ˢ (A ×ˢ A ×ˢ A)).filter
          fun pq => pq.1.1 + pq.1.2.1 - pq.1.2.2
            = pq.2.1 + pq.2.2.1 - pq.2.2.2).card := by
    unfold tripleCount
    exact sum_sq_fiber_general _ _
  -- Right side: pairs `((p,q), (a₁,b₁,c₁,d₁))` with
  -- `p - q = a₁ + b₁ - c₁ - d₁`, fibred over `h = p - q`.
  set T := ((A ×ˢ A) ×ˢ (A ×ˢ A ×ˢ A ×ˢ A)).filter
    (fun pq => pq.1.1 - pq.1.2
      = pq.2.1 + pq.2.2.1 - pq.2.2.2.1 - pq.2.2.2.2) with hT
  have hR : (∑ h ∈ (A ×ˢ A).image (fun p => p.1 - p.2),
        diffCount A h * quadCount A h) = T.card := by
    have hmaps : Set.MapsTo (fun pq : (ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) =>
        pq.1.1 - pq.1.2) ↑T ↑((A ×ˢ A).image (fun p => p.1 - p.2)) := by
      intro pq hpq
      rw [hT] at hpq
      have hpq1 : pq.1 ∈ A ×ˢ A :=
        (mem_product.mp (mem_filter.mp hpq).1).1
      exact mem_image_of_mem _ hpq1
    rw [card_eq_sum_card_fiberwise hmaps]
    refine sum_congr rfl fun h _ => ?_
    -- The fibre over `h` is the product of the two fibres.
    have hfiber : (T.filter fun pq => pq.1.1 - pq.1.2 = h).card
        = diffCount A h * quadCount A h := by
      unfold diffCount quadCount
      rw [← card_product]
      refine card_nbij' id id ?_ ?_ ?_ ?_
      · intro pq hpq
        rw [hT] at hpq
        simp only [mem_coe, mem_filter, mem_product, id_eq] at hpq ⊢
        obtain ⟨⟨⟨hpq1, hpq2⟩, heq⟩, hh⟩ := hpq
        exact ⟨⟨hpq1, hh⟩, hpq2, by omega⟩
      · intro pq hpq
        rw [hT]
        simp only [mem_coe, mem_filter, mem_product, id_eq] at hpq ⊢
        obtain ⟨⟨hpq1, hh⟩, hpq2, hq⟩ := hpq
        exact ⟨⟨⟨hpq1, hpq2⟩, by omega⟩, hh⟩
      · intro pq _
        rfl
      · intro pq _
        rfl
    exact hfiber.symm
  rw [hL, hR, hT]
  -- The equal-triples bijection
  -- `((a,b,c),(a',b',c')) ↦ ((a,a'),(b',c,b,c'))`.
  refine card_nbij'
    (fun pq => ((pq.1.1, pq.2.1), (pq.2.2.1, pq.1.2.2, pq.1.2.1, pq.2.2.2)))
    (fun pq => ((pq.1.1, pq.2.2.2.1, pq.2.2.1), (pq.1.2, pq.2.1, pq.2.2.2.2)))
    ?_ ?_ ?_ ?_
  · intro pq hpq
    simp only [mem_coe, mem_filter, mem_product] at hpq ⊢
    obtain ⟨⟨⟨ha, hb, hc⟩, ⟨ha', hb', hc'⟩⟩, heq⟩ := hpq
    exact ⟨⟨⟨ha, ha'⟩, hb', hc, hb, hc'⟩, by omega⟩
  · intro pq hpq
    simp only [mem_coe, mem_filter, mem_product] at hpq ⊢
    obtain ⟨⟨⟨hp, hq⟩, ha₁, hb₁, hc₁, hd₁⟩, heq⟩ := hpq
    exact ⟨⟨⟨hp, hc₁, hb₁⟩, ⟨hq, ha₁, hd₁⟩⟩, by omega⟩
  · intro pq _
    obtain ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ := pq
    rfl
  · intro pq _
    obtain ⟨⟨p, q⟩, ⟨a₁, b₁, c₁, d₁⟩⟩ := pq
    rfl

/-- L4 in the §6 `R`/`K` notation of the file header. -/
theorem section6_l4 (A : Finset ℤ) :
    (∑ d ∈ (A ×ˢ A ×ˢ A).image (fun p => p.1 + p.2.1 - p.2.2),
        (section6R A d) ^ 2)
      = ∑ h ∈ (A ×ˢ A).image (fun p => p.1 - p.2),
          section6K A h * quadCount A h :=
  sum_tripleCount_sq_eq_sum_diffCount_mul_quadCount A

/-- `Σ_h K(h) = |A|²`: every ordered pair has exactly one difference. -/
theorem sum_diffCount (A : Finset ℤ) :
    (∑ h ∈ (A ×ˢ A).image (fun p => p.1 - p.2), diffCount A h)
      = A.card ^ 2 := by
  classical
  have hmaps : Set.MapsTo (fun p : ℤ × ℤ => p.1 - p.2)
      ↑(A ×ˢ A) ↑((A ×ˢ A).image (fun p => p.1 - p.2)) :=
    fun p hp => mem_image_of_mem _ hp
  have h := card_eq_sum_card_fiberwise hmaps
  rw [card_product] at h
  unfold diffCount
  rw [← h]
  ring

/-- `K(0) = |A|` for `A ⊆ ℤ`: only diagonal pairs contribute. -/
theorem diffCount_zero_int (A : Finset ℤ) : diffCount A 0 = A.card := by
  classical
  unfold diffCount
  refine card_nbij' (fun p => p.1) (fun a => (a, a)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product] at hp
    exact hp.1.1
  · intro a ha
    simp only [mem_coe, mem_filter, mem_product]
    exact ⟨⟨ha, ha⟩, by ring⟩
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product] at hp
    obtain ⟨⟨-, -⟩, heq⟩ := hp
    obtain ⟨p₁, p₂⟩ := p
    simp only at heq ⊢
    have hp₂ : p₂ = p₁ := by omega
    subst hp₂
    rfl
  · intro a _
    rfl

/-- L4 + Lemma 16: for a `B₃` set, `Σ_d R(d)²` is at most
`2|A| · Σ_h K(h) (1 + K(h))`. This is the upper jaw §6 feeds the
interval lower bound into; the lower bound itself is the wall. -/
theorem sum_tripleCount_sq_le_of_isB3 {A : Finset ℤ} (hA : IsB3 A) :
    (∑ d ∈ (A ×ˢ A ×ˢ A).image (fun p => p.1 + p.2.1 - p.2.2),
        (tripleCount A d) ^ 2)
      ≤ 2 * A.card * ∑ h ∈ (A ×ˢ A).image (fun p => p.1 - p.2),
          diffCount A h * (1 + diffCount A h) := by
  rw [sum_tripleCount_sq_eq_sum_diffCount_mul_quadCount, Finset.mul_sum]
  refine sum_le_sum fun h _ => ?_
  have h16 := green_lemma16 hA h
  calc diffCount A h * quadCount A h
      ≤ diffCount A h * (2 * A.card * (1 + diffCount A h)) :=
        Nat.mul_le_mul_left _ h16
    _ = 2 * A.card * (diffCount A h * (1 + diffCount A h)) := by ring

/-- Closed form: for a `B₃` set,
`Σ_d R(d)² ≤ 2|A| (|A|² + 2|A| (1 + |A|))`,
using `Σ K = |A|²` and `Σ K² = energy = quadCount A 0 ≤ 2|A| (1+|A|)`. -/
theorem sum_tripleCount_sq_le_closed_of_isB3 {A : Finset ℤ} (hA : IsB3 A) :
    (∑ d ∈ (A ×ˢ A ×ˢ A).image (fun p => p.1 + p.2.1 - p.2.2),
        (tripleCount A d) ^ 2)
      ≤ 2 * A.card * (A.card ^ 2 + 2 * A.card * (1 + A.card)) := by
  refine le_trans (sum_tripleCount_sq_le_of_isB3 hA) ?_
  apply Nat.mul_le_mul_left
  have hsplit : (∑ h ∈ (A ×ˢ A).image (fun p => p.1 - p.2),
        diffCount A h * (1 + diffCount A h))
      = (∑ h ∈ (A ×ˢ A).image (fun p => p.1 - p.2), diffCount A h)
        + ∑ h ∈ (A ×ˢ A).image (fun p => p.1 - p.2), (diffCount A h) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl fun h _ => ?_
    ring
  rw [hsplit, sum_diffCount, sum_diffCount_sq]
  have henergy : energyCount A ≤ 2 * A.card * (1 + A.card) := by
    have h16 := green_lemma16 hA 0
    rw [quadCount_zero, diffCount_zero_int] at h16
    exact h16
  omega

/-! ## Controls -/

/-- Boundary: the empty set saturates L4 at `0 = 0`. -/
theorem section6_l4_empty :
    (∑ d ∈ ((∅ : Finset ℤ) ×ˢ ∅ ×ˢ ∅).image (fun p => p.1 + p.2.1 - p.2.2),
        (tripleCount ∅ d) ^ 2)
      = ∑ h ∈ ((∅ : Finset ℤ) ×ˢ ∅).image (fun p => p.1 - p.2),
          diffCount ∅ h * quadCount ∅ h :=
  sum_tripleCount_sq_eq_sum_diffCount_mul_quadCount ∅

/-- The `B₃` hypothesis is not needed for L4: it holds for `{1,2,3}`,
which is not `B₃` (`interface_falsifier`). The hypothesis is
load-bearing only for the Lemma 16 corollary. -/
theorem section6_l4_needs_no_b3 :
    ((∑ d ∈ (({1, 2, 3} : Finset ℤ) ×ˢ {1, 2, 3} ×ˢ {1, 2, 3}).image
          (fun p => p.1 + p.2.1 - p.2.2), (tripleCount {1, 2, 3} d) ^ 2)
      = ∑ h ∈ (({1, 2, 3} : Finset ℤ) ×ˢ {1, 2, 3}).image
          (fun p => p.1 - p.2), diffCount {1, 2, 3} h * quadCount {1, 2, 3} h)
    ∧ ¬ Erdos241Counting.IsBr 3 {1, 2, 3} :=
  ⟨sum_tripleCount_sq_eq_sum_diffCount_mul_quadCount _, interface_falsifier⟩

/-- Falsifier: truncating the left sum to `d ∈ A` breaks L4 already at
`A = {0,1}` (`18 ≠ 20`); the full attained-value sum is load-bearing.
(Checker: `check_green_section6_l4.py`, 7 falsifiers.) -/
theorem section6_l4_truncated_fails :
    (∑ d ∈ ({0, 1} : Finset ℤ), (tripleCount {0, 1} d) ^ 2)
      ≠ ∑ h ∈ (({0, 1} : Finset ℤ) ×ˢ {0, 1}).image (fun p => p.1 - p.2),
          diffCount {0, 1} h * quadCount {0, 1} h := by
  decide

end GreenB3

#print axioms GreenB3.sum_sq_fiber_general
#print axioms GreenB3.sum_tripleCount_sq_eq_sum_diffCount_mul_quadCount
#print axioms GreenB3.section6_l4
#print axioms GreenB3.sum_diffCount
#print axioms GreenB3.diffCount_zero_int
#print axioms GreenB3.sum_tripleCount_sq_le_of_isB3
#print axioms GreenB3.sum_tripleCount_sq_le_closed_of_isB3
#print axioms GreenB3.section6_l4_empty
#print axioms GreenB3.section6_l4_needs_no_b3
#print axioms GreenB3.section6_l4_truncated_fails
