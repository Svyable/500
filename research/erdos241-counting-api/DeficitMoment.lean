/-
# The first-moment deficit of a B₃ set

For a finite `A ⊆ ℤ` write `Q(x) = #{(a,b,c,d) ∈ A⁴ : a + b - c - d = x}`
(`GreenB3.quadCount`) and `T(y) = #{(u,v,w) ∈ A³ : u + v - w = y}`
(`GreenB3.tripleCount`).

* `quadCount_eq_sum_tripleCount_first` — fibring over the first
  coordinate: `Q(x) = Σ_{a ∈ A} T(a - x)`.  (Green's identity fibres over the
  last coordinate: `Q(x) = Σ_{d ∈ A} T(x + d)`.)
* `first_moment` — for every finite `A` and every `x`,
  `Q(x) · x = 2 (Σ_{a ∈ A} a T(a - x) - Σ_{a ∈ A} a T(x + a))`.
  No additive hypothesis.
* `deficit_le` — **the deficit inequality.**  If `A` is B₃, `x ∉ A - A`
  and `A ⊆ [lo, hi]`, then
  `Q(x) · (2 (hi - lo) + x) ≤ 4 |A| (hi - lo)`.
  `deficit_le_abs` gives the same with `|x|`.
* `quadCount_lt_two_card` — strict form of Green's Lemma 16 off `A - A`:
  `Q(x) < 2|A|` for nonempty B₃ `A` and `x ∉ A - A`.
* `diameter_ge_of_deficit` — a near-extremal shift forces a long ruler:
  `Q(x) |x| ≤ 2 (hi - lo)(2|A| - Q(x))`.

Mechanism.  Off `A - A` Green's intermediate bound `GreenB3.tripleCount_le`
gives `T(a - x) ≤ 2` and `T(x + a) ≤ 2` for every `a ∈ A`.  Both weight
functions have total mass `Q(x)`, and by the first-moment identity their
first-moment difference is `Q(x) x / 2`.  Two weights bounded by `2` with equal
mass on `[lo, hi]` have first-moment difference at most
`(hi - lo) · (2|A| - Q(x))`; this is the deficit inequality.  So the inequality
is exactly the first moment of Green's threefold multiplicity bound.

Falsifiers (`b3_load_bearing`, `offDiff_load_bearing`): the inequality fails
for the non-B₃ set `{0,1,2}` at `x = 3 ∉ A - A`, and for the B₃ set `{0,1,4}`
at `x = 4 ∈ A - A`.

Credit: B. Green, *The number of squares and B_h[g] sets*, Acta Arith. 100
(2001), §6 (Lemma 16 and the threefold bound used here).  The deficit
inequality was written (not formalized) in the description of Svyable/500#501.
-/
import GreenLemma16
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Cast.Order

open Finset

namespace White241Deficit

open GreenB3

/-- The solution set of `a + b - c - d = x`. -/
def sols (A : Finset ℤ) (x : ℤ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (A ×ˢ A ×ˢ A ×ˢ A).filter fun p => p.1 + p.2.1 - p.2.2.1 - p.2.2.2 = x

theorem quadCount_eq_card (A : Finset ℤ) (x : ℤ) :
    quadCount A x = (sols A x).card := rfl

theorem mem_sols {A : Finset ℤ} {x : ℤ} {p : ℤ × ℤ × ℤ × ℤ} :
    p ∈ sols A x ↔ (p.1 ∈ A ∧ p.2.1 ∈ A ∧ p.2.2.1 ∈ A ∧ p.2.2.2 ∈ A) ∧
      p.1 + p.2.1 - p.2.2.1 - p.2.2.2 = x := by
  simp [sols, mem_filter, mem_product]

/-! ## Fibres -/

/-- First-coordinate fibre: `#{(a,b,c,d) : a + b - c - d = x}` with `a` fixed
is `T(a - x)`. -/
theorem fibre_first (A : Finset ℤ) (x a : ℤ) (ha : a ∈ A) :
    ((sols A x).filter fun p => p.1 = a).card = tripleCount A (a - x) := by
  unfold tripleCount
  refine card_nbij' (fun p => (p.2.2.1, p.2.2.2, p.2.1))
    (fun q => (a, q.2.2, q.1, q.2.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_coe, mem_filter, mem_sols, mem_product] at hp ⊢
    obtain ⟨⟨⟨-, hb, hc, hd⟩, heq⟩, rfl⟩ := hp
    exact ⟨⟨hc, hd, hb⟩, by omega⟩
  · intro q hq
    simp only [mem_coe, mem_filter, mem_sols, mem_product] at hq ⊢
    obtain ⟨⟨hu, hv, hw⟩, heq⟩ := hq
    exact ⟨⟨⟨ha, hw, hu, hv⟩, by omega⟩, trivial⟩
  · intro p hp
    obtain ⟨a', b, c, d⟩ := p
    simp only [mem_coe, mem_filter, mem_sols] at hp
    obtain ⟨-, rfl⟩ := hp
    rfl
  · intro q _
    obtain ⟨u, v, w⟩ := q
    rfl

/-- Last-coordinate fibre: with `d` fixed the count is `T(x + d)`. -/
theorem fibre_last (A : Finset ℤ) (x d : ℤ) (hd : d ∈ A) :
    ((sols A x).filter fun p => p.2.2.2 = d).card = tripleCount A (x + d) := by
  unfold tripleCount
  refine card_nbij' (fun p => (p.1, p.2.1, p.2.2.1))
    (fun q => (q.1, q.2.1, q.2.2, d)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_coe, mem_filter, mem_sols, mem_product] at hp ⊢
    obtain ⟨⟨⟨ha, hb, hc, -⟩, heq⟩, rfl⟩ := hp
    exact ⟨⟨ha, hb, hc⟩, by omega⟩
  · intro q hq
    simp only [mem_coe, mem_filter, mem_sols, mem_product] at hq ⊢
    obtain ⟨⟨hu, hv, hw⟩, heq⟩ := hq
    exact ⟨⟨⟨hu, hv, hw, hd⟩, by omega⟩, trivial⟩
  · intro p hp
    obtain ⟨a, b, c, d'⟩ := p
    simp only [mem_coe, mem_filter, mem_sols] at hp
    obtain ⟨-, rfl⟩ := hp
    rfl
  · intro q _
    obtain ⟨u, v, w⟩ := q
    rfl

/-- Fibring over the first coordinate: `Q(x) = Σ_{a ∈ A} T(a - x)`. -/
theorem quadCount_eq_sum_tripleCount_first (A : Finset ℤ) (x : ℤ) :
    quadCount A x = ∑ a ∈ A, tripleCount A (a - x) := by
  have hmaps : ∀ p ∈ sols A x, p.1 ∈ A := fun p hp => (mem_sols.mp hp).1.1
  rw [quadCount_eq_card, card_eq_sum_card_fiberwise hmaps]
  exact sum_congr rfl fun a ha => fibre_first A x a ha

/-- A weighted coordinate sum over the solutions, fibred over that
coordinate. -/
theorem sum_coord_eq (A : Finset ℤ) (x : ℤ) (g : ℤ × ℤ × ℤ × ℤ → ℤ)
    (hg : ∀ p ∈ sols A x, g p ∈ A) :
    ∑ p ∈ sols A x, g p =
      ∑ a ∈ A, a * (((sols A x).filter fun p => g p = a).card : ℤ) := by
  rw [← sum_fiberwise_of_maps_to' hg (fun a => a)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]

theorem sum_first (A : Finset ℤ) (x : ℤ) :
    ∑ p ∈ sols A x, p.1 = ∑ a ∈ A, a * (tripleCount A (a - x) : ℤ) := by
  rw [sum_coord_eq A x (fun p => p.1) fun p hp => (mem_sols.mp hp).1.1]
  exact sum_congr rfl fun a ha => by rw [fibre_first A x a ha]

theorem sum_last (A : Finset ℤ) (x : ℤ) :
    ∑ p ∈ sols A x, p.2.2.2 = ∑ a ∈ A, a * (tripleCount A (x + a) : ℤ) := by
  rw [sum_coord_eq A x (fun p => p.2.2.2) fun p hp => (mem_sols.mp hp).1.2.2.2]
  exact sum_congr rfl fun a ha => by rw [fibre_last A x a ha]

/-! ## Coordinate symmetry and the first-moment identity -/

theorem sum_first_eq_second (A : Finset ℤ) (x : ℤ) :
    ∑ p ∈ sols A x, p.1 = ∑ p ∈ sols A x, p.2.1 := by
  refine sum_nbij' (fun p => (p.2.1, p.1, p.2.2.1, p.2.2.2))
    (fun p => (p.2.1, p.1, p.2.2.1, p.2.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_sols] at hp ⊢
    obtain ⟨⟨ha, hb, hc, hd⟩, heq⟩ := hp
    exact ⟨⟨hb, ha, hc, hd⟩, by omega⟩
  · intro p hp
    simp only [mem_sols] at hp ⊢
    obtain ⟨⟨ha, hb, hc, hd⟩, heq⟩ := hp
    exact ⟨⟨hb, ha, hc, hd⟩, by omega⟩
  · intro p _; rfl
  · intro p _; rfl
  · intro p _; rfl

theorem sum_third_eq_last (A : Finset ℤ) (x : ℤ) :
    ∑ p ∈ sols A x, p.2.2.1 = ∑ p ∈ sols A x, p.2.2.2 := by
  refine sum_nbij' (fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1))
    (fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_sols] at hp ⊢
    obtain ⟨⟨ha, hb, hc, hd⟩, heq⟩ := hp
    exact ⟨⟨ha, hb, hd, hc⟩, by omega⟩
  · intro p hp
    simp only [mem_sols] at hp ⊢
    obtain ⟨⟨ha, hb, hc, hd⟩, heq⟩ := hp
    exact ⟨⟨ha, hb, hd, hc⟩, by omega⟩
  · intro p _; rfl
  · intro p _; rfl
  · intro p _; rfl

/-- **First-moment identity.**  For every finite `A ⊆ ℤ` and every `x`,
`Q(x) · x = 2 (Σ_{a ∈ A} a T(a - x) - Σ_{a ∈ A} a T(x + a))`. -/
theorem first_moment (A : Finset ℤ) (x : ℤ) :
    (quadCount A x : ℤ) * x =
      2 * (∑ a ∈ A, a * (tripleCount A (a - x) : ℤ) -
        ∑ a ∈ A, a * (tripleCount A (x + a) : ℤ)) := by
  have hconst : ∑ p ∈ sols A x, (p.1 + p.2.1 - p.2.2.1 - p.2.2.2) =
      (quadCount A x : ℤ) * x := by
    rw [sum_congr rfl fun p hp => (mem_sols.mp hp).2, sum_const, nsmul_eq_mul,
      quadCount_eq_card]
  have hsplit : ∑ p ∈ sols A x, (p.1 + p.2.1 - p.2.2.1 - p.2.2.2) =
      ∑ p ∈ sols A x, p.1 + ∑ p ∈ sols A x, p.2.1 -
        ∑ p ∈ sols A x, p.2.2.1 - ∑ p ∈ sols A x, p.2.2.2 := by
    simp only [sum_sub_distrib, sum_add_distrib]
  rw [← hconst, hsplit, ← sum_first_eq_second, sum_third_eq_last, sum_first,
    sum_last]
  ring

/-- Mass of the last-coordinate weight: `Σ_{a ∈ A} T(x + a) = Q(x)`. -/
theorem sum_tripleCount_last (A : Finset ℤ) (x : ℤ) :
    ∑ a ∈ A, tripleCount A (x + a) = quadCount A x :=
  (quadCount_eq_sum_tripleCount A x).symm

/-! ## The deficit inequality -/

/-- Off `A - A`, both weights are bounded by `2` (Green's intermediate bound). -/
theorem weights_le_two {A : Finset ℤ} (hA : IsB3 A) {x : ℤ}
    (hx : ∀ a ∈ A, ∀ b ∈ A, a - b ≠ x) {a : ℤ} (ha : a ∈ A) :
    tripleCount A (a - x) ≤ 2 ∧ tripleCount A (x + a) ≤ 2 := by
  have h1 : a - x ∉ A := fun h => hx a ha (a - x) h (by ring)
  have h2 : x + a ∉ A := fun h => hx (x + a) h a ha (by ring)
  have t1 := tripleCount_le hA (a - x)
  have t2 := tripleCount_le hA (x + a)
  simp only [h1, h2, ↓reduceIte, mul_zero, add_zero] at t1 t2
  omega

/-- The deficit inequality, stated with the pairwise form of `x ∉ A - A`. -/
theorem deficit_le_of_forall {A : Finset ℤ} (hA : IsB3 A) {x lo hi : ℤ}
    (hx : ∀ a ∈ A, ∀ b ∈ A, a - b ≠ x)
    (hlo : ∀ a ∈ A, lo ≤ a) (hhi : ∀ a ∈ A, a ≤ hi) :
    (quadCount A x : ℤ) * (2 * (hi - lo) + x) ≤ 4 * A.card * (hi - lo) := by
  set Q : ℤ := (quadCount A x : ℤ) with hQ
  have hmp : ∑ a ∈ A, (tripleCount A (a - x) : ℤ) = Q := by
    rw [hQ, quadCount_eq_sum_tripleCount_first]; push_cast; rfl
  have hmm : ∑ a ∈ A, (tripleCount A (x + a) : ℤ) = Q := by
    rw [hQ, ← sum_tripleCount_last]; push_cast; rfl
  -- termwise bound
  have hterm : ∀ a ∈ A,
      a * (tripleCount A (a - x) : ℤ) - a * (tripleCount A (x + a) : ℤ) ≤
        (hi - lo) * (2 - (tripleCount A (x + a) : ℤ)) +
          lo * ((tripleCount A (a - x) : ℤ) - (tripleCount A (x + a) : ℤ)) := by
    intro a ha
    obtain ⟨w1, w2⟩ := weights_le_two hA hx ha
    have w1' : (tripleCount A (a - x) : ℤ) ≤ 2 := by exact_mod_cast w1
    have w2' : (tripleCount A (x + a) : ℤ) ≤ 2 := by exact_mod_cast w2
    have e1 : 0 ≤ a - lo := by linarith [hlo a ha]
    have e2 : 0 ≤ hi - a := by linarith [hhi a ha]
    nlinarith [mul_nonneg e1 (sub_nonneg.mpr w1'), mul_nonneg (sub_nonneg.mpr w2') e2]
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib,
    sum_sub_distrib, hmp, hmm, sum_const, nsmul_eq_mul] at hsum
  have hfm := first_moment A x
  rw [← hQ] at hfm
  nlinarith [hsum, hfm]

/-- `x ∉ A - A` in the counting form used by Green's Lemma 16. -/
theorem forall_of_diffCount_eq_zero {A : Finset ℤ} {x : ℤ}
    (hx : diffCount A x = 0) : ∀ a ∈ A, ∀ b ∈ A, a - b ≠ x := by
  intro a ha b hb hab
  rw [diffCount_eq_filter, card_eq_zero, filter_eq_empty_iff] at hx
  exact hx hb (by rw [← hab]; simpa using ha)

/-- **Deficit inequality.**  For a B₃ set `A ⊆ [lo, hi]` and `x ∉ A - A`,
`Q(x) · (2 (hi - lo) + x) ≤ 4 |A| (hi - lo)`. -/
theorem deficit_le {A : Finset ℤ} (hA : IsB3 A) {x lo hi : ℤ}
    (hx : diffCount A x = 0)
    (hlo : ∀ a ∈ A, lo ≤ a) (hhi : ∀ a ∈ A, a ≤ hi) :
    (quadCount A x : ℤ) * (2 * (hi - lo) + x) ≤ 4 * A.card * (hi - lo) :=
  deficit_le_of_forall hA (forall_of_diffCount_eq_zero hx) hlo hhi

/-- `Q(-x) = Q(x)`. -/
theorem quadCount_neg (A : Finset ℤ) (x : ℤ) : quadCount A (-x) = quadCount A x := by
  rw [quadCount_eq_card, quadCount_eq_card]
  refine card_nbij' (fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1))
    (fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_coe, mem_sols] at hp ⊢
    obtain ⟨⟨ha, hb, hc, hd⟩, heq⟩ := hp
    exact ⟨⟨hc, hd, ha, hb⟩, by omega⟩
  · intro p hp
    simp only [mem_coe, mem_sols] at hp ⊢
    obtain ⟨⟨ha, hb, hc, hd⟩, heq⟩ := hp
    exact ⟨⟨hc, hd, ha, hb⟩, by omega⟩
  · intro p _; rfl
  · intro p _; rfl

/-- **Deficit inequality, symmetric form**:
`Q(x) · (2 (hi - lo) + |x|) ≤ 4 |A| (hi - lo)` for B₃ `A ⊆ [lo, hi]`,
`x ∉ A - A`. -/
theorem deficit_le_abs {A : Finset ℤ} (hA : IsB3 A) {x lo hi : ℤ}
    (hx : diffCount A x = 0)
    (hlo : ∀ a ∈ A, lo ≤ a) (hhi : ∀ a ∈ A, a ≤ hi) :
    (quadCount A x : ℤ) * (2 * (hi - lo) + |x|) ≤ 4 * A.card * (hi - lo) := by
  have hf := forall_of_diffCount_eq_zero hx
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact deficit_le hA hx hlo hhi
  · rw [abs_of_nonpos h]
    have hf' : ∀ a ∈ A, ∀ b ∈ A, a - b ≠ -x := fun a ha b hb hab =>
      hf b hb a ha (by linarith)
    have := deficit_le_of_forall hA hf' hlo hhi
    rwa [quadCount_neg] at this

/-! ## Consumers -/

/-- **Strict Lemma 16 off `A - A`.**  For a nonempty B₃ set and `x ∉ A - A`,
`Q(x) < 2|A|` (Green's Lemma 16 gives `≤`). -/
theorem quadCount_lt_two_card {A : Finset ℤ} (hA : IsB3 A) (hne : A.Nonempty)
    {x : ℤ} (hx : diffCount A x = 0) : quadCount A x < 2 * A.card := by
  have hf := forall_of_diffCount_eq_zero hx
  obtain ⟨a₀, ha₀⟩ := hne
  have hx0 : x ≠ 0 := fun h => hf a₀ ha₀ a₀ ha₀ (by rw [h]; ring)
  have hxabs : 1 ≤ |x| := Int.one_le_abs hx0
  set lo := A.min' ⟨a₀, ha₀⟩
  set hi := A.max' ⟨a₀, ha₀⟩
  have hlo : ∀ a ∈ A, lo ≤ a := fun a ha => min'_le A a ha
  have hhi : ∀ a ∈ A, a ≤ hi := fun a ha => le_max' A a ha
  have hD : 0 ≤ hi - lo := by linarith [hlo a₀ ha₀, hhi a₀ ha₀]
  have hk : (1 : ℤ) ≤ A.card := by exact_mod_cast card_pos.mpr ⟨a₀, ha₀⟩
  have hmain := deficit_le_abs hA hx hlo hhi
  by_contra hcon
  have hge : (2 * A.card : ℤ) ≤ quadCount A x := by exact_mod_cast not_lt.mp hcon
  nlinarith [mul_le_mul_of_nonneg_right hge (by linarith : (0 : ℤ) ≤ 2 * (hi - lo) + |x|)]

/-- **A near-extremal shift forces a long ruler.**  For B₃ `A ⊆ [lo, hi]` and
`x ∉ A - A`, `Q(x) |x| ≤ 2 (hi - lo) (2|A| - Q(x))`; e.g. `Q(x) = 2|A| - 1`
forces `hi - lo ≥ (2|A| - 1) |x| / 2`. -/
theorem diameter_ge_of_deficit {A : Finset ℤ} (hA : IsB3 A) {x lo hi : ℤ}
    (hx : diffCount A x = 0)
    (hlo : ∀ a ∈ A, lo ≤ a) (hhi : ∀ a ∈ A, a ≤ hi) :
    (quadCount A x : ℤ) * |x| ≤ 2 * (hi - lo) * (2 * A.card - quadCount A x) := by
  nlinarith [deficit_le_abs hA hx hlo hhi]

/-! ## Falsifiers -/

/-- Without B₃ the inequality fails: `A = {0,1,2}`, `x = 3 ∉ A - A`,
`Q(3) = 4` and `4 · (2·2 + 3) = 28 > 24 = 4·3·2`. -/
theorem b3_load_bearing :
    diffCount ({0, 1, 2} : Finset ℤ) 3 = 0 ∧
    quadCount ({0, 1, 2} : Finset ℤ) 3 = 4 ∧
    ¬ ((quadCount ({0, 1, 2} : Finset ℤ) 3 : ℤ) * (2 * (2 - 0) + 3) ≤
      4 * ({0, 1, 2} : Finset ℤ).card * (2 - 0)) := by
  refine ⟨by decide, by decide, ?_⟩
  rw [show quadCount ({0, 1, 2} : Finset ℤ) 3 = 4 by decide]
  decide

/-- `{0,1,2}` is not B₃: `0 + 0 + 2 = 0 + 1 + 1`. -/
theorem b3_load_bearing_not_b3 : ¬ IsB3 ({0, 1, 2} : Finset ℤ) := by
  intro h
  have := h 0 (by simp) 0 (by simp) 2 (by simp) 0 (by simp) 1 (by simp) 1 (by simp)
    (by norm_num)
  have hc := congrArg (Multiset.count (2 : ℤ)) this
  simp at hc

/-- The hypothesis `x ∉ A - A` is load-bearing: `A = {0,1,4}` is B₃,
`x = 4 ∈ A - A`, `Q(4) = 8`, and `8 · (2·4 + 4) = 96 > 48 = 4·3·4`. -/
theorem offDiff_load_bearing :
    quadCount ({0, 1, 4} : Finset ℤ) 4 = 8 ∧
    ¬ ((quadCount ({0, 1, 4} : Finset ℤ) 4 : ℤ) * (2 * (4 - 0) + 4) ≤
      4 * ({0, 1, 4} : Finset ℤ).card * (4 - 0)) := by
  refine ⟨by decide, ?_⟩
  rw [show quadCount ({0, 1, 4} : Finset ℤ) 4 = 8 by decide]
  decide

/-- `{0,1,4}` is B₃ (all ten 3-multiset sums `0,1,2,3,4,5,6,8,9,12` differ). -/
theorem isB3_014 : IsB3 ({0, 1, 4} : Finset ℤ) := by
  rw [isB3_iff_isB3Perm]
  intro a ha b hb c hc d hd e he f hf hsum
  simp only [mem_insert, mem_singleton] at ha hb hc hd he hf
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
    rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
    simp_all

/-! ## Sharpness of the constant `4`

The ruler `{0, 1, D - 3, D}` (B₃ for `D ≥ 13`) at the shift `x = 2D - 4`
has four solutions `(D-3, D, 0, 1)`, `(D-3, D, 1, 0)`, `(D, D-3, 0, 1)`,
`(D, D-3, 1, 0)`, so `Q(x)(2D + x) ≥ 16(D - 1)` against `4|A|D = 16D`.
Hence no constant below `4` works in the deficit inequality. -/

/-- The sharpness ruler. -/
def sharpRuler (D : ℤ) : Finset ℤ := {0, 1, D - 3, D}

set_option maxHeartbeats 4000000 in
theorem isB3_sharpRuler (D : ℤ) (hD : 13 ≤ D) : IsB3 (sharpRuler D) := by
  rw [sharpRuler, isB3_iff_isB3Perm]
  intro a ha b hb c hc d hd e he f hf hsum
  simp only [mem_insert, mem_singleton] at ha hb hc hd he hf
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;>
    rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;>
    omega

theorem card_sharpRuler (D : ℤ) (hD : 13 ≤ D) : (sharpRuler D).card = 4 := by
  rw [sharpRuler, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
    card_singleton] <;> simp <;> omega

theorem diffCount_sharpRuler (D : ℤ) (hD : 13 ≤ D) :
    diffCount (sharpRuler D) (2 * D - 4) = 0 := by
  rw [diffCount_eq_filter, card_eq_zero, filter_eq_empty_iff]
  intro d hd h
  simp only [sharpRuler, mem_insert, mem_singleton] at hd h
  omega

theorem four_le_quadCount_sharpRuler (D : ℤ) :
    4 ≤ quadCount (sharpRuler D) (2 * D - 4) := by
  have hsub : ({(D - 3, D, 0, 1), (D - 3, D, 1, 0), (D, D - 3, 0, 1), (D, D - 3, 1, 0)} :
      Finset (ℤ × ℤ × ℤ × ℤ)) ⊆ sols (sharpRuler D) (2 * D - 4) := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rw [mem_sols]
    simp only [sharpRuler, mem_insert, mem_singleton]
    rcases hp with rfl | rfl | rfl | rfl <;> simp <;> omega
  have hcard : ({(D - 3, D, 0, 1), (D - 3, D, 1, 0), (D, D - 3, 0, 1), (D, D - 3, 1, 0)} :
      Finset (ℤ × ℤ × ℤ × ℤ)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_singleton] <;> simp
  rw [quadCount_eq_card, ← hcard]
  exact card_le_card hsub

/-- **The family.**  For every `D ≥ 13` the B₃ ruler `{0,1,D-3,D}` has
`16 (D - 1) ≤ Q(x) (2D + x)` at `x = 2D - 4 ∉ A - A`, while the right-hand
side of the deficit inequality is `4|A|D = 16D`. -/
theorem deficit_sharp_family (D : ℤ) (hD : 13 ≤ D) :
    IsB3 (sharpRuler D) ∧ diffCount (sharpRuler D) (2 * D - 4) = 0 ∧
      (∀ a ∈ sharpRuler D, 0 ≤ a ∧ a ≤ D) ∧
      16 * (D - 1) ≤ (quadCount (sharpRuler D) (2 * D - 4) : ℤ) * (2 * (D - 0) + (2 * D - 4)) ∧
      4 * ((sharpRuler D).card : ℤ) * (D - 0) = 16 * D := by
  refine ⟨isB3_sharpRuler D hD, diffCount_sharpRuler D hD, ?_, ?_, ?_⟩
  · intro a ha
    simp only [sharpRuler, mem_insert, mem_singleton] at ha
    omega
  · have h4 : (4 : ℤ) ≤ quadCount (sharpRuler D) (2 * D - 4) := by
      exact_mod_cast four_le_quadCount_sharpRuler D
    nlinarith
  · rw [card_sharpRuler D hD]; push_cast; ring

/-- **The constant `4` is optimal**: for every `c < 4` some B₃ set, shift
`x ∉ A - A` and window `[lo, hi] ⊇ A` violate
`Q(x)(2(hi - lo) + x) ≤ c |A| (hi - lo)`. -/
theorem deficit_constant_optimal (c : ℚ) (hc : c < 4) :
    ∃ (A : Finset ℤ) (x lo hi : ℤ), IsB3 A ∧ diffCount A x = 0 ∧
      (∀ a ∈ A, lo ≤ a ∧ a ≤ hi) ∧
      c * A.card * (hi - lo) < (quadCount A x : ℚ) * (2 * (hi - lo) + x) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / (4 - c))
  set D : ℤ := max 13 (n : ℤ) with hDdef
  have hD : 13 ≤ D := le_max_left _ _
  have hnD : (n : ℤ) ≤ D := le_max_right _ _
  obtain ⟨hB, hdiff, hwin, hlow, hrhs⟩ := deficit_sharp_family D hD
  refine ⟨sharpRuler D, 2 * D - 4, 0, D, hB, hdiff, hwin, ?_⟩
  have hlowQ : (16 * (D - 1) : ℚ) ≤
      (quadCount (sharpRuler D) (2 * D - 4) : ℚ) * (2 * ((D : ℚ) - 0) + (2 * D - 4)) := by
    exact_mod_cast hlow
  have hcard : ((sharpRuler D).card : ℚ) = 4 := by exact_mod_cast card_sharpRuler D hD
  have hpos : (0 : ℚ) < 4 - c := by linarith
  have hDQ : (4 / (4 - c) : ℚ) < D := by
    have : ((n : ℤ) : ℚ) ≤ (D : ℚ) := by exact_mod_cast hnD
    push_cast at this; linarith
  have hkey : (4 : ℚ) < (4 - c) * D := by
    rwa [div_lt_iff₀ hpos, mul_comm] at hDQ
  rw [hcard]
  push_cast
  nlinarith

end White241Deficit

#print axioms White241Deficit.first_moment
#print axioms White241Deficit.quadCount_eq_sum_tripleCount_first
#print axioms White241Deficit.deficit_le
#print axioms White241Deficit.deficit_le_abs
#print axioms White241Deficit.quadCount_lt_two_card
#print axioms White241Deficit.diameter_ge_of_deficit
#print axioms White241Deficit.b3_load_bearing
#print axioms White241Deficit.b3_load_bearing_not_b3
#print axioms White241Deficit.offDiff_load_bearing
#print axioms White241Deficit.isB3_014
#print axioms White241Deficit.deficit_sharp_family
#print axioms White241Deficit.deficit_constant_optimal
