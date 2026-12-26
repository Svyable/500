/-
Copyright (c) 2026 Repository contributors
MIT license, full notice in LICENSE-MIT.
Adapted from 1337isnot1337/solved-conjectures at
28d7851d71ff25b51720b281d3975f4f1babcff1:
lean/Conjectures/CillerueloQuasiSidon/PrefixCount.lean and
lean/Conjectures/CillerueloQuasiSidon/Levels.lean (card_bad_window).
Construction: OpenAI Codex and Cinna Davis.
Donor Lean formalization: Farzan Ahmed Hossain with Claude Code,
commit credit Claude Sonnet 5.5.
Adaptation and extraction: Sven Hardy Benson.
-/
import Mathlib.Data.Finset.Sym
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Quasi-Sidon pair counting and moving windows

Minimal source adaptation of the MIT donor's counting reduction.
No stage construction, prime/coding assumptions, or infinite-sequence
existence theorem is imported. The window theorem remains conditional.
The ordered-level budget is separated from the source's LevelData record
because its proof only uses the family of finite sets.
-/

open Filter Topology Finset

namespace QuasiSidonBudget

/-- The sums of two of the first `N` terms, as in the mission definition. -/
def prefixSums (a : ℕ → ℕ) (N : ℕ) : Finset ℕ :=
  ((Finset.range N) ×ˢ (Finset.range N)).image fun p => a p.1 + a p.2

/-- The sum of an unordered pair of indices. -/
def pairSum (a : ℕ → ℕ) : Sym2 ℕ → ℕ :=
  Sym2.lift ⟨fun i j => a i + a j, fun _ _ => Nat.add_comm _ _⟩

@[simp] lemma pairSum_mk (a : ℕ → ℕ) (i j : ℕ) : pairSum a s(i, j) = a i + a j := rfl

lemma prefixSums_eq_image_sym2 (a : ℕ → ℕ) (N : ℕ) :
    prefixSums a N = (Finset.range N).sym2.image (pairSum a) := by
  ext s
  simp only [prefixSums, mem_image, mem_product]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩
    exact ⟨s(i, j), Finset.mk_mem_sym2_iff.2 ⟨hi, hj⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    induction z using Sym2.ind with
    | h i j =>
      obtain ⟨hi, hj⟩ := Finset.mk_mem_sym2_iff.1 hz
      exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩

/-- At most `(N+1).choose 2` distinct sums. -/
theorem card_prefixSums_le (a : ℕ → ℕ) (N : ℕ) :
    (prefixSums a N).card ≤ (N + 1).choose 2 := by
  rw [prefixSums_eq_image_sym2]
  refine (card_image_le).trans ?_
  rw [card_sym2, card_range]

/-- Lower bound from a set of pairs with distinct sums. -/
theorem card_prefixSums_ge (a : ℕ → ℕ) (N : ℕ) (S : Finset ℕ) (hS : S ⊆ range N)
    (B : Finset (Sym2 ℕ)) (hinj : Set.InjOn (pairSum a) ↑(S.sym2 \ B)) :
    (S.card + 1).choose 2 ≤ (prefixSums a N).card + B.card := by
  have h1 : (S.sym2 \ B).card ≤ (prefixSums a N).card := by
    rw [← card_image_of_injOn hinj, prefixSums_eq_image_sym2]
    apply card_le_card
    apply image_subset_image
    exact (sdiff_subset).trans (Finset.sym2_mono hS)
  have h2 : S.sym2.card ≤ (S.sym2 \ B).card + B.card := by
    have := card_le_card_sdiff_add_card (s := S.sym2) (t := B)
    exact this
  rw [card_sym2] at h2
  omega

lemma choose_two_real (n : ℕ) : (((n + 1).choose 2 : ℕ) : ℝ) = (n : ℝ) * (n + 1) / 2 := by
  rw [Nat.cast_choose_two]
  push_cast
  ring

/-- The basic criterion: if for every `ε > 0`, for all large `N`, there are a set `S` of all
but `ε N` of the first `N` indices and at most `ε N^2` exceptional pairs outside of which the
pair sums from `S` are distinct, then `|A_N + A_N| / N^2 → 1/2`. -/
theorem tendsto_of_good_pairs (a : ℕ → ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, S ⊆ range N ∧
      ∃ B : Finset (Sym2 ℕ), (N : ℝ) ≤ S.card + ε * N ∧ (B.card : ℝ) ≤ ε * (N : ℝ) ^ 2 ∧
        Set.InjOn (pairSum a) ↑(S.sym2 \ B)) :
    Tendsto (fun N : ℕ => ((prefixSums a N).card : ℝ) / (N : ℝ) ^ 2) atTop
      (𝓝 (1 / 2 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h (δ / 4) (by positivity))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / δ)
  refine ⟨max (max N₀ N₁) 1, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNpos : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hNδ : 1 / δ < N := lt_of_lt_of_le hN₁ (by exact_mod_cast hN1)
  have hNδ' : 1 < δ * N := by
    have := (div_lt_iff₀ hδ).1 hNδ
    linarith
  obtain ⟨S, hS, B, hSc, hBc, hinj⟩ := hN₀ N hN0
  have hge := card_prefixSums_ge a N S hS B hinj
  have hle := card_prefixSums_le a N
  have hge' : ((S.card : ℝ) * (S.card + 1) / 2) ≤ (prefixSums a N).card + B.card := by
    rw [← choose_two_real]; exact_mod_cast hge
  have hle' : ((prefixSums a N).card : ℝ) ≤ (N : ℝ) * (N + 1) / 2 := by
    rw [← choose_two_real]; exact_mod_cast hle
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  rw [Real.dist_eq, abs_lt]
  set c : ℝ := ((prefixSums a N).card : ℝ) with hcdef
  set s : ℝ := (S.card : ℝ) with hsdef
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hsN : s ≤ N := by
    have := card_le_card hS
    rw [card_range] at this
    rw [hsdef]; exact_mod_cast this
  constructor
  · -- lower bound
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hN2]
    have hs' : (1 - δ / 4) * N ≤ s := by linarith
    have hpos : 0 ≤ (1 - δ / 4) * N ∨ (1 - δ / 4) * N < 0 := le_or_gt 0 _
    have hsq : s * s ≥ ((1 - δ / 4) * N) ^ 2 ∨ (1 - δ / 4) * N < 0 := by
      rcases hpos with hp | hp
      · left; nlinarith
      · right; exact hp
    rcases hsq with hsq | hneg
    · nlinarith
    · -- then δ > 4, and the bound is trivial
      have : (4 : ℝ) < δ := by
        by_contra hcon
        push Not at hcon
        have : 0 ≤ (1 - δ / 4) := by linarith
        have : 0 ≤ (1 - δ / 4) * N := by positivity
        linarith
      have hc0 : 0 ≤ c := Nat.cast_nonneg _
      nlinarith
  · -- upper bound
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hN2]
    nlinarith

/-- The window form of the reduction. `lev i` is the level of the `i`-th term. Hypothesis
`hdens`: for all `N ≥ 1` and `J`, at most `C N / 2^J` of the first `N` indices have level more
than `J` below the level of index `N - 1`. Hypothesis `hwin`: for each fixed `J` and `ε > 0`,
for all large `N`, all pairs of indices below `N` whose levels are at least
`lev (N-1) - J`, outside at most `ε N^2` exceptional pairs, have distinct sums. -/
theorem tendsto_of_window (a : ℕ → ℕ) (lev : ℕ → ℕ) (C : ℝ)
    (hdens : ∀ J N : ℕ, 1 ≤ N →
      (((range N).filter fun i => lev i + J < lev (N - 1)).card : ℝ) ≤ C * N / 2 ^ J)
    (hwin : ∀ J : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ B : Finset (Sym2 ℕ),
      (B.card : ℝ) ≤ ε * (N : ℝ) ^ 2 ∧
      Set.InjOn (pairSum a)
        ↑(((range N).filter fun i => lev (N - 1) ≤ lev i + J).sym2 \ B)) :
    Tendsto (fun N : ℕ => ((prefixSums a N).card : ℝ) / (N : ℝ) ^ 2) atTop
      (𝓝 (1 / 2 : ℝ)) := by
  apply tendsto_of_good_pairs
  intro ε hε
  have hC : ∃ J : ℕ, C / 2 ^ J ≤ ε := by
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (|C| + 1) by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨J, ?_⟩
    rw [div_pow, one_pow] at hJ
    have h2 : (0 : ℝ) < 2 ^ J := by positivity
    rw [div_le_iff₀ h2]
    have : 1 < ε / (|C| + 1) * 2 ^ J := by
      have := (div_lt_iff₀ h2).1 hJ; linarith
    have hCa : C ≤ |C| := le_abs_self C
    have : |C| + 1 < ε * 2 ^ J := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at this; linarith
    linarith
  obtain ⟨J, hJ⟩ := hC
  filter_upwards [hwin J ε hε, eventually_ge_atTop 1] with N hN hN1
  obtain ⟨B, hB, hinj⟩ := hN
  refine ⟨_, filter_subset _ _, B, ?_, hB, hinj⟩
  have hsplit := card_filter_add_card_filter_not
    (s := range N) (p := fun i => lev (N - 1) ≤ lev i + J)
  rw [card_range] at hsplit
  have hneg : ((range N).filter fun i => ¬ (lev (N - 1) ≤ lev i + J)) =
      (range N).filter fun i => lev i + J < lev (N - 1) := by
    ext i; simp [not_le]
  rw [hneg] at hsplit
  have hd := hdens J N hN1
  have hsplit' : (N : ℝ) = ((range N).filter fun i => lev (N - 1) ≤ lev i + J).card +
      ((range N).filter fun i => lev i + J < lev (N - 1)).card := by exact_mod_cast hsplit.symm
  have : C * N / 2 ^ J ≤ ε * N := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hJ (by positivity)
  linarith

/-- Bad pairs of values in a window of levels. -/
theorem card_bad_window (levels : ℕ → Finset ℕ) (Good : Sym2 ℕ → Prop) [DecidablePred Good] (J : ℕ) (ε : ℝ) (L l : ℕ) (hL : L + J ≤ l)
    (hb : ∀ l, L ≤ l → ∀ m, l ≤ m + J → m ≤ l →
      ((((levels l) ×ˢ (levels m)).filter fun p : ℕ × ℕ => ¬ Good s(p.1, p.2)).card : ℝ) ≤ ε * 4 ^ l)
    (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, ∃ l₁ l₂, p.1 ∈ levels l₁ ∧ p.2 ∈ levels l₂ ∧ l ≤ l₂ + J ∧ l₂ ≤ l₁ ∧ l₁ ≤ l ∧
      ¬ Good s(p.1, p.2)) :
    (P.card : ℝ) ≤ (J + 1) ^ 2 * (ε * 4 ^ l) := by
  have hε : 0 ≤ ε := by
    have := hb l (by omega) l (by omega) le_rfl
    have h0 : (0 : ℝ) ≤ _ := Nat.cast_nonneg
      ((((levels l) ×ˢ (levels l)).filter fun p : ℕ × ℕ => ¬ Good s(p.1, p.2)).card)
    by_contra hneg
    push Not at hneg
    have : ε * 4 ^ l < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
    linarith
  set I := (Icc (l - J) l ×ˢ Icc (l - J) l).filter fun q : ℕ × ℕ => q.2 ≤ q.1
  have hsub : P ⊆ I.biUnion fun q =>
      ((levels q.1) ×ˢ (levels q.2)).filter fun p : ℕ × ℕ => ¬ Good s(p.1, p.2) := by
    intro p hp
    obtain ⟨l₁, l₂, h1, h2, h3, h4, h5, h6⟩ := hP p hp
    refine mem_biUnion.2 ⟨(l₁, l₂), ?_, ?_⟩
    · simp only [I, mem_filter, mem_product, mem_Icc]; omega
    · simp only [mem_filter, mem_product]; exact ⟨⟨h1, h2⟩, h6⟩
  have h1 : (P.card : ℝ) ≤ ∑ q ∈ I,
      ((((levels q.1) ×ˢ (levels q.2)).filter fun p : ℕ × ℕ => ¬ Good s(p.1, p.2)).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have h2 : ∀ q ∈ I, ((((levels q.1) ×ˢ (levels q.2)).filter fun p : ℕ × ℕ => ¬ Good s(p.1, p.2)).card : ℝ)
      ≤ ε * 4 ^ l := by
    intro q hq
    simp only [I, mem_filter, mem_product, mem_Icc] at hq
    refine (hb q.1 (by omega) q.2 (by omega) hq.2).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hq.1.1.2) hε
  have h3 : (I.card : ℝ) ≤ (J + 1) ^ 2 := by
    have : I.card ≤ (J + 1) ^ 2 := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [card_product, Nat.card_Icc]
      have : l + 1 - (l - J) ≤ J + 1 := by omega
      nlinarith
    exact_mod_cast this
  calc (P.card : ℝ) ≤ ∑ q ∈ I, ε * 4 ^ l := h1.trans (sum_le_sum h2)
    _ = I.card * (ε * 4 ^ l) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (J + 1) ^ 2 * (ε * 4 ^ l) :=
        mul_le_mul_of_nonneg_right h3 (mul_nonneg hε (by positivity))

end QuasiSidonBudget

#print axioms QuasiSidonBudget.prefixSums_eq_image_sym2
#print axioms QuasiSidonBudget.card_prefixSums_le
#print axioms QuasiSidonBudget.card_prefixSums_ge
#print axioms QuasiSidonBudget.tendsto_of_good_pairs
#print axioms QuasiSidonBudget.tendsto_of_window
#print axioms QuasiSidonBudget.card_bad_window
