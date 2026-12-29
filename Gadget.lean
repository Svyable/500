/-
Copyright 2026 Sven Hardy Benson; AI-assisted.
SPDX-License-Identifier: Apache-2.0
Extracted from Svyable/500@09680b6cebe115952fc173a1ac83c20d59269446.
-/
module
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Interval

@[expose] public section

/-!
# Erdős #539 — iterated separated suspension gadget

The construction is the one of Schmitt et al. (ProofCouncil,
arXiv:2607.09474, Appendix A): start from the two-dimensional antidiagonal
strip and iterate the separated suspension.  This file formalizes the
gadget itself, in the positive-projection formulation: for a finite set
`F` of integer vectors, `posDiff F = {(x - y)⁺ : x, y ∈ F}` and
`diffSet F = {x - y : x, y ∈ F}`.

After `s` suspensions (with `t = 2 ^ s`) at scale `W ≥ 1` the gadget
satisfies, with deliberately crude constants,

* `|F| ≥ (1/2) ^ t * W ^ (4t - 1)`,
* `|posDiff F| ≤ (1/2) * 32 ^ t * W ^ (2t)`,
* `|diffSet F| ≤ (1/2) * 32 ^ t * W ^ (4t - 1)`.

The point is the ratio: `|posDiff F|² / |F|` is only `exp (O (t))` times
`W`, while `log |F|` is of order `t * log W`; optimizing `t` and `W`
against `n` (in `Upper.lean`) gives the matching logarithmic upper bound.
No novelty is claimed for the construction; see the README for attribution.
-/

open Finset

namespace Erdos539Upper

/-- Positive-projection difference set `{(x - y)⁺}`. -/
noncomputable def posDiff {ι : Type} [DecidableEq ι] [Fintype ι] (F : Finset (ι → ℤ)) : Finset (ι → ℤ) :=
  (F ×ˢ F).image fun p i => max (p.1 i - p.2 i) 0

/-- Ordinary difference set `{x - y}`. -/
noncomputable def diffSet {ι : Type} [DecidableEq ι] [Fintype ι] (F : Finset (ι → ℤ)) : Finset (ι → ℤ) :=
  (F ×ˢ F).image fun p => p.1 - p.2

theorem mem_posDiff {ι : Type} [DecidableEq ι] [Fintype ι] {F : Finset (ι → ℤ)} {u : ι → ℤ} :
    u ∈ posDiff F ↔ ∃ x ∈ F, ∃ y ∈ F, (fun i => max (x i - y i) 0) = u := by
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨x, y⟩, Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩

theorem mem_diffSet {ι : Type} [DecidableEq ι] [Fintype ι] {F : Finset (ι → ℤ)} {u : ι → ℤ} :
    u ∈ diffSet F ↔ ∃ x ∈ F, ∃ y ∈ F, x - y = u := by
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨x, y⟩, Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩

/-- Index type after `s` suspensions: `Fin 2`, then repeatedly
`Option (ι ⊕ ι)` (one level coordinate and two copies). -/
def Idx : ℕ → Type
  | 0 => Fin 2
  | s + 1 => Option (Idx s ⊕ Idx s)

instance (s : ℕ) : DecidableEq (Idx s) := by
  induction s with
  | zero => exact inferInstanceAs (DecidableEq (Fin 2))
  | succ s ih =>
      letI := ih
      exact inferInstanceAs (DecidableEq (Option (Idx s ⊕ Idx s)))

instance (s : ℕ) : Fintype (Idx s) := by
  induction s with
  | zero => exact inferInstanceAs (Fintype (Fin 2))
  | succ s ih =>
      letI := ih
      exact inferInstanceAs (Fintype (Option (Idx s ⊕ Idx s)))

/-- A point of `ℤ²`, as a function `Fin 2 → ℤ`. -/
def pt2 (a b : ℤ) : Fin 2 → ℤ := fun k => if k = 0 then a else b

@[simp] theorem pt2_zero (a b : ℤ) : pt2 a b 0 = a := rfl

@[simp] theorem pt2_one (a b : ℤ) : pt2 a b 1 = b := rfl

theorem pt2_injective : Function.Injective (fun p : ℤ × ℤ => pt2 p.1 p.2) := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [pt2_zero, pt2_one] at h0 h1
  exact Prod.ext h0 h1

theorem eq_pt2 (u : Fin 2 → ℤ) : u = pt2 (u 0) (u 1) := by
  funext k
  fin_cases k <;> simp [pt2]

/-- The base antidiagonal strip at scale `W`:
`{(i, j) : 0 ≤ i, j ≤ W², W² ≤ i + j ≤ W² + W - 1}`. -/
noncomputable def baseSet (W : ℕ) : Finset (Fin 2 → ℤ) :=
  ((Finset.Icc 0 ((W : ℤ) ^ 2) ×ˢ Finset.Icc 0 ((W : ℤ) ^ 2)).filter
    (fun p => (W : ℤ) ^ 2 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ (W : ℤ) ^ 2 + W - 1)).image
    (fun p => pt2 p.1 p.2)

theorem mem_baseSet {W : ℕ} {u : Fin 2 → ℤ} :
    u ∈ baseSet W ↔ 0 ≤ u 0 ∧ u 0 ≤ (W : ℤ) ^ 2 ∧ 0 ≤ u 1 ∧ u 1 ≤ (W : ℤ) ^ 2 ∧
      (W : ℤ) ^ 2 ≤ u 0 + u 1 ∧ u 0 + u 1 ≤ (W : ℤ) ^ 2 + W - 1 := by
  constructor
  · intro h
    simp only [baseSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at h
    obtain ⟨⟨a, b⟩, ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hsum1, hsum2⟩, rfl⟩ := h
    simp only [pt2_zero, pt2_one]
    exact ⟨ha1, ha2, hb1, hb2, hsum1, hsum2⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [eq_pt2 u]
    simp only [baseSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc]
    exact ⟨⟨u 0, u 1⟩, ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5, h6⟩, rfl⟩

/-- Suspension point `(j, x + jM·1, y - jM·1)`. -/
def suspPt {ι : Type} (M : ℤ) (j : ℕ) (x y : ι → ℤ) : Option (ι ⊕ ι) → ℤ
  | none => j
  | some (Sum.inl i) => x i + j * M
  | some (Sum.inr i) => y i - j * M

@[simp] theorem suspPt_none {ι : Type} (M : ℤ) (j : ℕ) (x y : ι → ℤ) :
    suspPt M j x y none = j := rfl

@[simp] theorem suspPt_inl {ι : Type} (M : ℤ) (j : ℕ) (x y : ι → ℤ) (i : ι) :
    suspPt M j x y (some (Sum.inl i)) = x i + j * M := rfl

@[simp] theorem suspPt_inr {ι : Type} (M : ℤ) (j : ℕ) (x y : ι → ℤ) (i : ι) :
    suspPt M j x y (some (Sum.inr i)) = y i - j * M := rfl

/-- The separated suspension `S_K(F)` at separation `M`. -/
noncomputable def suspSet {ι : Type} [DecidableEq ι] [Fintype ι] (K : ℕ) (M : ℤ) (F : Finset (ι → ℤ)) :
    Finset (Option (ι ⊕ ι) → ℤ) :=
  ((Finset.range K ×ˢ F) ×ˢ F).image fun p => suspPt M p.1.1 p.1.2 p.2

theorem mem_suspSet {ι : Type} [DecidableEq ι] [Fintype ι] {K : ℕ} {M : ℤ} {F : Finset (ι → ℤ)}
    {u : Option (ι ⊕ ι) → ℤ} :
    u ∈ suspSet K M F ↔ ∃ j < K, ∃ x ∈ F, ∃ y ∈ F, suspPt M j x y = u := by
  simp only [suspSet, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨j, x⟩, y⟩, ⟨⟨hj, hx⟩, hy⟩, rfl⟩
    exact ⟨j, hj, x, hx, y, hy, rfl⟩
  · rintro ⟨j, hj, x, hx, y, hy, rfl⟩
    exact ⟨⟨⟨j, x⟩, y⟩, ⟨⟨hj, hx⟩, hy⟩, rfl⟩

theorem suspSet_card {ι : Type} [DecidableEq ι] [Fintype ι] (K : ℕ) (M : ℤ) (F : Finset (ι → ℤ)) :
    (suspSet K M F).card = K * F.card * F.card := by
  rw [suspSet, Finset.card_image_of_injOn]
  · simp [Finset.card_product, Finset.card_range, mul_assoc]
  · rintro ⟨⟨j, x⟩, y⟩ _ ⟨⟨j', x'⟩, y'⟩ _ h
    have hj : j = j' := by
      have := congrFun h none
      simp only [suspPt_none] at this
      exact_mod_cast this
    subst hj
    have hx : x = x' := by
      funext i
      have := congrFun h (some (Sum.inl i))
      simp only [suspPt_inl] at this
      linarith
    have hy : y = y' := by
      funext i
      have := congrFun h (some (Sum.inr i))
      simp only [suspPt_inr] at this
      linarith
    simp [hx, hy]

/-- Left-block positive difference at level gap `a`: `(a, d + aM·1, 0)`. -/
def leftPt {ι : Type} (M : ℤ) (a : ℕ) (d : ι → ℤ) : Option (ι ⊕ ι) → ℤ
  | none => a
  | some (Sum.inl i) => d i + a * M
  | some (Sum.inr _) => 0

/-- Right-block positive difference at level gap `a`: `(0, 0, e + aM·1)`. -/
def rightPt {ι : Type} (M : ℤ) (a : ℕ) (e : ι → ℤ) : Option (ι ⊕ ι) → ℤ
  | none => 0
  | some (Sum.inl _) => 0
  | some (Sum.inr i) => e i + a * M

/-- Ordinary difference at level gap `g`: `(g, d + gM·1, e - gM·1)`. -/
def diffPt {ι : Type} (M : ℤ) (g : ℤ) (d e : ι → ℤ) : Option (ι ⊕ ι) → ℤ
  | none => g
  | some (Sum.inl i) => d i + g * M
  | some (Sum.inr i) => e i - g * M

/-- The suspension bound on the positive-difference set.  This is the
heart of the construction: at equal levels the positive difference is a
pair of positive differences of `F`; at unequal levels the separation `M`
forces one whole block to vanish, leaving only an ordinary difference. -/
theorem suspSet_posDiff_card_le {ι : Type} [DecidableEq ι] [Fintype ι] {K : ℕ} {M : ℤ} {F : Finset (ι → ℤ)}
    (hM : ∀ x ∈ F, ∀ y ∈ F, ∀ i, |x i - y i| < M) :
    (posDiff (suspSet K M F)).card ≤
      (posDiff F).card * (posDiff F).card + 2 * (K - 1) * (diffSet F).card := by
  set S₁ := (posDiff F ×ˢ posDiff F).image (fun p => suspPt M 0 p.1 p.2) with hS₁
  set S₂ := (Finset.Icc 1 (K - 1) ×ˢ diffSet F).image (fun p => leftPt M p.1 p.2) with hS₂
  set S₃ := (Finset.Icc 1 (K - 1) ×ˢ diffSet F).image (fun p => rightPt M p.1 p.2) with hS₃
  have hsub : posDiff (suspSet K M F) ⊆ S₁ ∪ S₂ ∪ S₃ := by
    intro u hu
    rw [mem_posDiff] at hu
    obtain ⟨p, hp, q, hq, rfl⟩ := hu
    rw [mem_suspSet] at hp hq
    obtain ⟨j, hj, x, hx, y, hy, rfl⟩ := hp
    obtain ⟨l, hl, x', hx', y', hy', rfl⟩ := hq
    have hMpos : ∀ i : ι, 0 < M := fun i =>
      lt_of_le_of_lt (abs_nonneg _) (hM x hx x hx i)
    rcases lt_trichotomy j l with h | h | h
    · -- `j < l`: right block survives
      apply Finset.mem_union_right
      have ha : 1 ≤ l - j ∧ l - j ≤ K - 1 := by omega
      have hpoint : (fun k => max (suspPt M j x y k - suspPt M l x' y' k) 0) =
          rightPt M (l - j) (y - y') := by
        funext k
        match k with
        | none =>
            show max ((j : ℤ) - l) 0 = 0
            rw [max_eq_right]
            have hjl : (j : ℤ) ≤ l := by exact_mod_cast h.le
            linarith
        | some (Sum.inl i) =>
            simp only [suspPt_inl, rightPt]
            have h1 : x i - x' i < M := lt_of_abs_lt (hM x hx x' hx' i)
            have h2 : ((j : ℤ) - l) * M ≤ -M := by
              have hjl : (j : ℤ) + 1 ≤ l := by exact_mod_cast h
              nlinarith [hMpos i, hjl]
            have h3 : (x i + j * M) - (x' i + l * M) < 0 := by
              have : (x i + (j : ℤ) * M) - (x' i + l * M) =
                  (x i - x' i) + ((j : ℤ) - l) * M := by ring
              rw [this]; linarith
            exact max_eq_right h3.le
        | some (Sum.inr i) =>
            simp only [suspPt_inr, rightPt, Pi.sub_apply]
            have h1 : -(M) < y i - y' i := neg_lt_of_abs_lt (hM y hy y' hy' i)
            have h2 : ((l : ℤ) - j) * M ≥ M := by
              have hjl : (j : ℤ) + 1 ≤ l := by exact_mod_cast h
              nlinarith [hMpos i, hjl]
            have h3 : 0 < (y i - (j : ℤ) * M) - (y' i - l * M) := by
              have he : (y i - (j : ℤ) * M) - (y' i - l * M) =
                  (y i - y' i) + ((l : ℤ) - j) * M := by ring
              rw [he]; linarith
            rw [max_eq_left h3.le]
            push_cast [Nat.cast_sub h.le]
            ring
      rw [hpoint, hS₃]
      exact Finset.mem_image.mpr ⟨⟨l - j, y - y'⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ha,
          mem_diffSet.mpr ⟨y, hy, y', hy', rfl⟩⟩, rfl⟩
    · -- `j = l`: pair of positive differences
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      subst h
      have hpoint : (fun k => max (suspPt M j x y k - suspPt M j x' y' k) 0) =
          suspPt M 0 (fun i => max (x i - x' i) 0) (fun i => max (y i - y' i) 0) := by
        funext k
        match k with
        | none => simp [suspPt]
        | some (Sum.inl i) =>
            simp only [suspPt_inl, Nat.cast_zero, zero_mul, add_zero]
            have he : x i + (j : ℤ) * M - (x' i + j * M) = x i - x' i := by ring
            rw [he]
        | some (Sum.inr i) =>
            simp only [suspPt_inr, Nat.cast_zero, zero_mul, sub_zero]
            have he : y i - (j : ℤ) * M - (y' i - j * M) = y i - y' i := by ring
            rw [he]
      rw [hpoint, hS₁]
      exact Finset.mem_image.mpr
        ⟨⟨fun i => max (x i - x' i) 0, fun i => max (y i - y' i) 0⟩,
          Finset.mem_product.mpr ⟨mem_posDiff.mpr ⟨x, hx, x', hx', rfl⟩,
            mem_posDiff.mpr ⟨y, hy, y', hy', rfl⟩⟩, rfl⟩
    · -- `j > l`: left block survives
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      have ha : 1 ≤ j - l ∧ j - l ≤ K - 1 := by omega
      have hpoint : (fun k => max (suspPt M j x y k - suspPt M l x' y' k) 0) =
          leftPt M (j - l) (x - x') := by
        funext k
        match k with
        | none =>
            show max ((j : ℤ) - l) 0 = ((j - l : ℕ) : ℤ)
            have hjl : (l : ℤ) ≤ j := by exact_mod_cast h.le
            rw [max_eq_left (by linarith), Nat.cast_sub h.le]
        | some (Sum.inl i) =>
            simp only [suspPt_inl, leftPt, Pi.sub_apply]
            have h1 : -(M) < x i - x' i := neg_lt_of_abs_lt (hM x hx x' hx' i)
            have h2 : ((j : ℤ) - l) * M ≥ M := by
              have hjl : (l : ℤ) + 1 ≤ j := by exact_mod_cast h
              nlinarith [hMpos i, hjl]
            have h3 : 0 < (x i + (j : ℤ) * M) - (x' i + l * M) := by
              have he : (x i + (j : ℤ) * M) - (x' i + l * M) =
                  (x i - x' i) + ((j : ℤ) - l) * M := by ring
              rw [he]; linarith
            rw [max_eq_left h3.le]
            push_cast [Nat.cast_sub (by omega : l ≤ j)]
            ring
        | some (Sum.inr i) =>
            simp only [suspPt_inr, leftPt]
            have h1 : y i - y' i < M := lt_of_abs_lt (hM y hy y' hy' i)
            have h2 : ((l : ℤ) - j) * M ≤ -M := by
              have hjl : (l : ℤ) + 1 ≤ j := by exact_mod_cast h
              nlinarith [hMpos i, hjl]
            have h3 : (y i - (j : ℤ) * M) - (y' i - l * M) < 0 := by
              have he : (y i - (j : ℤ) * M) - (y' i - l * M) =
                  (y i - y' i) + ((l : ℤ) - j) * M := by ring
              rw [he]; linarith
            exact max_eq_right h3.le
      rw [hpoint, hS₂]
      exact Finset.mem_image.mpr ⟨⟨j - l, x - x'⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ha,
          mem_diffSet.mpr ⟨x, hx, x', hx', rfl⟩⟩, rfl⟩
  calc (posDiff (suspSet K M F)).card ≤ (S₁ ∪ S₂ ∪ S₃).card := Finset.card_le_card hsub
    _ ≤ S₁.card + S₂.card + S₃.card := by
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ (posDiff F).card * (posDiff F).card + (K - 1) * (diffSet F).card +
          (K - 1) * (diffSet F).card := by
        gcongr
        · exact Finset.card_image_le.trans_eq (by simp [Finset.card_product])
        · refine Finset.card_image_le.trans ?_
          simp [Finset.card_product, Nat.card_Icc]
        · refine Finset.card_image_le.trans ?_
          simp [Finset.card_product, Nat.card_Icc]
    _ = (posDiff F).card * (posDiff F).card + 2 * (K - 1) * (diffSet F).card := by ring

/-- The suspension bound on the ordinary difference set. -/
theorem suspSet_diffSet_card_le {ι : Type} [DecidableEq ι] [Fintype ι] {K : ℕ} (hK : 1 ≤ K) (M : ℤ)
    (F : Finset (ι → ℤ)) :
    (diffSet (suspSet K M F)).card ≤ (2 * K - 1) * (diffSet F).card * (diffSet F).card := by
  set T := (Finset.Icc (-((K : ℤ) - 1)) ((K : ℤ) - 1) ×ˢ diffSet F ×ˢ diffSet F).image
    (fun p => diffPt M p.1 p.2.1 p.2.2) with hT
  have hsub : diffSet (suspSet K M F) ⊆ T := by
    intro u hu
    rw [mem_diffSet] at hu
    obtain ⟨p, hp, q, hq, rfl⟩ := hu
    rw [mem_suspSet] at hp hq
    obtain ⟨j, hj, x, hx, y, hy, rfl⟩ := hp
    obtain ⟨l, hl, x', hx', y', hy', rfl⟩ := hq
    have hpoint : suspPt M j x y - suspPt M l x' y' =
        diffPt M ((j : ℤ) - l) (x - x') (y - y') := by
      funext k
      match k with
      | none => simp [suspPt, diffPt, Pi.sub_apply]
      | some (Sum.inl i) =>
          simp only [suspPt_inl, diffPt, Pi.sub_apply]
          ring
      | some (Sum.inr i) =>
          simp only [suspPt_inr, diffPt, Pi.sub_apply]
          ring
    rw [hpoint, hT]
    refine Finset.mem_image.mpr ⟨⟨(j : ℤ) - l, x - x', y - y'⟩, ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, mem_diffSet.mpr ⟨x, hx, x', hx', rfl⟩,
      mem_diffSet.mpr ⟨y, hy, y', hy', rfl⟩⟩ <;> omega
  calc (diffSet (suspSet K M F)).card ≤ T.card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc (-((K : ℤ) - 1)) ((K : ℤ) - 1)).card *
          (diffSet F).card * (diffSet F).card := by
        refine Finset.card_image_le.trans_eq ?_
        simp [Finset.card_product, mul_assoc]
    _ = (2 * K - 1) * (diffSet F).card * (diffSet F).card := by
        rw [Int.card_Icc]
        have : ((K : ℤ) - 1 + 1 - -((K : ℤ) - 1)).toNat = 2 * K - 1 := by
          rw [show (K : ℤ) - 1 + 1 - -((K : ℤ) - 1) = ((2 * K - 1 : ℕ) : ℤ) by
            push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * K)]
            ring]
          exact Int.toNat_natCast _
        rw [this]

/-- Coordinates of a finite gadget are bounded. -/
theorem exists_coord_bound {ι : Type} [DecidableEq ι] [Fintype ι]
    (F : Finset (ι → ℤ)) :
    ∃ M : ℤ, 0 ≤ M ∧ ∀ x ∈ F, ∀ i, |x i| < M := by
  induction F using Finset.induction with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | insert a F _ ih =>
      obtain ⟨M, hM0, hM⟩ := ih
      refine ⟨M + (∑ i, |a i|) + 1, by positivity, ?_⟩
      intro x hx i
      rw [Finset.mem_insert] at hx
      have hsum_nonneg : (0 : ℤ) ≤ ∑ i, |a i| :=
        Finset.sum_nonneg fun i _ => abs_nonneg _
      rcases hx with hxa | hx
      · rw [hxa]
        have hle : |a i| ≤ ∑ i, |a i| :=
          Finset.single_le_sum (fun i _ => abs_nonneg (a i)) (Finset.mem_univ i)
        linarith
      · have := hM x hx i
        linarith

/-- A separation constant exists for any finite gadget. -/
theorem exists_separation {ι : Type} [DecidableEq ι] [Fintype ι] (F : Finset (ι → ℤ)) :
    ∃ M : ℤ, ∀ x ∈ F, ∀ y ∈ F, ∀ i, |x i - y i| < M := by
  obtain ⟨M, _hM0, hM⟩ := exists_coord_bound F
  refine ⟨2 * M + 1, fun x hx y hy i => ?_⟩
  have h1 := hM x hx i
  have h2 := hM y hy i
  have h3 : |x i - y i| ≤ |x i| + |y i| := abs_sub _ _
  linarith

/-- The iterated gadget: `gadget s W` is the base strip after `s`
separated suspensions at level count `W`. -/
noncomputable def gadget : (s W : ℕ) → Finset (Idx s → ℤ)
  | 0, W => baseSet W
  | s + 1, W =>
      suspSet W (Classical.choose (exists_separation (gadget s W))) (gadget s W)

theorem gadget_zero (W : ℕ) : gadget 0 W = baseSet W := rfl

theorem gadget_succ (s W : ℕ) :
    gadget (s + 1) W =
      suspSet W (Classical.choose (exists_separation (gadget s W))) (gadget s W) := rfl

end Erdos539Upper
