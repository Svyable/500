/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Mathlib

/-!
# Directional information–cut inequality (finite slicing)

Sites `V`, a projection `p : V → ℝ` (for a direction `u` take `p v = ⟪u, x v⟫`),
information groups `S i` of size `b i`, and hyperedges `T e` of capacity `c e`
(an ordinary edge is `T e = {x, y}`).

* `slice_width`: the directional width of a finite set is an exact finite sum of
  threshold-cut indicators weighted by gaps between consecutive projected values.
* `directional_cut`: if the capacity meets the information demand on the (at most
  `|V|`) threshold cuts `{v | p v ≤ t}`, then
  `∑ᵢ bᵢ Wₚ(Sᵢ) ≤ ∑ₑ cₑ Wₚ(Tₑ)`. No sign hypotheses on `b` or `c` are needed,
  and only threshold cuts at projected values are used.
* `cut_packing_weak_duality` and `weighted_certificate`: the optimized
  multi-direction certificate and the general cut-packing dual bound.

The mechanism is the Crofton/layer-cake slicing argument, made finite: no measure
theory enters.
-/

open Finset

namespace Cutgeo

noncomputable section

variable {V : Type*}

/-- The cut `A` splits `S`: `S` meets both `A` and its complement. -/
def Splits (A : Set V) (S : Finset V) : Prop :=
  (∃ v ∈ S, v ∈ A) ∧ ∃ w ∈ S, w ∉ A

open scoped Classical in
/-- Information demand across `A` of a family of groups `R k` with sizes `a k`. -/
def demand {K : Type*} [Fintype K] (R : K → Finset V) (a : K → ℝ) (A : Set V) : ℝ :=
  ∑ k, if Splits A (R k) then a k else 0

/-- Directional width `max_S p - min_S p` (zero on the empty set). -/
def width (p : V → ℝ) (S : Finset V) : ℝ :=
  if h : S.Nonempty then S.sup' h p - S.inf' h p else 0

/-- The finite set of projected values. -/
def vals [Fintype V] (p : V → ℝ) : Finset ℝ := univ.image p

/-- Gap from `t` to the next value of `P` (zero at the top). -/
def gap (P : Finset ℝ) (t : ℝ) : ℝ :=
  if h : (P.filter (t < ·)).Nonempty then (P.filter (t < ·)).min' h - t else 0

/-- Threshold cut. -/
def thr (p : V → ℝ) (t : ℝ) : Set V := {v | p v ≤ t}

lemma gap_nonneg (P : Finset ℝ) (t : ℝ) : 0 ≤ gap P t := by
  unfold gap
  split_ifs with h
  · have := (mem_filter.1 ((P.filter (t < ·)).min'_mem h)).2
    linarith
  · exact le_rfl

/-- Finite telescoping of gaps between two values of `P`. -/
lemma telescope (P : Finset ℝ) : ∀ n : ℕ, ∀ a b : ℝ, a ∈ P → b ∈ P → a ≤ b →
    (P.filter (fun t => a ≤ t ∧ t < b)).card = n →
    ∑ t ∈ P.filter (fun t => a ≤ t ∧ t < b), gap P t = b - a := by
  intro n
  induction n with
  | zero =>
    intro a b ha _ hab hc
    rw [Finset.card_eq_zero] at hc
    rw [hc, sum_empty]
    rcases hab.lt_or_eq with h | h
    · exfalso
      have : a ∈ P.filter (fun t => a ≤ t ∧ t < b) := mem_filter.2 ⟨ha, le_rfl, h⟩
      rw [hc] at this
      simp at this
    · linarith
  | succ n ih =>
    intro a b ha hb hab hc
    have hlt : a < b := by
      rcases hab.lt_or_eq with h | h
      · exact h
      · exfalso
        subst h
        have : P.filter (fun t => a ≤ t ∧ t < a) = ∅ := by
          apply filter_false_of_mem
          rintro t _ ⟨h1, h2⟩
          linarith
        rw [this] at hc
        simp at hc
    have hne : (P.filter (a < ·)).Nonempty := ⟨b, mem_filter.2 ⟨hb, hlt⟩⟩
    have ha'mem := mem_filter.1 ((P.filter (a < ·)).min'_mem hne)
    set a' := (P.filter (a < ·)).min' hne with ha'def
    have ha'b : a' ≤ b := (P.filter (a < ·)).min'_le b (mem_filter.2 ⟨hb, hlt⟩)
    have hmin : ∀ t ∈ P, a < t → a' ≤ t := fun t ht h =>
      (P.filter (a < ·)).min'_le t (mem_filter.2 ⟨ht, h⟩)
    have hsplit : P.filter (fun t => a ≤ t ∧ t < b) =
        insert a (P.filter (fun t => a' ≤ t ∧ t < b)) := by
      ext t
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨htP, h1, h2⟩
        rcases h1.lt_or_eq with h | h
        · exact Or.inr ⟨htP, hmin t htP h, h2⟩
        · exact Or.inl h.symm
      · rintro (rfl | ⟨htP, h1, h2⟩)
        · exact ⟨ha, le_rfl, hlt⟩
        · exact ⟨htP, by linarith [ha'mem.2], h2⟩
    have hnot : a ∉ P.filter (fun t => a' ≤ t ∧ t < b) := by
      simp only [mem_filter, not_and, not_lt]
      intro _ h
      linarith [ha'mem.2]
    rw [hsplit, card_insert_of_notMem hnot] at hc
    rw [hsplit, sum_insert hnot, ih a' b ha'mem.1 hb ha'b (by omega)]
    have : gap P a = a' - a := by
      unfold gap
      simp only [hne, ↓reduceDIte, ha'def]
    rw [this]
    ring

lemma splits_thr_iff (p : V → ℝ) (S : Finset V) (h : S.Nonempty) (t : ℝ) :
    Splits (thr p t) S ↔ S.inf' h p ≤ t ∧ t < S.sup' h p := by
  unfold Splits thr
  simp only [Set.mem_ofPred_eq, not_le]
  constructor
  · rintro ⟨⟨v, hv, hvt⟩, ⟨w, hw, hwt⟩⟩
    exact ⟨(S.inf'_le p hv).trans hvt, hwt.trans_le (S.le_sup' p hw)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨v, hv, hveq⟩ := S.exists_mem_eq_inf' h p
    obtain ⟨w, hw, hweq⟩ := S.exists_mem_eq_sup' h p
    refine ⟨⟨v, hv, ?_⟩, ⟨w, hw, ?_⟩⟩
    · rw [← hveq]; exact h1
    · rw [← hweq]; exact h2

open scoped Classical in
/-- **Finite slicing identity.** Width is a gap-weighted count of splitting
threshold cuts. -/
theorem slice_width [Fintype V] (p : V → ℝ) (S : Finset V) :
    ∑ t ∈ vals p, (if Splits (thr p t) S then gap (vals p) t else 0) = width p S := by
  unfold width
  split_ifs with h
  · rw [← sum_filter]
    have hf : (vals p).filter (fun t => Splits (thr p t) S) =
        (vals p).filter (fun t => S.inf' h p ≤ t ∧ t < S.sup' h p) :=
      filter_congr (fun t _ => splits_thr_iff p S h t)
    rw [hf]
    obtain ⟨v, hv, hveq⟩ := S.exists_mem_eq_inf' h p
    obtain ⟨w, hw, hweq⟩ := S.exists_mem_eq_sup' h p
    exact telescope _ _ _ _ (by rw [hveq]; exact mem_image_of_mem p (mem_univ v))
      (by rw [hweq]; exact mem_image_of_mem p (mem_univ w))
      ((S.inf'_le p hv).trans (S.le_sup' p hv)) rfl
  · apply sum_eq_zero
    intro t _
    refine ite_eq_right_iff.2 (fun hs => ?_)
    obtain ⟨⟨v, hv, _⟩, _⟩ := hs
    exact absurd ⟨v, hv⟩ h

open scoped Classical in
/-- Weighted widths as a gap-weighted sum of threshold demands. -/
lemma sum_width_eq [Fintype V] {K : Type*} [Fintype K] (p : V → ℝ) (R : K → Finset V) (a : K → ℝ) :
    ∑ k, a k * width p (R k) = ∑ t ∈ vals p, gap (vals p) t * demand R a (thr p t) := by
  simp_rw [← slice_width p, mul_sum, demand, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun t _ => sum_congr rfl (fun k _ => ?_))
  split_ifs <;> ring

variable {E I : Type*} [Fintype E] [Fintype I]

open scoped Classical in
/-- **Directional information–cut inequality** (finite form). Only the threshold cuts
at projected values are used, and no sign conditions on sizes or capacities. -/
theorem directional_cut [Fintype V] (p : V → ℝ) (T : E → Finset V) (c : E → ℝ)
    (S : I → Finset V) (b : I → ℝ)
    (hfeas : ∀ t ∈ vals p, demand S b (thr p t) ≤ demand T c (thr p t)) :
    ∑ i, b i * width p (S i) ≤ ∑ e, c e * width p (T e) := by
  rw [sum_width_eq p S b, sum_width_eq p T c]
  exact sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (hfeas t ht) (gap_nonneg _ _))

/-- Width of an edge is the absolute projected length. -/
lemma width_pair [DecidableEq V] (p : V → ℝ) (x y : V) : width p {x, y} = |p x - p y| := by
  unfold width
  simp only [insert_nonempty, ↓reduceDIte]
  rw [← max_sub_min_eq_abs']
  congr 1
  · exact le_antisymm (sup'_le _ _ (by simp)) (by simp)
  · exact le_antisymm (by simp) (le_inf' _ _ (by simp))

open scoped Classical in
/-- Euclidean form with ordinary edges: `∑ₑ cₑ |⟨u, xₑ - yₑ⟩| ≥ ∑ᵢ bᵢ Wᵤ(Sᵢ)`. -/
theorem directional_cut_euclidean [Finite V] [DecidableEq V] {d : ℕ}
    (x : V → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (ends : E → V × V) (c : E → ℝ)
    (S : I → Finset V) (b : I → ℝ)
    (hfeas : ∀ A : Set V, demand S b A ≤ demand (fun e => {(ends e).1, (ends e).2}) c A) :
    ∑ i, b i * width (fun v => inner ℝ u (x v)) (S i) ≤
      ∑ e, c e * |inner ℝ u (x (ends e).1 - x (ends e).2)| := by
  have := Fintype.ofFinite V
  have h := directional_cut (fun v => inner ℝ u (x v)) (fun e => {(ends e).1, (ends e).2})
    c S b (fun t _ => hfeas _)
  simpa only [width_pair, inner_sub_right] using h

open scoped Classical in
/-- **Cut-packing weak duality.** Any nonnegative packing of cuts under the edge costs
certifies a lower bound on every cut-feasible allocation (needs `c ≥ 0`). -/
theorem cut_packing_weak_duality {K : Type*} [Fintype K] (cut : K → Set V) (lam : K → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (T : E → Finset V) (c w : E → ℝ) (hc : ∀ e, 0 ≤ c e)
    (hw : ∀ e, ∑ k, (if Splits (cut k) (T e) then lam k else 0) ≤ w e)
    (S : I → Finset V) (b : I → ℝ)
    (hfeas : ∀ k, demand S b (cut k) ≤ demand T c (cut k)) :
    ∑ k, lam k * demand S b (cut k) ≤ ∑ e, w e * c e := by
  calc ∑ k, lam k * demand S b (cut k) ≤ ∑ k, lam k * demand T c (cut k) :=
        sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hfeas k) (hlam k))
    _ = ∑ e, c e * ∑ k, (if Splits (cut k) (T e) then lam k else 0) := by
        simp_rw [demand, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl (fun e _ => sum_congr rfl (fun k _ => ?_))
        split_ifs <;> ring
    _ ≤ ∑ e, c e * w e := sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hw e) (hc e))
    _ = ∑ e, w e * c e := sum_congr rfl (fun e _ => mul_comm _ _)

open scoped Classical in
/-- **Weighted directional certificate.** If `∑ⱼ λⱼ W_{pⱼ}(Tₑ) ≤ wₑ` for every edge, then
`∑ₑ wₑ cₑ ≥ ∑ᵢ bᵢ ∑ⱼ λⱼ W_{pⱼ}(Sᵢ)` for every cut-feasible `c ≥ 0`. -/
theorem weighted_certificate [Finite V] {J : Type*} [Fintype J] (p : J → V → ℝ) (lam : J → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (T : E → Finset V) (c w : E → ℝ) (hc : ∀ e, 0 ≤ c e)
    (hw : ∀ e, ∑ j, lam j * width (p j) (T e) ≤ w e) (S : I → Finset V) (b : I → ℝ)
    (hfeas : ∀ A : Set V, demand S b A ≤ demand T c A) :
    ∑ i, b i * ∑ j, lam j * width (p j) (S i) ≤ ∑ e, w e * c e := by
  have := Fintype.ofFinite V
  calc ∑ i, b i * ∑ j, lam j * width (p j) (S i)
        = ∑ j, lam j * ∑ i, b i * width (p j) (S i) := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => ?_))
          ring
    _ ≤ ∑ j, lam j * ∑ e, c e * width (p j) (T e) :=
          sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
            (directional_cut (p j) T c S b (fun t _ => hfeas _)) (hlam j))
    _ = ∑ e, c e * ∑ j, lam j * width (p j) (T e) := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl (fun e _ => sum_congr rfl (fun j _ => ?_))
          ring
    _ ≤ ∑ e, c e * w e := sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hw e) (hc e))
    _ = ∑ e, w e * c e := sum_congr rfl (fun e _ => mul_comm _ _)

/-! ### Degenerate and equality cases -/

lemma width_singleton (p : V → ℝ) (v : V) : width p {v} = 0 := by
  simp [width]

lemma width_empty (p : V → ℝ) : width p (∅ : Finset V) = 0 := by
  simp [width]

/-- Coincident projected positions: zero width. -/
lemma width_eq_zero_of_const (p : V → ℝ) (S : Finset V) (r : ℝ)
    (h : ∀ v ∈ S, p v = r) : width p S = 0 := by
  unfold width
  split_ifs with hS
  · obtain ⟨v, hv, hveq⟩ := S.exists_mem_eq_inf' hS p
    obtain ⟨w, hw, hweq⟩ := S.exists_mem_eq_sup' hS p
    rw [hveq, hweq, h v hv, h w hw, sub_self]
  · rfl

lemma width_nonneg (p : V → ℝ) (S : Finset V) : 0 ≤ width p S := by
  unfold width
  split_ifs with h
  · obtain ⟨v, hv⟩ := h
    linarith [S.inf'_le p hv, S.le_sup' p hv]
  · exact le_rfl

/-- Three reals: the pairwise distances sum to twice the spread. -/
lemma three_point (a b c : ℝ) :
    |a - b| + |b - c| + |a - c| = 2 * (max (max a b) c - min (min a b) c) := by
  have key : ∀ x y : ℝ, |x - y| = max x y - min x y := fun x y => (max_sub_min_eq_abs' x y).symm
  rw [key, key, key]
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- Triangle equality: one common unit group on three sites, each side at capacity `1/2`,
is cut-feasible, and the directional inequality is an equality in **every** direction. -/
theorem triangle_tight (p : Fin 3 → ℝ) :
    width p univ = (1 / 2) * (|p 0 - p 1| + |p 1 - p 2| + |p 0 - p 2|) := by
  rw [three_point]
  unfold width
  simp only [univ_nonempty, ↓reduceDIte]
  have : univ.sup' univ_nonempty p - univ.inf' univ_nonempty p =
      max (p 0) (max (p 1) (p 2)) - min (p 0) (min (p 1) (p 2)) := by
    congr 1
  rw [this, max_assoc, min_assoc]
  ring

theorem triangle_feasible (A : Set (Fin 3)) :
    demand (fun _ : Unit => (univ : Finset (Fin 3))) (fun _ => 1) A ≤
      demand (fun e : Fin 3 => ({e, e + 1} : Finset (Fin 3))) (fun _ => 1 / 2) A := by
  unfold demand Splits
  by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;>
    by_cases h2 : (2 : Fin 3) ∈ A <;>
    simp [Fin.sum_univ_three, Fin.exists_fin_succ, h0, h1, h2] <;> norm_num

end

end Cutgeo
