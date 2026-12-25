/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: Apache-2.0
Exact scalar extremizer and finite metric controls for the normalized
Vizing lower-bound scheme of Abdul Rahim Iqbal (2026).
-/
module
public import Mathlib
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset

namespace Svyable.VizingSpine

def H (a d : ℝ) : ℝ := a+d*(1-a)

def F (a b c d : ℝ) : ℝ :=
  3/4-b/2+d*(1/2-a/4)-c*max 0 (1/4-b/2)

def score (a b c d : ℝ) : ℝ := max (max (H a d) (H c b)) (max (F a b c d) (F c d a b))

def t : ℝ := (9-Real.sqrt 21)/10

def C : ℝ := (39-Real.sqrt 21)/50

theorem t_bounds : 0<t ∧ t<1/2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤21)
  have hn := Real.sqrt_nonneg 21
  have h1 : Real.sqrt 21 < 9 := by nlinarith
  have h2 : 4 < Real.sqrt 21 := by nlinarith
  unfold t
  constructor <;> linarith

theorem C_eq_H : C=2*t-t^2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤21)
  unfold C t
  nlinarith

theorem C_eq_F : C=3/4-t/4+t^2/4 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤21)
  unfold C t
  nlinarith

/-- If one lower packing ratio reaches the critical value, the four
upper certificates force all ratios to that value. -/
private theorem high_side {a b c d : ℝ}
    (ha0 : 0≤a) (hab : a≤b) (_hb1 : b≤1)
    (hc0 : 0≤c) (hcd : c≤d) (hd1 : d≤1)
    (ha : t≤a) (hH : H a d≤C) (hF : F c d a b≤C) :
    a=t ∧ b=t ∧ c=t ∧ d=t := by
  obtain ⟨ht0,hth⟩ := t_bounds
  by_cases hd : t≤d
  · have hm := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd1)
    have hdt : (d-t)*(1-t)≤0 := by
      unfold H at hH
      rw [C_eq_H] at hH
      nlinarith only [hm,hH]
    have hd' : d=t := by
      by_contra hn
      have hp := mul_pos (sub_pos.mpr (lt_of_le_of_ne hd (Ne.symm hn))) (by linarith : 0<1-t)
      linarith only [hp,hdt]
    have ha' : a=t := by
      by_contra hn
      have hp := mul_pos (sub_pos.mpr (lt_of_le_of_ne ha (Ne.symm hn))) (by linarith : 0<1-t)
      rw [hd',C_eq_H] at hH
      unfold H at hH
      nlinarith only [hp,hH]
    rw [hd',ha'] at hF
    unfold F at hF
    rw [max_eq_right (by linarith : 0≤1/4-t/2),C_eq_F] at hF
    have hb : t≤b := ha'.symm.trans_le hab
    have hc : c≤t := hcd.trans_eq hd'
    have hm1 := mul_nonneg (sub_nonneg.mpr hb) (by linarith : 0≤1/2-c/4)
    have hm2 := mul_nonneg ht0.le (sub_nonneg.mpr hc)
    have hb' : b=t := by
      by_contra hn
      have hp := mul_pos (sub_pos.mpr (lt_of_le_of_ne hb (Ne.symm hn))) (by linarith : 0<1/2-c/4)
      nlinarith only [hp,hm2,hF]
    have hc' : c=t := by
      by_contra hn
      have hp := mul_pos ht0 (sub_pos.mpr (lt_of_le_of_ne hc hn))
      nlinarith only [hp,hm1,hF]
    exact ⟨ha',hb',hc',hd'⟩
  · have hd' : d<t := lt_of_not_ge hd
    unfold F at hF
    rw [max_eq_right (by linarith : 0≤1/4-d/2),C_eq_F] at hF
    have h1 := mul_nonneg (sub_nonneg.mpr hab) (by linarith : 0≤1/4-d/2)
    have h2 := mul_nonneg (ha0.trans hab) (sub_nonneg.mpr hcd)
    have h3 := mul_nonneg (sub_nonneg.mpr (ha.trans hab)) (by linarith : 0≤1/4+d/4)
    have h4 := mul_pos (sub_pos.mpr hd') (by linarith : 0<1/2-t/4)
    exfalso
    nlinarith only [h1,h2,h3,h4,hF]

/-- The product bound retains a quadratic slack term, rather than
throwing away the gap in a normalized two-coordinate inequality. -/
private theorem H_product {a d : ℝ} (_ha : 0≤a) (hd : 0≤d) (hd1 : d≤1)
    (hH : H a d≤C) : a*d≤t^2 := by
  obtain ⟨ht0,hth⟩ := t_bounds
  have hc1 : C<1 := by
    rw [C_eq_H]
    nlinarith [sq_pos_of_pos (by linarith : 0<1-t)]
  have hd' : d<1 := by
    by_contra hn
    have he : d=1 := le_antisymm hd1 (le_of_not_gt hn)
    rw [he] at hH
    simp [H] at hH
    linarith
  have hkey : (1-d)*(t^2-a*d)=(d-t)^2+d*(C-H a d) := by
    rw [C_eq_H]
    unfold H
    ring
  have hp := mul_nonneg hd (sub_nonneg.mpr hH)
  by_contra hn
  have hh := mul_neg_of_pos_of_neg (sub_pos.mpr hd') (sub_neg.mpr (lt_of_not_ge hn))
  rw [hkey] at hh
  nlinarith only [hh,hp,sq_nonneg (d-t)]

/-- If both lower ratios are strictly below t, at least one of the four
certificates exceeds C. Splitting at the smallest upper ratio suffices. -/
private theorem low_side {a b c d : ℝ}
    (ha0 : 0≤a) (hab : a≤b) (hb1 : b≤1)
    (hc0 : 0≤c) (hcd : c≤d) (hd1 : d≤1)
    (ha : a<t) (hc : c<t) (hbd : b≤d)
    (hH1 : H a d≤C) (hH2 : H c b≤C) (hF1 : F a b c d≤C) (hF2 : F c d a b≤C) :
    False := by
  obtain ⟨ht0,hth⟩ := t_bounds
  by_cases hb : b≤t
  · unfold F at hF1
    rw [max_eq_right (by linarith : 0≤1/4-b/2),C_eq_F] at hF1
    have h1 := mul_nonneg (sub_nonneg.mpr hcd) (by linarith : 0≤1/4-b/2)
    have h2 := mul_nonneg (sub_nonneg.mpr hbd) (by linarith : 0≤1/4+b/4)
    have h3 := mul_nonneg (hc0.trans hcd) (sub_nonneg.mpr hab)
    by_cases he : b=t
    · have h3' := mul_pos (by linarith : 0<d) (by linarith : 0<b-a)
      rw [he] at hF1 h1 h2 h3'
      nlinarith only [h1,h2,h3',hF1]
    · have h4 := mul_pos (sub_pos.mpr (lt_of_le_of_ne hb he)) (by linarith : 0<1-t-b)
      nlinarith only [h1,h2,h3,h4,hF1]
  · have hb' : t<b := lt_of_not_ge hb
    by_cases hh : b≤1/2
    · unfold F at hF1
      rw [max_eq_right (by linarith : 0≤1/4-b/2),C_eq_F] at hF1
      have h1 := mul_nonneg (sub_nonneg.mpr hbd) (by linarith : 0≤1/2-a/4)
      have h2 := mul_nonneg (ha0.trans hab) (sub_nonneg.mpr ha.le)
      have h3 := mul_nonneg (sub_nonneg.mpr hc.le) (by linarith : 0≤1/4-b/2)
      have h4 := mul_pos ht0 (sub_pos.mpr hb')
      nlinarith only [h1,h2,h3,h4,hF1]
    · have hp1 := H_product ha0 (hc0.trans hcd) hd1 hH1
      have hp2 := H_product hc0 (ha0.trans hab) hb1 hH2
      unfold F at hF1 hF2
      rw [max_eq_left (by linarith : 1/4-b/2≤0),C_eq_F] at hF1
      rw [max_eq_left (by linarith : 1/4-d/2≤0),C_eq_F] at hF2
      have hpos := mul_pos ht0 (by linarith : 0<1-2*t)
      nlinarith only [hp1,hp2,hF1,hF2,hpos]

/-- The normalized scalar relaxation has a unique minimizer. This
classifies its equality, not equality of the graph-product theorem. -/
theorem sublevel_iff {a b c d : ℝ}
    (ha0 : 0≤a) (hab : a≤b) (hb1 : b≤1)
    (hc0 : 0≤c) (hcd : c≤d) (hd1 : d≤1) :
    score a b c d≤C ↔ a=t ∧ b=t ∧ c=t ∧ d=t := by
  constructor
  · intro h
    unfold score at h
    simp only [max_le_iff] at h
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := h
    by_cases ha : t≤a
    · exact high_side ha0 hab hb1 hc0 hcd hd1 ha h1 h4
    · by_cases hc : t≤c
      · obtain ⟨hc',hd',ha',hb'⟩ := high_side hc0 hcd hd1 ha0 hab hb1 hc h2 h3
        exact ⟨ha',hb',hc',hd'⟩
      · by_cases hbd : b≤d
        · exact (low_side ha0 hab hb1 hc0 hcd hd1
            (lt_of_not_ge ha) (lt_of_not_ge hc) hbd h1 h2 h3 h4).elim
        · exact (low_side hc0 hcd hd1 ha0 hab hb1
            (lt_of_not_ge hc) (lt_of_not_ge ha) (le_of_not_ge hbd) h2 h1 h4 h3).elim
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨_,hth⟩ := t_bounds
    have hH : H t t=C := by rw [C_eq_H]; unfold H; ring
    have hF : F t t t t=C := by
      unfold F
      rw [max_eq_right (by linarith : 0≤1/4-t/2),C_eq_F]
      ring
    simp [score,hH,hF]

theorem exact_scalar_lower {a b c d : ℝ}
    (ha0 : 0≤a) (hab : a≤b) (hb1 : b≤1)
    (hc0 : 0≤c) (hcd : c≤d) (hd1 : d≤1) : C ≤ score a b c d := by
  by_contra hn
  obtain ⟨rfl,rfl,rfl,rfl⟩ := (sublevel_iff ha0 hab hb1 hc0 hcd hd1).mp (le_of_not_ge hn)
  have hH : H t t=C := by rw [C_eq_H]; unfold H; ring
  have hmax : H t t ≤ score t t t t := by
    unfold score
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  exact hn (hH.ge.trans hmax)

/-- A finite closed-neighbourhood relation. The following characterization
is independent of the donor's naming of graph statistics. -/
def Dominates {α : Type*} [Fintype α] (R : α → α → Prop) (S : Finset α) : Prop :=
  ∀ v, ∃ a∈S, R a v

def PackingBudget {α : Type*} [Fintype α] (R : α → α → Prop) [DecidableRel R]
    (k : ℕ) (f : α → ℕ) : Prop :=
  ∀ v, (∑ a ∈ Finset.univ.filter (R v), f a)≤k

/-- Three distinct *tokens* need not have distinct vertex labels. A
common neighbour for every three labels rules out total 2-packing >2. -/
theorem common_three_weight_bound {α : Type*} [Fintype α] [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R]
    (hcommon : ∀ a b c : α, ∃ w, R w a ∧ R w b ∧ R w c)
    (f : α → ℕ) (hf : PackingBudget R 2 f) :
    (∑ a : α, f a)≤2 := by
  classical
  by_contra h
  let U : Finset (Σ _ : α, ℕ) := Finset.univ.sigma (fun a => Finset.range (f a))
  have hU : 3≤U.card := by
    simp [U,Finset.card_sigma]
    omega
  obtain ⟨T,hTU,hT⟩ := Finset.exists_subset_card_eq hU
  obtain ⟨a,b,c,_,_,_,rfl⟩ := Finset.card_eq_three.mp hT
  obtain ⟨w,hwa,hwb,hwc⟩ := hcommon a.1 b.1 c.1
  let W : Finset (Σ _ : α, ℕ) :=
    (Finset.univ.filter (R w)).sigma (fun a => Finset.range (f a))
  have hsub : ({a,b,c}:Finset (Σ _ : α, ℕ)) ⊆ W := by
    intro z hz
    have hzu := Finset.mem_sigma.mp (hTU hz)
    have hwz : R w z.1 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact hwa
      · exact hwb
      · exact hwc
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwz⟩,hzu.2⟩
  have hcard := Finset.card_le_card hsub
  rw [hT] at hcard
  have hl := hf w
  simp [W,Finset.card_sigma] at hcard
  omega

theorem common_three_packing_bound {α : Type*} [Fintype α] [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R]
    (hcommon : ∀ a b c : α, ∃ w, R w a ∧ R w b ∧ R w c)
    (f : α → ℕ) (hf : PackingBudget R 1 f) :
    (∑ a : α, f a)≤1 := by
  have hg : PackingBudget R 2 (fun a => 2*f a) := by
    intro v
    rw [←Finset.mul_sum]
    have h := hf v
    omega
  have hh := common_three_weight_bound R hcommon (fun a => 2*f a) hg
  rw [←Finset.mul_sum] at hh
  omega

theorem packing_attained_singleton {α : Type*} [Fintype α] [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R] (a : α) (k : ℕ) :
    ∃ f : α → ℕ, PackingBudget R k f ∧ (∑ v : α, f v)=k := by
  classical
  let f := fun v : α => if v=a then k else 0
  have hsum : (∑ v : α, f v)=k := by simp [f]
  refine ⟨f,?_,hsum⟩
  intro v
  rw [←hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
    intro i _ _
    exact Nat.zero_le _)

/-- No set of at most two vertices can dominate if every pair fails. -/
theorem domination_at_least_three {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (R : α → α → Prop) (hpair : ∀ a b, ∃ w, ¬R a w ∧ ¬R b w)
    (S : Finset α) (hS : Dominates R S) : 3≤S.card := by
  by_contra hn
  have hcard : S.card≤2 := by omega
  interval_cases he : S.card
  · have hs : S=∅ := Finset.card_eq_zero.mp he
    obtain ⟨a,ha,_⟩ := hS (Classical.choice (inferInstance : Nonempty α))
    rw [hs] at ha
    simp at ha
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp he
    obtain ⟨w,hw,_⟩ := hpair a a
    obtain ⟨z,hz,hR⟩ := hS w
    rw [Finset.mem_singleton] at hz
    exact hw (hz ▸ hR)
  · obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp he
    obtain ⟨w,hwa,hwb⟩ := hpair a b
    obtain ⟨z,hz,hR⟩ := hS w
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hwa hR
    · exact hwb hR

/-- Four-cycle: cyclic distance two is the only missing closed edge. -/
def fourClosed (a b : Fin 4) : Prop := (a.val+2)%4≠b.val
instance : DecidableRel fourClosed := by intro a b; unfold fourClosed; infer_instance

theorem four_common_three : ∀ a b c : Fin 4, ∃ w, fourClosed w a ∧ fourClosed w b ∧ fourClosed w c := by decide

theorem four_dom_two : Dominates fourClosed ({0,1}:Finset (Fin 4)) := by
  unfold Dominates
  decide

theorem four_no_single : ∀ a : Fin 4, ∃ w, ¬fourClosed a w := by decide

/-- Nonzero four-bit vectors, closed adjacency from perpendicularity
over F2 together with the diagonal. Index i represents i+1. -/
def binaryClosed (a b : Fin 15) : Prop :=
  a=b ∨ (∑ j ∈ Finset.range 4,
    (((a.val+1)/2^j)%2)*(((b.val+1)/2^j)%2))%2=0
instance : DecidableRel binaryClosed := by intro a b; unfold binaryClosed; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binary_common_three :
    ∀ a b c : Fin 15, ∃ w, binaryClosed w a ∧ binaryClosed w b ∧ binaryClosed w c := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binary_no_dom_pair :
    ∀ a b : Fin 15, ∃ w, ¬binaryClosed a w ∧ ¬binaryClosed b w := by
  decide +kernel

theorem binary_dom_three : Dominates binaryClosed ({0,1,2}:Finset (Fin 15)) := by
  unfold Dominates
  decide +kernel

theorem binary_dom_minimum (S : Finset (Fin 15)) (hS : Dominates binaryClosed S) :
    3≤S.card := domination_at_least_three binaryClosed binary_no_dom_pair S hS

theorem binary_two_packing_exact :
    (∀ f : Fin 15 → ℕ, PackingBudget binaryClosed 2 f → (∑ a : Fin 15,f a)≤2) ∧
      ∃ f : Fin 15 → ℕ, PackingBudget binaryClosed 2 f ∧ (∑ a : Fin 15,f a)=2 :=
  ⟨fun f hf => common_three_weight_bound binaryClosed binary_common_three f hf,
    packing_attained_singleton binaryClosed 0 2⟩

theorem binary_one_packing_exact :
    (∀ f : Fin 15 → ℕ, PackingBudget binaryClosed 1 f → (∑ a : Fin 15,f a)≤1) ∧
      ∃ f : Fin 15 → ℕ, PackingBudget binaryClosed 1 f ∧ (∑ a : Fin 15,f a)=1 :=
  ⟨fun f hf => common_three_packing_bound binaryClosed binary_common_three f hf,
    packing_attained_singleton binaryClosed 0 1⟩


/-- Exact finite extrema, with both inequalities and attained witnesses. -/
def ExactDom {α : Type*} [Fintype α] (R : α → α → Prop) (d : ℕ) : Prop :=
  (∀ S, Dominates R S → d ≤ S.card) ∧ ∃ S, Dominates R S ∧ S.card = d

def ExactPacking {α : Type*} [Fintype α] (R : α → α → Prop) [DecidableRel R]
    (k p : ℕ) : Prop :=
  (∀ f, PackingBudget R k f → (∑ a : α, f a) ≤ p) ∧
    ∃ f, PackingBudget R k f ∧ (∑ a : α, f a) = p

section Blocks
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
variable (R : ∀ i, A i → A i → Prop) [∀ i, DecidableRel (R i)]

/-- Disjoint union of closed-neighbourhood relations, including heterogeneous
components and any finite multiplicities. -/
def blockRel (a b : Σ i, A i) : Prop :=
  if h : a.1 = b.1 then R b.1 (h ▸ a.2) b.2 else False

instance : DecidableRel (blockRel R) := by
  intro a b
  unfold blockRel
  infer_instance

omit [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, DecidableRel (R i)] in
@[simp] theorem blockRel_same (i : ι) (a b : A i) :
    blockRel R ⟨i,a⟩ ⟨i,b⟩ ↔ R i a b := by simp [blockRel]

omit [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, DecidableRel (R i)] in
theorem blockRel_ne {i j : ι} (h : i ≠ j) (a : A i) (b : A j) :
    ¬ blockRel R ⟨i,a⟩ ⟨j,b⟩ := by simp [blockRel,h]

def domSlice (S : Finset (Σ i, A i)) (i : ι) : Finset (A i) :=
  Finset.univ.filter (fun a => Sigma.mk i a ∈ S)

omit [Fintype ι] in
@[simp] theorem mem_domSlice (S : Finset (Σ i, A i)) (i : ι) (a : A i) :
    a ∈ domSlice S i ↔ Sigma.mk i a ∈ S := by simp [domSlice]

theorem domSlice_card (S : Finset (Σ i, A i)) :
    S.card = ∑ i, (domSlice S i).card := by
  have h : S = Finset.univ.sigma (domSlice S) := by
    ext x
    rcases x with ⟨i,a⟩
    simp
  calc
    S.card = (Finset.univ.sigma (domSlice S)).card := congrArg Finset.card h
    _ = _ := Finset.card_sigma _ _

omit [∀ i, DecidableRel (R i)] in
theorem dominates_block_iff (S : Finset (Σ i, A i)) :
    Dominates (blockRel R) S ↔ ∀ i, Dominates (R i) (domSlice S i) := by
  constructor
  · intro h i a
    obtain ⟨⟨j,b⟩,hb,hR⟩ := h ⟨i,a⟩
    by_cases he : j=i
    · subst j
      exact ⟨b,(mem_domSlice S i b).2 hb,(blockRel_same R i b a).1 hR⟩
    · exact (blockRel_ne R he b a hR).elim
  · intro h x
    rcases x with ⟨i,a⟩
    obtain ⟨b,hb,hR⟩ := h i a
    exact ⟨⟨i,b⟩,(mem_domSlice S i b).1 hb,(blockRel_same R i b a).2 hR⟩

omit [∀ i, DecidableEq (A i)] in
theorem block_neighborhood_sum (f : (Σ i, A i) → ℕ) (i : ι) (a : A i) :
    (∑ x ∈ Finset.univ.filter (blockRel R ⟨i,a⟩), f x) =
      ∑ b ∈ Finset.univ.filter (R i a), f ⟨i,b⟩ := by
  rw [Finset.sum_filter, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp [Finset.sum_filter]
  · intro j _ hji
    exact Finset.sum_eq_zero (fun b _ => by simp [blockRel_ne R (Ne.symm hji) a b])
  · simp

omit [∀ i, DecidableEq (A i)] in
theorem packing_block_iff (k : ℕ) (f : (Σ i,A i) → ℕ) :
    PackingBudget (blockRel R) k f ↔
      ∀ i, PackingBudget (R i) k (fun a => f ⟨i,a⟩) := by
  constructor
  · intro hf i a
    rw [←block_neighborhood_sum R f i a]
    exact hf ⟨i,a⟩
  · intro hf x
    rcases x with ⟨i,a⟩
    rw [block_neighborhood_sum R f i a]
    exact hf i a

/-- The single reusable composition contract: both exact statistics add, with
witnesses, on the same disjoint union. -/
theorem block_stats (d p : ι → ℕ) (k : ℕ)
    (hd : ∀ i, ExactDom (R i) (d i))
    (hp : ∀ i, ExactPacking (R i) k (p i)) :
    ExactDom (blockRel R) (∑ i,d i) ∧ ExactPacking (blockRel R) k (∑ i,p i) := by
  classical
  constructor
  · constructor
    · intro S hS
      rw [domSlice_card S]
      exact Finset.sum_le_sum (fun i _ => (hd i).1 _ ((dominates_block_iff R S).1 hS i))
    · choose W hWd hWc using fun i => (hd i).2
      let S := Finset.univ.sigma W
      have hs : ∀ i, domSlice S i = W i := by
        intro i
        ext a
        simp [S]
      refine ⟨S,(dominates_block_iff R S).2 (fun i => ?_),?_⟩
      · rw [hs]
        exact hWd i
      · simp [S,Finset.card_sigma,hWc]
  · constructor
    · intro f hf
      rw [Fintype.sum_sigma]
      exact Finset.sum_le_sum (fun i _ => (hp i).1 _ ((packing_block_iff R k f).1 hf i))
    · choose f hf hc using fun i => (hp i).2
      let g : (Σ i,A i) → ℕ := fun x => f x.1 x.2
      refine ⟨g,(packing_block_iff R k g).2 (fun i => hf i),?_⟩
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl (fun i _ => hc i)

end Blocks

theorem four_dom_minimum (S : Finset (Fin 4)) (h : Dominates fourClosed S) :
    2 ≤ S.card := by
  by_contra hn
  have hc : S.card ≤ 1 := by omega
  interval_cases he : S.card
  · obtain ⟨a,ha,_⟩ := h 0
    rw [Finset.card_eq_zero.mp he] at ha
    simp at ha
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp he
    obtain ⟨w,hw⟩ := four_no_single a
    obtain ⟨b,hb,hR⟩ := h w
    rw [Finset.mem_singleton] at hb
    exact hw (hb ▸ hR)

abbrev MixedVertex (m n : ℕ) : Fin m ⊕ Fin n → Type
  | .inl _ => Fin 4
  | .inr _ => Fin 15

instance (m n : ℕ) (i : Fin m ⊕ Fin n) : Fintype (MixedVertex m n i) := by
  cases i <;> unfold MixedVertex <;> infer_instance

instance (m n : ℕ) (i : Fin m ⊕ Fin n) : DecidableEq (MixedVertex m n i) := by
  cases i <;> unfold MixedVertex <;> infer_instance

abbrev mixedRel (m n : ℕ) (i : Fin m ⊕ Fin n) :
    MixedVertex m n i → MixedVertex m n i → Prop :=
  match i with
  | .inl _ => fourClosed
  | .inr _ => binaryClosed

instance (m n : ℕ) (i : Fin m ⊕ Fin n) : DecidableRel (mixedRel m n i) := by
  cases i
  · change DecidableRel fourClosed
    infer_instance
  · change DecidableRel binaryClosed
    infer_instance

abbrev mixedDom (m n : ℕ) : Fin m ⊕ Fin n → ℕ
  | .inl _ => 2
  | .inr _ => 3

theorem mixed_component_dom (m n : ℕ) (i : Fin m ⊕ Fin n) :
    ExactDom (mixedRel m n i) (mixedDom m n i) := by
  cases i
  · change ExactDom fourClosed 2
    exact ⟨four_dom_minimum,⟨{0,1},four_dom_two,by decide⟩⟩
  · change ExactDom binaryClosed 3
    exact ⟨binary_dom_minimum,⟨{0,1,2},binary_dom_three,by decide⟩⟩

theorem mixed_component_pack_one (m n : ℕ) (i : Fin m ⊕ Fin n) :
    ExactPacking (mixedRel m n i) 1 1 := by
  cases i
  · change ExactPacking fourClosed 1 1
    exact ⟨fun f hf => common_three_packing_bound fourClosed four_common_three f hf,
      packing_attained_singleton fourClosed 0 1⟩
  · change ExactPacking binaryClosed 1 1
    exact binary_one_packing_exact

theorem mixed_component_pack_two (m n : ℕ) (i : Fin m ⊕ Fin n) :
    ExactPacking (mixedRel m n i) 2 2 := by
  cases i
  · change ExactPacking fourClosed 2 2
    exact ⟨fun f hf => common_three_weight_bound fourClosed four_common_three f hf,
      packing_attained_singleton fourClosed 0 2⟩
  · change ExactPacking binaryClosed 2 2
    exact binary_two_packing_exact

theorem mixed_stats (m n : ℕ) :
    ExactDom (blockRel (mixedRel m n)) (2*m+3*n) ∧
    ExactPacking (blockRel (mixedRel m n)) 1 (m+n) ∧
    ExactPacking (blockRel (mixedRel m n)) 2 (2*(m+n)) := by
  obtain ⟨hd,hp⟩ := block_stats (mixedRel m n) (mixedDom m n) (fun _ => 1) 1
    (mixed_component_dom m n) (mixed_component_pack_one m n)
  obtain ⟨_,hq⟩ := block_stats (mixedRel m n) (mixedDom m n) (fun _ => 2) 2
    (mixed_component_dom m n) (mixed_component_pack_two m n)
  have h1 : (∑ i : Fin m ⊕ Fin n, mixedDom m n i) = 2*m+3*n := by
    simp [Fintype.sum_sum_type,mixedDom,Nat.mul_comm]
  have h2 : (∑ _ : Fin m ⊕ Fin n, (2:ℕ)) = 2*(m+n) := by
    simp [Nat.mul_comm]
  rw [h1] at hd
  rw [h2] at hq
  exact ⟨hd,by simpa using hp,hq⟩

theorem mixed_reflexive (m n : ℕ) : ∀ a, blockRel (mixedRel m n) a a := by
  rintro ⟨i,a⟩
  rw [blockRel_same]
  cases i
  · exact (show ∀ a : Fin 4, fourClosed a a by decide) a
  · exact Or.inl rfl

theorem mixed_symmetric (m n : ℕ) : ∀ a b, blockRel (mixedRel m n) a b → blockRel (mixedRel m n) b a := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  by_cases he : i=j
  · subst j
    rw [blockRel_same] at h ⊢
    cases i
    · exact (show ∀ a b : Fin 4, fourClosed a b → fourClosed b a by decide) _ _ h
    · exact (show ∀ a b : Fin 15, binaryClosed a b → binaryClosed b a by decide) _ _ h
  · exact (blockRel_ne (mixedRel m n) he a b h).elim

def mixedGraph (m n : ℕ) : SimpleGraph (Σ i, MixedVertex m n i) where
  Adj a b := blockRel (mixedRel m n) a b ∧ a ≠ b
  symm := ⟨by intro a b h; exact ⟨mixed_symmetric m n a b h.1,Ne.symm h.2⟩⟩
  loopless := ⟨by intro a h; exact h.2 rfl⟩

theorem mixedGraph_closed (m n : ℕ) (a b : Σ i, MixedVertex m n i) :
    a=b ∨ (mixedGraph m n).Adj a b ↔ blockRel (mixedRel m n) a b := by
  constructor
  · rintro (rfl|h)
    · exact mixed_reflexive m n _
    · exact h.1
  · intro h
    by_cases he : a=b
    · exact Or.inl he
    · exact Or.inr ⟨h,he⟩

/-- The attained ratios of exact graph statistics approach the unique
scalar minimizer, even using only the two fixed finite components. -/
theorem mixed_ratios_approach_t (ε : ℝ) (hε : 0 < ε) :
    ∃ m n : ℕ, 0 < n ∧ |((m:ℝ)+n)/(2*m+3*n)-t| < ε := by
  obtain ⟨ht0,hth⟩ := t_bounds
  have hthird : 1/3 < t := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤21)
    have hn := Real.sqrt_nonneg 21
    have h : Real.sqrt 21 < 17/3 := by nlinarith
    unfold t
    linarith
  let a := (3*t-1)/(1-2*t)
  have ha : 0 < a := div_pos (by linarith) (by linarith)
  have hax : a*(1-2*t)=3*t-1 := by
    exact div_mul_cancel₀ _ (by linarith)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hn0 : (0:ℝ) < n := lt_trans (one_div_pos.mpr hε) hn
  let m := ⌊a*(n:ℝ)⌋₊
  have hm : (m:ℝ) ≤ a*(n:ℝ) := Nat.floor_le (by positivity)
  have hm' : a*(n:ℝ) < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hd : (0:ℝ) < 2*m+3*n := by positivity
  have he : t*(2*m+3*n)-((m:ℝ)+n) = (1-2*t)*(a*n-m) := by
    linear_combination -(n:ℝ)*hax
  have he0 : 0 ≤ (1-2*t)*(a*n-m) := mul_nonneg (by linarith) (by linarith)
  have he1 : (1-2*t)*(a*n-m) < 1 := by
    have h1 := mul_lt_mul_of_pos_left (show a*n-(m:ℝ)<1 by linarith) (show 0<1-2*t by linarith)
    nlinarith
  have hbelow : ((m:ℝ)+n)/(2*m+3*n) ≤ t := (div_le_iff₀ hd).2 (by linarith)
  have hlarge : 1 < (n:ℝ)*ε := (div_lt_iff₀ hε).1 hn
  have hlarge' : 1 < ε*(2*m+3*n) := by
    have hprod := mul_nonneg hε.le (show (0:ℝ) ≤ 2*m by positivity)
    nlinarith
  refine ⟨m,n,by exact_mod_cast hn0,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hbelow)]
  have hgap : -(((m:ℝ)+n)/(2*m+3*n)-t) = (1-2*t)*(a*n-m)/(2*m+3*n) := by
    rw [←he]
    field_simp
    ring
  rw [hgap,div_lt_iff₀ hd]
  linarith

end Svyable.VizingSpine
#print axioms Svyable.VizingSpine.t_bounds
#print axioms Svyable.VizingSpine.C_eq_H
#print axioms Svyable.VizingSpine.C_eq_F
#print axioms Svyable.VizingSpine.sublevel_iff
#print axioms Svyable.VizingSpine.exact_scalar_lower
#print axioms Svyable.VizingSpine.common_three_weight_bound
#print axioms Svyable.VizingSpine.common_three_packing_bound
#print axioms Svyable.VizingSpine.packing_attained_singleton
#print axioms Svyable.VizingSpine.domination_at_least_three
#print axioms Svyable.VizingSpine.four_common_three
#print axioms Svyable.VizingSpine.four_dom_two
#print axioms Svyable.VizingSpine.four_no_single
#print axioms Svyable.VizingSpine.binary_common_three
#print axioms Svyable.VizingSpine.binary_no_dom_pair
#print axioms Svyable.VizingSpine.binary_dom_three
#print axioms Svyable.VizingSpine.binary_dom_minimum
#print axioms Svyable.VizingSpine.binary_two_packing_exact
#print axioms Svyable.VizingSpine.binary_one_packing_exact
#print axioms Svyable.VizingSpine.block_stats
#print axioms Svyable.VizingSpine.mixed_stats
#print axioms Svyable.VizingSpine.mixedGraph_closed
#print axioms Svyable.VizingSpine.mixed_ratios_approach_t
#print axioms Svyable.VizingSpine.packing_block_iff
