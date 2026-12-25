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
