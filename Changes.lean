/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from Svyable/500 #470 at 95508fe9e9b162394536cbb167a2fe36cf6b8a01.
-/
module

public import Bridge

@[expose] public noncomputable section
open Nat Finset Filter
open scoped Classical Topology

namespace Escape

/-- A false negative, a false positive, or a failure of forward propagation. -/
def defect (d : ℕ) (P : ℕ → Prop) (m : ℕ) : Prop :=
  (U m ∧ ¬ P m) ∨ (represented m ∧ P m) ∨ (P m ∧ ¬ P (m+d))

private theorem path {P : ℕ → Prop} {d m : ℕ} (hu : U m) (t : ℕ) (h : ¬ P (m+d*t)) :
    ∃ j ≤ t, defect d P (m+d*j) := by
  induction t with
  | zero =>
    simp only [mul_zero, add_zero] at h
    exact ⟨0,le_rfl,by rw [mul_zero,add_zero]; exact Or.inl ⟨hu,h⟩⟩
  | succ t ih =>
    by_cases hp : P (m+d*t)
    · rw [mul_succ, ← add_assoc] at h
      exact ⟨t,by omega,Or.inr (Or.inr ⟨hp,h⟩)⟩
    · obtain ⟨j,hj,hd⟩ := ih hp
      exact ⟨j,by omega,hd⟩

/-- Only the class -1 modulo d is used, even for the transition. -/
noncomputable def mistakes (d X : ℕ) (P : ℕ → Prop) :=
  (Ioc (X/2) (2*X)).filter fun n => d ∣ n+1 ∧ defect d P n

private theorem cover {d r s X : ℕ} (_hd : 0 < d) (hs : 0 < s)
    (esc : ∀ n, Ray r s n → d ∣ n+1 ∧ U n) (hr : r ≤ X)
    (hsize : 2*(d*s) ≤ X) (P : ℕ → Prop) :
    (hits d X).card ≤ (mistakes d X P).card * (s+1) := by
  let F : ℕ × ℕ → ℕ := fun a => a.1+d*a.2
  have sub : hits d X ⊆ ((mistakes d X P) ×ˢ range (s+1)).image F := by
    intro n hn
    obtain ⟨hw,hnd,hnr⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hw
    by_cases hp : P n
    · exact mem_image.mpr ⟨(n,0),mem_product.mpr ⟨mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨by omega,hu⟩,hnd,Or.inr (Or.inl ⟨hnr,hp⟩)⟩,
        mem_range.mpr (by simp)⟩,by simp [F]⟩
    have dv := Nat.dvd_sub hnd (esc r ⟨0,by simp⟩).1
    rw [Nat.add_sub_add_right] at dv
    obtain ⟨u,he⟩ := dv
    let m := r + s*(d*(u/s))
    let t := u%s
    have ht : t < s := Nat.mod_lt _ hs
    have eq : n = m+d*t := by
      unfold m t
      rw [mul_left_comm s d, add_assoc, ← mul_add, Nat.div_add_mod, ← he]
      omega
    have hm := esc m ⟨_,rfl⟩
    rw [eq] at hp
    obtain ⟨j,hj,hbad⟩ := path hm.2 t hp
    have hdt := Nat.mul_le_mul_left d ht.le
    have hdj := Nat.mul_le_mul_left d hj
    have dd : d ∣ m+d*j+1 := by
      rw [add_right_comm]
      exact dvd_add hm.1 (dvd_mul_right _ _)
    refine mem_image.mpr ⟨(m+d*j,t-j),mem_product.mpr ⟨?_,mem_range.mpr ?_⟩,?_⟩
    · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp; omega,by dsimp; omega⟩,dd,hbad⟩
    · dsimp; omega
    · change m+d*j+d*(t-j) = n
      rw [add_assoc, ← mul_add, Nat.add_sub_of_le hj, ← eq]
  simpa using (card_le_card sub).trans card_image_le

/-- The same lower bound holds for every labeling, even one chosen after X. -/
theorem obstruction (hE : Energy) (hP : Supply) (d : ℕ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ → Prop,
      c * X ≤ ((mistakes d X P).card : ℝ) := by
  obtain ⟨r,s,hs,h⟩ := escape d hd
  obtain ⟨δ,hδ,hh⟩ := manyHits hE hP d hd
  refine ⟨δ/(s+1),by positivity,?_⟩
  filter_upwards [hh,eventually_ge_atTop r,eventually_ge_atTop (2*(d*s))] with X hx hr hsize
  intro P
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact hx.trans (by exact_mod_cast cover hd hs h hr hsize P)

theorem switches (hE : Energy) (hP : Supply) (d : ℕ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * X ≤ (((Ioc (X/2) (2*X)).filter fun m =>
        d ∣ m+1 ∧ U m ∧ ¬ U (m+d)).card : ℝ) := by
  obtain ⟨c,hc,h⟩ := obstruction hE hP d hd
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with X hx
  apply (hx U).trans
  norm_cast
  apply card_le_card
  intro n hn
  obtain ⟨hw,hdv,hb⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hw,hdv,?_⟩
  rcases hb with ⟨hu,hnu⟩ | ⟨⟨k,p,_,hp,e⟩,hu⟩ | hlast
  · exact (hnu hu).elim
  · exact (hu.2 ⟨k,p,hp,e⟩).elim
  · exact hlast

def ChenU (n : ℕ) := Odd n ∧ ¬ represented n

/-- Even the two error budgets together must have positive lower density. -/
theorem loss (hE : Energy) (hP : Supply) (d : ℕ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ (A : ℕ → Prop) (S W : Set ℕ),
      (∀ n, U n → A n) → (∀ n, A n → ¬ represented n) →
      ∀ P : ℕ → Prop, (∀ n, P n → P (n+d)) →
      (∀ n, A n ∨ n ∈ S ↔ P n ∨ n ∈ W) →
      c * X ≤ (count (· ∈ S) (2*X+1) : ℝ) + (count (· ∈ W) (2*X+1) : ℝ) := by
  obtain ⟨c,hc,h⟩ := obstruction hE hP d hd
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with X hx
  intro A S W hu hr P step e
  apply (hx P).trans
  rw [count_eq_card_filter_range, count_eq_card_filter_range]
  norm_cast
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro n hn
  obtain ⟨hw,_,hb⟩ := mem_filter.mp hn
  have hlt := mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hw).2)
  apply mem_union.mpr
  rcases hb with ⟨un,np⟩ | ⟨rep,pn⟩ | ⟨pn,np⟩
  · exact Or.inr (mem_filter.mpr ⟨hlt,((e n).mp (.inl (hu n un))).resolve_left np⟩)
  · exact Or.inl (mem_filter.mpr ⟨hlt,((e n).mpr (.inl pn)).resolve_left (fun a => hr n a rep)⟩)
  · exact (np (step n pn)).elim

theorem refute (hE : Energy) (hP : Supply)
    (A : ℕ → Prop) (hu : ∀ n, U n → A n) (hr : ∀ n, A n → ¬ represented n)
    {ι : Type} [Fintype ι] (a b : ι → ℕ) (hb : ∀ i, 0 < b i)
    (S W : Set ℕ) (hs : Sparse S) (hw : Sparse W) :
    ¬ ∀ n, A n ∨ n ∈ S ↔ (∃ i, Ray (a i) (b i) n) ∨ n ∈ W := by
  intro e
  let d := ∏ i, b i
  have hd : 0 < d := Finset.prod_pos fun i _ => hb i
  obtain ⟨c,hc,h⟩ := loss hE hP d hd
  have step : ∀ n, (∃ i, Ray (a i) (b i) n) → ∃ i, Ray (a i) (b i) (n+d) := by
    rintro n ⟨i,j,he⟩
    obtain ⟨t,ht⟩ := (show b i ∣ d from Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    exact ⟨i,j+t,by rw [mul_add,← add_assoc,← he,← ht]⟩
  have hpos : 0 < c/7 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.mp hs).2 _ hpos)
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((tendsto_order.mp hw).2 _ hpos)
  obtain ⟨X,hx,hX⟩ := (h.and (eventually_ge_atTop (N+M+1))).exists
  have low := hx A S W hu hr _ step e
  have pos : 0 < ((2*X+1:ℕ):ℝ) := by positivity
  have h1 := (div_lt_iff₀ pos).mp (hN _ (by omega))
  have h2 := (div_lt_iff₀ pos).mp (hM _ (by omega))
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  push_cast at h1 h2
  nlinarith [mul_le_mul_of_nonneg_left hx1 hc.le]

end Escape
