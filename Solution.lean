/- Copyright 2026 Sven Hardy Benson. AI-assisted. SPDX-License-Identifier: Apache-2.0 -/
module
public import Lower
public import Upper
@[expose] public section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
namespace Orthant
noncomputable section
open scoped Classical

def positiveParts {ι : Type} (F : Finset (ι → ℝ)) : Finset (ι → ℝ) :=
  (F ×ˢ F).image fun p i => max (p.1 i - p.2 i) 0

def sharpOrder (d : ℕ) (a : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ F : Finset (Fin d → ℝ), F.Nonempty →
      c * (F.card : ℝ)^a ≤ ((positiveParts F).card : ℝ)) ∧
    (∀ n : ℕ, 0 < n → ∃ F : Finset (Fin d → ℝ), F.card = n ∧
      (∀ x∈F, ∀ i, ∃ z : ℤ, x i = z) ∧
      ((positiveParts F).card : ℝ) ≤ C * (n : ℝ)^a)

def recursion (r : ℕ → ℝ) : Prop :=
  r 1 = 1 ∧ ∀ d : ℕ, 1 < d →
    IsLeast {x : ℝ | ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p + q = d ∧
      x = (r p + r q)/(1 + r p + r q)} (r d)

open Erdos539Sharp Real
open Erdos539Sharp.Frame
local instance (priority := 10000) pointR (I:Type) : DecidableEq (I→ℝ) := Classical.decEq _
local instance (priority := 10000) pointZ (I:Type) : DecidableEq (I→ℤ) := Classical.decEq _

lemma realization {ι : Type} {d : ℕ} (e : Fin d ≃ ι) (F:Finset (ι→ℤ))
    (n:ℕ) (hn:n≤F.card) :
    ∃ T : Finset (Fin d → ℝ), T.card=n ∧ (∀ x∈T, ∀ i, ∃ z:ℤ,x i=z) ∧
      (positiveParts T).card ≤ (shadow F).card := by
  let g := fun x : ι→ℤ => fun i:Fin d => (x (e i):ℝ)
  have hg : Function.Injective g := by
    intro x y h
    funext i
    have hh := congrFun h (e.symm i)
    simpa [g] using hh
  have hn' : n ≤ (F.image g).card := by rw [Finset.card_image_of_injective _ hg];exact hn
  obtain ⟨T,hT,hc⟩ := Finset.exists_subset_card_eq hn'
  refine ⟨T,hc,?_,?_⟩
  · intro x hx i
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp (hT hx)
    exact ⟨y (e i),rfl⟩
  · have hsub : positiveParts T ⊆ (shadow F).image g := by
      intro w hw
      obtain ⟨⟨x,y⟩,hp,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (hT hx)
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hT hy)
      refine Finset.mem_image.mpr ⟨positive u v,Finset.mem_image.mpr
        ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩,rfl⟩,?_⟩
      funext i
      simp [g,positive]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le

theorem attain (d:ℕ) (hd:0<d) : sharpOrder d (rate d) := by
  obtain ⟨c,_,hc⟩ := lower_uniform d
  obtain ⟨C,hC,hb⟩ := construct d hd
  refine ⟨exp (-c),C,exp_pos _,hC,?_,?_⟩
  · intro F hF
    have hg := hc (Fin d) (by simp)
    rw [Fintype.card_fin] at hg
    obtain ⟨x,hx,hg'⟩ := hg F hF
    have hs : plusLabels F x ⊆ positiveParts F := by
      intro u hu
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩
    have hlt := Real.exp_le_exp.mpr hg'
    unfold lp lnCard at hlt
    rw [Real.exp_log (card_pos_real (plus_nonempty hF x))] at hlt
    rw [rpow_def_of_pos (card_pos_real hF),←exp_add,show -c+log (F.card:ℝ)*rate d =
        rate d*log (F.card:ℝ)-c by ring]
    exact hlt.trans (by exact_mod_cast Finset.card_le_card hs)
  · intro n hn
    have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
    obtain ⟨ι,t,hi,F,hf,hq,_⟩ := hb (log n) (Real.log_nonneg (by exact_mod_cast hn))
    let _ : Fintype ι := t
    rw [exp_log hnr] at hf
    have e : Fin d ≃ ι := (Fintype.equivFinOfCardEq hi).symm
    obtain ⟨T,hT,hz,hp⟩ := realization e F n (by exact_mod_cast hf)
    refine ⟨T,hT,hz,?_⟩
    rw [rpow_def_of_pos hnr,mul_comm (log _)]
    exact (show ((positiveParts T).card:ℝ) ≤ (shadow F).card by exact_mod_cast hp).trans hq

theorem law : recursion rate := by
  refine ⟨by rw [rate,dite_eq_right (by decide)],?_⟩
  intro d hd
  refine ⟨rate_split hd,?_⟩
  rintro _ ⟨p,q,hp,hq,he,rfl⟩
  exact rate_le hp hq he

lemma first_four {r : ℕ → ℝ} (h : recursion r) :
    r 2 = 2/3 ∧ r 3 = 5/8 ∧ r 4 = 4/7 := by
  have h1 := h.1
  have h2 : r 2 = 2/3 := by
    obtain ⟨p,q,hp,hq,hs,he⟩ := (h.2 2 (by decide)).1
    rw [show p=1 by omega,show q=1 by omega,h1] at he
    norm_num at he
    exact he
  have h3 : r 3 = 5/8 := by
    obtain ⟨p,q,hp,hq,hs,he⟩ := (h.2 3 (by decide)).1
    rcases (show p=1 ∧ q=2 ∨ p=2 ∧ q=1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rw [he,h1,h2] <;> norm_num
  refine ⟨h2,h3,le_antisymm ?_ ?_⟩
  · apply (h.2 4 (by decide)).2
    exact ⟨2,2,by decide,by decide,rfl,by rw [h2];norm_num⟩
  · obtain ⟨p,q,hp,hq,hs,he⟩ := (h.2 4 (by decide)).1
    rcases (show p=1 ∧ q=3 ∨ p=2 ∧ q=2 ∨ p=3 ∧ q=1 by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [he] <;> norm_num [h1,h2,h3]

theorem fixed_dimension :
    (∃ r : ℕ → ℝ, recursion r ∧ ∀ d : ℕ, 0 < d → sharpOrder d (r d)) ∧
      sharpOrder 3 (5/8) ∧ sharpOrder 4 (4/7) := by
  have h := first_four law
  exact ⟨⟨rate,law,attain⟩,h.2.1 ▸ attain 3 (by decide),h.2.2 ▸ attain 4 (by decide)⟩

#print axioms fixed_dimension
end
end Orthant
