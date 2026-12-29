/- Copyright 2026 Sven Hardy Benson. AI-assisted. SPDX-License-Identifier: Apache-2.0
Unequal separated suspension without a level coordinate.
Based on Schmitt et al. arXiv:2607.09474, Appendix A. -/
module
public import SharpCore
public import Mathlib.Data.Int.Interval
@[expose] public section
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace Erdos539Sharp.Frame
noncomputable section
open scoped Classical
open Finset
variable {ι κ : Type}

def positive (x y:ι→ℤ) := fun i => max (x i-y i) 0
def shadow (F:Finset (ι→ℤ)) := (F ×ˢ F).image fun p => positive p.1 p.2
def diffs (F:Finset (ι→ℤ)) := (F ×ˢ F).image fun p => p.1-p.2

def stack (M j:ℤ) (x:ι→ℤ) (y:κ→ℤ) : (ι⊕κ)→ℤ :=
  Sum.elim (fun i => x i+j*M) (fun i => y i-j*M)

def layers (K : ℕ) (M:ℤ) (F:Finset (ι→ℤ)) (G:Finset (κ→ℤ)) :=
  ((range K ×ˢ F) ×ˢ G).image (fun z => stack M z.1.1 z.1.2 z.2)

def Sep (M:ℤ) (F:Finset (ι→ℤ)) :=
  ∀ x∈F,∀ y∈F,∀ i, x i-y i < M
theorem exists_coord_bound {ι : Type} [Fintype ι]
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

lemma chooseM [Fintype ι] [Fintype κ] (F:Finset (ι→ℤ)) (G:Finset (κ→ℤ)) :
    ∃ M:ℤ, 0≤M ∧ Sep M F ∧ Sep M G := by
  obtain ⟨a,ha,hf⟩ := exists_coord_bound F
  obtain ⟨b,hb,hg⟩ := exists_coord_bound G
  refine ⟨2*a+2*b,by omega,?_,?_⟩
  · intro x hx y hy i
    have := abs_lt.mp (hf x hx i)
    have := abs_lt.mp (hf y hy i)
    omega
  · intro x hx y hy i
    have := abs_lt.mp (hg x hx i)
    have := abs_lt.mp (hg y hy i)
    omega

lemma rise {M:ℤ} {F:Finset (ι→ℤ)} (hm:0≤M) (hs:Sep M F)
    {x y:ι→ℤ} (hx:x∈F) (hy:y∈F) {j k:ℕ} (h:j<k) (i:ι) :
    x i+j*M < y i+k*M := by
  have hh := mul_le_mul_of_nonneg_right (show (j:ℤ)+1≤k by omega) hm
  rw [add_mul,one_mul] at hh
  have := hs x hx y hy i
  omega

lemma count [Nonempty ι] (K:ℕ) {M:ℤ} (hm:0≤M) (F:Finset (ι→ℤ)) (G:Finset (κ→ℤ))
    (hs:Sep M F) : (layers K M F G).card = K*F.card*G.card := by
  unfold layers
  rw [Finset.card_image_of_injOn,card_product,card_product,card_range]
  rintro ⟨⟨j,x⟩,y⟩ ha ⟨⟨k,u⟩,v⟩ hb he
  change ((j,x),y) ∈ ((range K ×ˢ F) ×ˢ G) at ha
  change ((k,u),v) ∈ ((range K ×ˢ F) ×ˢ G) at hb
  simp only [mem_product] at ha hb
  have hx : x∈F := ha.1.2
  have hu : u∈F := hb.1.2
  have hl (i:ι) : x i + (j:ℤ)*M=u i + (k:ℤ)*M := congrFun he (.inl i)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hj : j=k := by
    rcases lt_trichotomy j k with h|h|h
    · exact False.elim ((rise hm hs hx hu h i).ne (hl i))
    · exact h
    · exact False.elim ((rise hm hs hu hx h i).ne (hl i).symm)
  subst k
  refine Prod.ext (Prod.ext rfl (funext fun a => add_right_cancel (hl a))) (funext fun b => ?_)
  exact sub_left_inj.mp (show y b - (j:ℤ)*M = v b - (j:ℤ)*M from congrFun he (.inr b))

lemma pair_mem {F:Finset (ι→ℤ)} {G:Finset (κ→ℤ)} {K:ℕ} {M:ℤ}
    {z:(ι⊕κ)→ℤ} (hz:z∈layers K M F G) :
    ∃ j:ℕ,j<K ∧ ∃ x∈F,∃ y∈G,stack M j x y=z := by
  obtain ⟨⟨⟨j,x⟩,y⟩,hp,rfl⟩ := mem_image.mp hz
  simp only [mem_product,mem_range] at hp
  exact ⟨j,hp.1.1,x,hp.1.2,y,hp.2,rfl⟩

lemma diff_count (K:ℕ) (M:ℤ) (F:Finset (ι→ℤ)) (G:Finset (κ→ℤ)) :
    (diffs (layers K M F G)).card ≤ (2*K+1)*(diffs F).card*(diffs G).card := by
  let T := (Icc (-(K:ℤ)) (K:ℤ) ×ˢ diffs F) ×ˢ diffs G
  let f := fun z : (ℤ × (ι→ℤ)) × (κ→ℤ) => stack M z.1.1 z.1.2 z.2
  have sub : diffs (layers K M F G) ⊆ T.image f := by
    intro w hw
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hw
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨j,hj,x,hx,y,hy,rfl⟩ := pair_mem ha
    obtain ⟨k,hk,u,hu,v,hv,rfl⟩ := pair_mem hb
    refine mem_image.mpr ⟨(((j:ℤ)-k,x-u),y-v),mem_product.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr (by dsimp; omega),mem_image.mpr ⟨(x,u),mem_product.mpr ⟨hx,hu⟩,rfl⟩⟩,
      mem_image.mpr ⟨(y,v),mem_product.mpr ⟨hy,hv⟩,rfl⟩⟩,?_⟩
    funext i
    cases i <;> simp [f,stack] <;> ring
  refine ((card_le_card sub).trans card_image_le).trans_eq ?_
  have h : (Icc (-(K:ℤ)) (K:ℤ)).card=2*K+1 := by rw [Int.card_Icc];omega
  unfold T
  rw [card_product,card_product,h]
end
end Erdos539Sharp.Frame
