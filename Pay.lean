/- Copyright 2026 Sven Hardy Benson. AI-assisted. SPDX-License-Identifier: Apache-2.0 -/
module
public import Join
@[expose] public section
set_option maxHeartbeats 1500000
namespace Erdos539Sharp.Frame
noncomputable section
open scoped Classical
open Finset
variable {ι κ : Type}

lemma shadow_count (K:ℕ) {M:ℤ} (hm:0≤M) (F:Finset (ι→ℤ)) (G:Finset (κ→ℤ))
    (hf:Sep M F) (hg:Sep M G) :
    (shadow (layers K M F G)).card ≤ (shadow F).card*(shadow G).card +
      K*(diffs F).card + K*(diffs G).card := by
  let E := (shadow F ×ˢ shadow G).image fun p => Sum.elim p.1 p.2
  let L := (range K ×ˢ diffs F).image fun p =>
    Sum.elim (fun i => p.2 i + (p.1:ℤ)*M) (fun _ : κ => (0:ℤ))
  let R := (range K ×ˢ diffs G).image fun p =>
    Sum.elim (fun _ : ι => (0:ℤ)) (fun i => p.2 i + (p.1:ℤ)*M)
  have sub : shadow (layers K M F G) ⊆ E ∪ L ∪ R := by
    intro w hw
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hw
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨j,hj,x,hx,y,hy,rfl⟩ := pair_mem ha
    obtain ⟨k,hk,u,hu,v,hv,rfl⟩ := pair_mem hb
    rcases lt_trichotomy j k with h|h|h
    · refine mem_union_right _ (mem_image.mpr ⟨(k-j,y-v),mem_product.mpr
        ⟨mem_range.mpr (show k-j<K by omega),mem_image.mpr ⟨(y,v),mem_product.mpr ⟨hy,hv⟩,rfl⟩⟩,?_⟩)
      funext i
      cases i with
      | inl i =>
        have ht := rise hm hf hx hu h i
        simp only [positive,stack,Sum.elim_inl,max_eq_right (sub_nonpos.mpr ht.le)]
      | inr i =>
        have ht := rise hm hg hv hy h i
        simp only [positive,stack,Sum.elim_inr,Pi.sub_apply,Nat.cast_sub h.le]
        rw [max_eq_left (by linarith)]
        ring
    · subst k
      refine mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨(positive x u,positive y v),mem_product.mpr
          ⟨mem_image.mpr ⟨(x,u),mem_product.mpr ⟨hx,hu⟩,rfl⟩,
            mem_image.mpr ⟨(y,v),mem_product.mpr ⟨hy,hv⟩,rfl⟩⟩,?_⟩))
      funext i
      cases i <;> simp [positive,stack]
    · refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(j-k,x-u),mem_product.mpr
        ⟨mem_range.mpr (show j-k<K by omega),mem_image.mpr ⟨(x,u),mem_product.mpr ⟨hx,hu⟩,rfl⟩⟩,?_⟩))
      funext i
      cases i with
      | inl i =>
        have ht := rise hm hf hu hx h i
        simp only [positive,stack,Sum.elim_inl,Pi.sub_apply,Nat.cast_sub h.le]
        rw [max_eq_left (by linarith)]
        ring
      | inr i =>
        have ht := rise hm hg hy hv h i
        simp only [positive,stack,Sum.elim_inr]
        rw [max_eq_right (by linarith)]
  have he : E.card ≤ (shadow F).card*(shadow G).card :=
    card_image_le.trans_eq (card_product _ _)
  have hl : L.card ≤ K*(diffs F).card := by
    exact card_image_le.trans_eq (by rw [card_product,card_range])
  have hr : R.card ≤ K*(diffs G).card := by
    exact card_image_le.trans_eq (by rw [card_product,card_range])
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add he hl)) hr))
end
end Erdos539Sharp.Frame
