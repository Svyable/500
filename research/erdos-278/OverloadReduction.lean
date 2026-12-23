/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import OverloadKernel

open scoped BigOperators
open Finset
namespace Erdos278.Overload

variable {p k : ℕ}

def prefixEmbedding (hkp : k ≤ p) : Fin (2*k) ↪ Fin (p+k) where
  toFun i := ⟨i.val,by omega⟩
  inj' a b h := Fin.ext (congrArg (fun x : Fin (p+k) => x.val) h)

def colorEmbedding (hkp : k ≤ p) : Fin k ↪ Fin p where
  toFun i := ⟨i.val,by omega⟩
  inj' a b h := Fin.ext (congrArg (fun x : Fin p => x.val) h)

theorem prefixEmbedding_mem (hkp : k ≤ p) (i : Fin (2*k)) :
    prefixEmbedding hkp i ∈ kernelPrefix p k :=
  mem_filter.mpr ⟨mem_univ _,i.isLt⟩

theorem prefixEmbedding_range (hkp : k ≤ p) (i : Fin (p+k)) :
    i ∈ kernelPrefix p k ↔ ∃ j : Fin (2*k), prefixEmbedding hkp j = i := by
  constructor
  · intro h
    exact ⟨⟨i.val,(mem_filter.mp h).2⟩,Fin.ext rfl⟩
  · rintro ⟨j,rfl⟩
    exact prefixEmbedding_mem hkp j

theorem loss_map {ι κ : Type*} [DecidableEq κ] [DecidableEq ι]
    (w : κ → ℚ) (e : ι ↪ κ) (s : Finset ι) :
    loss w (s.map e) = loss (w ∘ e) s := by
  simp [loss,Finset.sum_map,Finset.prod_map]

/-- Every optimal assignment compresses to a k-color assignment of the
2k lightest labels with precisely the same overlap loss. -/
theorem compress_optimum (hkp : k ≤ p) (w : Fin (p+k) → ℚ)
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (hs : StrictMono w)
    (f : Fin (p+k) → Fin p)
    (hopt : ∀ g : Fin (p+k) → Fin p, totalLoss w f ≤ totalLoss w g) :
    ∃ g : Fin (2*k) → Fin k, totalLoss (w ∘ prefixEmbedding hkp) g = totalLoss w f := by
  classical
  let S := kernelPrefix p k
  let Q := S.image f
  have hc : Fintype.card ↥Q ≤ Fintype.card (Fin k) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact optimum_kernel_fibers w hw hs f hopt
  obtain ⟨E⟩ := Function.Embedding.nonempty_of_card_le hc
  let A := prefixEmbedding hkp
  have hQA (i : Fin (2*k)) : f (A i) ∈ Q :=
    mem_image_of_mem f (prefixEmbedding_mem hkp i)
  let g (i : Fin (2*k)) : Fin k := E ⟨f (A i), hQA i⟩
  have hmap (y : ↥Q) : (fiber g (E y)).map A = fiber f y.val ∩ S := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      have he : E ⟨f (A i),hQA i⟩ = E y := (mem_filter.mp hi).2
      have he' := congrArg Subtype.val (E.injective he)
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he'⟩,prefixEmbedding_mem hkp i⟩
    · intro hx
      have hx1 := (mem_filter.mp (mem_inter.mp hx).1).2
      obtain ⟨i,hi⟩ := (prefixEmbedding_range hkp x).mp (mem_inter.mp hx).2
      change A i = x at hi
      refine mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,hi⟩
      change E ⟨f (A i),hQA i⟩ = E y
      congr 1
      exact Subtype.ext ((congrArg f hi).trans hx1)
  have hempty (z : Fin k) (hz : z ∉ (univ : Finset ↥Q).map E) :
      fiber g z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hz (mem_map.mpr ⟨⟨f (A i),hQA i⟩,mem_univ _,(mem_filter.mp hi).2⟩)
  have hmiss (y : Fin p) (hy : y ∉ Q) : fiber f y ∩ S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hy (mem_image.mpr ⟨i,(mem_inter.mp hi).2,(mem_filter.mp (mem_inter.mp hi).1).2⟩)
  refine ⟨g,?_⟩
  calc
    totalLoss (w ∘ A) g =
        ∑ z ∈ (univ : Finset ↥Q).map E, loss (w ∘ A) (fiber g z) := by
      unfold totalLoss
      symm
      apply sum_subset (subset_univ _)
      intro z _ hz
      rw [hempty z hz,loss_empty]
    _ = ∑ y : ↥Q, loss (w ∘ A) (fiber g (E y)) := Finset.sum_map _ _ _
    _ = ∑ y : ↥Q, loss w (fiber f y.val ∩ S) := by
      apply sum_congr rfl
      intro y _
      rw [← hmap y, loss_map]
    _ = ∑ y ∈ Q, loss w (fiber f y ∩ S) := by rw [← Finset.sum_attach Q]; rfl
    _ = ∑ y : Fin p, loss w (fiber f y ∩ S) := by
      apply sum_subset (subset_univ _)
      intro y _ hy
      rw [hmiss y hy,loss_empty]
    _ = totalLoss w f := (optimum_collision_score w hw hs f hopt).symm

/-- Conversely, any assignment of just the 2k lightest items to k fibers
lifts to the original p+k items, assigning the others to distinct new
singleton fibers. Its score is unchanged. -/
theorem extend_kernel (hkp : k ≤ p) (w : Fin (p+k) → ℚ)
    (g : Fin (2*k) → Fin k) :
    ∃ f : Fin (p+k) → Fin p, totalLoss w f = totalLoss (w ∘ prefixEmbedding hkp) g := by
  classical
  let A := prefixEmbedding hkp
  let E := colorEmbedding hkp
  let f (i : Fin (p+k)) : Fin p :=
    if h : i.val < 2*k then E (g ⟨i.val,h⟩)
    else ⟨i.val-k,by omega⟩
  have hmap (y : Fin k) : fiber f (E y) = (fiber g y).map A := by
    ext x
    constructor
    · intro hx
      have hh := (mem_filter.mp hx).2
      by_cases h : x.val < 2*k
      · refine mem_map.mpr ⟨⟨x.val,h⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,Fin.ext rfl⟩
        have hh' : E (g ⟨x.val,h⟩) = E y := by simpa [f,h] using hh
        exact E.injective hh'
      · have hh' : (x.val-k) = y.val := by
          have hv := congrArg Fin.val hh
          simp only [f,dite_eq_right h] at hv
          exact hv
        omega
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      have hg := (mem_filter.mp hi).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      simp only [f]
      rw [dite_eq_left (show (A i).val < 2*k from i.isLt)]
      exact congrArg E hg
  have hsingle (y : Fin p) (hy : y ∉ (univ : Finset (Fin k)).map E) :
      loss w (fiber f y) = 0 := by
    have hge : k ≤ y.val := by
      by_contra! h
      exact hy (mem_map.mpr ⟨⟨y.val,h⟩,mem_univ _,Fin.ext rfl⟩)
    have heq : fiber f y = {⟨y.val+k,by omega⟩} := by
      ext i
      simp only [fiber,mem_filter,mem_univ,true_and,mem_singleton,Fin.ext_iff]
      by_cases h : i.val < 2*k
      · have hlt : (g ⟨i.val,h⟩).val < k := (g ⟨i.val,h⟩).isLt
        simp only [f,dite_eq_left h]
        change (g ⟨i.val,h⟩).val = y.val ↔ i.val = y.val+k
        omega
      · simp only [f,dite_eq_right h]
        omega
    rw [heq,loss_singleton]
  refine ⟨f,?_⟩
  calc
    totalLoss w f = ∑ y ∈ (univ : Finset (Fin k)).map E, loss w (fiber f y) := by
      unfold totalLoss
      symm
      exact sum_subset (subset_univ _) (fun y _ hy => hsingle y hy)
    _ = ∑ y : Fin k, loss w (fiber f (E y)) := sum_map _ _ _
    _ = totalLoss (w ∘ A) g := by
      unfold totalLoss
      apply sum_congr rfl
      intro y _
      rw [hmap,loss_map]

/-- Exact parameterized reduction: with k excess items and p≥k,
the original p+k-item problem and the 2k-item k-fiber problem have
the same minimum overlap loss. The small search is independent of p.
Both optimal assignments and both lift directions are proved. -/
theorem exact_collision_reduction (hp : 0 < p) (hkp : k ≤ p)
    (w : Fin (p+k) → ℚ) (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (hs : StrictMono w) :
    ∃ f : Fin (p+k) → Fin p, ∃ g : Fin (2*k) → Fin k,
      (∀ f' : Fin (p+k) → Fin p, totalLoss w f ≤ totalLoss w f') ∧
      (∀ g' : Fin (2*k) → Fin k, totalLoss (w ∘ prefixEmbedding hkp) g ≤
        totalLoss (w ∘ prefixEmbedding hkp) g') ∧
      totalLoss w f = totalLoss (w ∘ prefixEmbedding hkp) g := by
  obtain ⟨f,hf,_,_,_⟩ := exists_optimum_collision_kernel hp w hw hs
  obtain ⟨g,hg⟩ := compress_optimum hkp w hw hs f hf
  refine ⟨f,g,hf,?_,hg.symm⟩
  intro g'
  obtain ⟨f',hf'⟩ := extend_kernel hkp w g'
  rw [hg,← hf']
  exact hf f'

#print axioms compress_optimum
#print axioms extend_kernel
#print axioms exact_collision_reduction
end Erdos278.Overload
