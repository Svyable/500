/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import OverloadExact

open scoped BigOperators
open Finset
namespace Erdos278.Overload

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

def crowded (f : ι → ρ) : Finset ι :=
  univ.filter (fun i => 2 ≤ (fiber f (f i)).card)

omit [DecidableEq ι] in
theorem crowded_count (f : ι → ρ) :
    (crowded f).card = ∑ y : ρ, if 2 ≤ (fiber f y).card then (fiber f y).card else 0 := by
  classical
  unfold crowded
  rw [Finset.card_filter]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := univ)
    (fun _ _ => mem_univ _) (fun i => if 2 ≤ (fiber f (f i)).card then (1:ℕ) else 0)]
  apply sum_congr rfl
  intro y _
  change (∑ i ∈ fiber f y, if 2 ≤ (fiber f (f i)).card then (1:ℕ) else 0) = _
  have hh : (∑ i ∈ fiber f y, if 2 ≤ (fiber f (f i)).card then (1:ℕ) else 0) =
      ∑ _i ∈ fiber f y, if 2 ≤ (fiber f y).card then (1:ℕ) else 0 := by
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  rw [hh]
  split <;> simp

omit [Fintype ρ] [DecidableEq ι] in
theorem nonempty_fiber_of_surj (f : ι → ρ) (hf : Function.Surjective f) (y : ρ) :
    (fiber f y).Nonempty := by
  obtain ⟨x,hx⟩ := hf y
  exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩

omit [DecidableEq ι] in
/-- At most 2k labels can occur in nonsingleton fibers if n=p+k and all p
fibers are filled. No distributional assumptions on weights. -/
theorem crowded_bound (f : ι → ρ) (hf : Function.Surjective f) (k : ℕ)
    (hk : Fintype.card ι = Fintype.card ρ + k) : (crowded f).card ≤ 2*k := by
  classical
  have h (y : ρ) : (if 2 ≤ (fiber f y).card then (fiber f y).card else 0) + 2 ≤
      2 * (fiber f y).card := by
    have hn := card_pos.mpr (nonempty_fiber_of_surj f hf y)
    split <;> omega
  have hsum : (∑ y : ρ, ((if 2 ≤ (fiber f y).card then (fiber f y).card else 0) + 2)) ≤
      ∑ y : ρ, 2 * (fiber f y).card := sum_le_sum (fun _ _ => h _)
  rw [sum_add_distrib,← crowded_count,← Finset.mul_sum,sum_fiber_card] at hsum
  simp at hsum
  omega

omit [Fintype ι] in
theorem prod_complement_lt_one {w : ι → ℚ} (hw : ∀ i, 0 < w i ∧ w i ≤ 1)
    {s : Finset ι} (hs : s.Nonempty) : (∏ i ∈ s, (1-w i)) < 1 := by
  classical
  obtain ⟨i,hi⟩ := hs
  rw [← Finset.insert_erase hi,Finset.prod_insert (notMem_erase _ _)]
  have hprod : (∏ j ∈ s.erase i, (1-w j)) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr (hw j).2)
      (fun j _ => by linarith [(hw j).1])
  calc
    _ ≤ 1-w i := mul_le_of_le_one_right (sub_nonneg.mpr (hw i).2) hprod
    _ < 1 := by linarith [(hw i).1]

omit [Fintype ι] in
theorem strict_loss_insert {w : ι → ℚ} (hw : ∀ i, 0 < w i ∧ w i ≤ 1)
    {s : Finset ι} {a : ι} (ha : a ∉ s) (hs : s.Nonempty) :
    loss w s < loss w (insert a s) := by
  rw [loss_insert_delta w s a ha]
  linarith [mul_pos (hw a).1 (sub_pos.mpr (prod_complement_lt_one hw hs))]

omit [Fintype ι] in
theorem smaller_insert {w : ι → ℚ} (hw : ∀ i, 0 < w i ∧ w i ≤ 1)
    {s : Finset ι} {a b : ι} (ha : a ∉ s) (hb : b ∉ s)
    (hs : s.Nonempty) (hab : w a < w b) :
    loss w (insert a s) < loss w (insert b s) := by
  rw [loss_insert_delta _ _ _ ha,loss_insert_delta _ _ _ hb]
  linarith [mul_lt_mul_of_pos_right hab (sub_pos.mpr (prod_complement_lt_one hw hs))]

omit [DecidableEq ι] in
theorem collision_of_empty (f : ι → ρ) (hcount : Fintype.card ρ ≤ Fintype.card ι)
    (z : ρ) (hz : fiber f z = ∅) : ∃ y, 2 ≤ (fiber f y).card := by
  classical
  by_contra! h
  have hsum : (∑ y : ρ, (fiber f y).card) ≤ ∑ y : ρ, if y = z then 0 else 1 := by
    apply sum_le_sum
    intro y _
    by_cases hy : y = z
    · subst y; simp [hz]
    · simp [hy]; have hh := h y; omega
  rw [sum_fiber_card] at hsum
  have hsum' : (∑ y : ρ, if y = z then (0:ℕ) else 1) < Fintype.card ρ := by
    have h : (∑ y : ρ, if y = z then (0:ℕ) else 1) < ∑ _y : ρ, 1 := by
      apply sum_lt_sum
      · intro y _; split <;> omega
      · exact ⟨z,mem_univ _,by simp⟩
    simpa using h
  omega

/-- An empty fiber can be filled from a doubleton or larger fiber, strictly
reducing total overlap loss. -/
theorem fill_empty_strict (w : ι → ℚ) (hw : ∀ i, 0 < w i ∧ w i ≤ 1)
    (f : ι → ρ) (y z : ρ) (hy : 2 ≤ (fiber f y).card)
    (hz : fiber f z = ∅) :
    ∃ g : ι → ρ, totalLoss w g < totalLoss w f := by
  classical
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (fiber f y).card)
  have hiy := (mem_filter.mp hi).2
  have hyz : y ≠ z := by intro e; rw [e,hz] at hi; exact notMem_empty _ hi
  let g := Function.update f i z
  have hgy : fiber g y = (fiber f y).erase i := by
    ext a
    by_cases ha : a = i
    · subst a; simp [fiber,g,hyz.symm]
    · simp [fiber,g,ha]
  have hgz : fiber g z = {i} := by
    ext a
    by_cases ha : a = i
    · subst a; simp [fiber,g]
    · have hn : f a ≠ z := by
        intro h
        have ha' : a ∈ fiber f z := mem_filter.mpr ⟨mem_univ _,h⟩
        rw [hz] at ha'
        exact notMem_empty _ ha'
      simp [fiber,g,ha,hn]
  have hother (v : ρ) (hvy : v ≠ y) (hvz : v ≠ z) :
      fiber g v = fiber f v := by
    ext a
    by_cases ha : a = i
    · subst a; simp [fiber,g,hiy,hvy.symm,hvz.symm]
    · simp [fiber,g,ha]
  have hn : ((fiber f y).erase i).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem hi]
    omega
  have hstrict := strict_loss_insert hw (notMem_erase i (fiber f y)) hn
  rw [insert_erase hi,← hgy] at hstrict
  refine ⟨g,?_⟩
  apply sum_lt_sum
  · intro v _
    by_cases hvy : v = y
    · subst v; exact hstrict.le
    · by_cases hvz : v = z
      · subst v; simp [hgz,hz]
      · rw [hother v hvy hvz]
  · exact ⟨y,mem_univ _,hstrict⟩

theorem optimal_surjective (w : ι → ℚ) (hw : ∀ i, 0 < w i ∧ w i ≤ 1)
    (f : ι → ρ) (hcount : Fintype.card ρ ≤ Fintype.card ι)
    (hopt : ∀ g : ι → ρ, totalLoss w f ≤ totalLoss w g) :
    Function.Surjective f := by
  classical
  intro z
  by_contra h
  have hz : fiber f z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact h ⟨i,(mem_filter.mp hi).2⟩
  obtain ⟨y,hy⟩ := collision_of_empty f hcount z hz
  obtain ⟨g,hg⟩ := fill_empty_strict w hw f y z hy hz
  exact (not_lt_of_ge (hopt g)) hg

/-- Swapping a lighter singleton into a crowded fiber strictly improves
coverage; exact assignment transport rather than an assumed reordering. -/
theorem swap_singleton_strict (w : ι → ℚ) (hw : ∀ i, 0 < w i ∧ w i ≤ 1)
    (f : ι → ρ) (a b : ι)
    (ha : fiber f (f a) = {a}) (hb : 2 ≤ (fiber f (f b)).card)
    (hab : w a < w b) :
    ∃ g : ι → ρ, totalLoss w g < totalLoss w f := by
  classical
  have hne : f a ≠ f b := by intro h; rw [← h,ha] at hb; simp at hb
  have hab' : a ≠ b := fun e => hne (congrArg f e)
  have hfa (i : ι) : f i = f a ↔ i = a := by
    have hh : i ∈ fiber f (f a) ↔ i = a := by rw [ha,mem_singleton]
    simpa [fiber] using hh
  let g := fun i => if i = a then f b else if i = b then f a else f i
  have hga : fiber g (f a) = {b} := by
    ext i
    by_cases hia : i = a
    · subst i; simp [fiber,g,hne.symm,hab']
    · by_cases hib : i = b
      · subst i; simp [fiber,g,hab'.symm]
      · simp [fiber,g,hia,hib,hfa]
  have hgb : fiber g (f b) = insert a ((fiber f (f b)).erase b) := by
    ext i
    by_cases hia : i = a
    · subst i; simp [fiber,g]
    · by_cases hib : i = b
      · subst i; simp [fiber,g,hab'.symm,hne]
      · simp [fiber,g,hia,hib]
  have hother (y : ρ) (hya : y ≠ f a) (hyb : y ≠ f b) :
      fiber g y = fiber f y := by
    ext i
    by_cases hia : i = a
    · subst i; simp [fiber,g,hya.symm,hyb.symm]
    · by_cases hib : i = b
      · subst i; simp [fiber,g,hab'.symm,hya.symm,hyb.symm]
      · simp [fiber,g,hia,hib]
  have hbmem : b ∈ fiber f (f b) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hnb : ((fiber f (f b)).erase b).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem hbmem]
    omega
  have hna : a ∉ (fiber f (f b)).erase b := by
    intro hh
    exact hne ((mem_filter.mp (mem_of_mem_erase hh)).2)
  have hstrict := smaller_insert hw hna (notMem_erase b (fiber f (f b))) hnb hab
  rw [insert_erase hbmem,← hgb] at hstrict
  refine ⟨g,?_⟩
  apply sum_lt_sum
  · intro y _
    by_cases hyb : y = f b
    · subst y; exact hstrict.le
    · by_cases hya : y = f a
      · subst y; simp [hga,ha]
      · rw [hother y hya hyb]
  · exact ⟨f b,mem_univ _,hstrict⟩

/-- Every strictly lighter label than a crowded label is also crowded at
an optimum with positive weights. -/
theorem optimum_crowded_downward (w : ι → ℚ)
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (f : ι → ρ)
    (hopt : ∀ g : ι → ρ, totalLoss w f ≤ totalLoss w g)
    {a b : ι} (hb : b ∈ crowded f) (hab : w a < w b) :
    a ∈ crowded f := by
  classical
  by_contra h
  have hlow : (fiber f (f a)).card ≤ 1 := by
    have hh : ¬ 2 ≤ (fiber f (f a)).card := by
      intro hh; exact h (mem_filter.mpr ⟨mem_univ _,hh⟩)
    omega
  have ha : a ∈ fiber f (f a) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hc : fiber f (f a) = {a} := by
    symm
    apply eq_of_subset_of_card_le
    · exact singleton_subset_iff.mpr ha
    · simpa using hlow
  obtain ⟨g,hg⟩ := swap_singleton_strict w hw f a b hc (mem_filter.mp hb).2 hab
  exact (not_lt_of_ge (hopt g)) hg

/-- At any optimum with strictly increasing positive weights, only the first
2k labels can participate in overlaps. Hence a fixed-excess search need only
consider partitions of these few lightest labels. -/
theorem optimum_collision_kernel {p k : ℕ} (w : Fin (p+k) → ℚ)
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (hs : StrictMono w)
    (f : Fin (p+k) → Fin p)
    (hopt : ∀ g : Fin (p+k) → Fin p, totalLoss w f ≤ totalLoss w g) :
    Function.Surjective f ∧ ∀ i ∈ crowded f, i.val < 2*k := by
  classical
  have hsurj := optimal_surjective w hw f (by simp) hopt
  have hcap := crowded_bound f hsurj k (by simp)
  refine ⟨hsurj,?_⟩
  intro i hi
  have hbelow : ∀ j : Fin (i.val+1), (⟨j.val,by have := j.isLt; omega⟩ : Fin (p+k)) ∈ crowded f := by
    intro j
    let t : Fin (p+k) := ⟨j.val,by have := j.isLt; omega⟩
    by_cases h : t = i
    · simpa [t,h] using hi
    · have ht : t < i := by
        have hne : t.val ≠ i.val := fun e => h (Fin.ext e)
        have ht' : t.val = j.val := rfl
        omega
      exact optimum_crowded_downward w hw f hopt hi (hs ht)
  have hinj : Function.Injective (fun j : Fin (i.val+1) =>
      (⟨j.val,by have := j.isLt; omega⟩ : Fin (p+k))) := by
    intro a b h
    exact Fin.ext (congrArg (fun v : Fin (p+k) => v.val) h)
  have hsize := Fintype.card_le_of_injective
    (fun j : Fin (i.val+1) => (⟨⟨j.val,by have := j.isLt; omega⟩,hbelow j⟩ : ↥(crowded f)))
    (fun a b h => hinj (congrArg Subtype.val h))
  simp at hsize
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem loss_small (w : ι → ℚ) (s : Finset ι) (hs : s.card ≤ 1) :
    loss w s = 0 := by
  by_cases h : s.card = 0
  · rw [card_eq_zero.mp h,loss_empty]
  · have h' : s.card = 1 := by omega
    obtain ⟨a,rfl⟩ := card_eq_one.mp h'
    exact loss_singleton w a

def kernelPrefix (p k : ℕ) : Finset (Fin (p+k)) :=
  univ.filter (fun i => i.val < 2*k)

/-- All overlap loss at an optimum is computed entirely from the collision
kernel: removing all labels outside the first 2k leaves the score unchanged. -/
theorem optimum_collision_score {p k : ℕ} (w : Fin (p+k) → ℚ)
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (hs : StrictMono w)
    (f : Fin (p+k) → Fin p)
    (hopt : ∀ g : Fin (p+k) → Fin p, totalLoss w f ≤ totalLoss w g) :
    totalLoss w f = ∑ y : Fin p, loss w (fiber f y ∩ kernelPrefix p k) := by
  classical
  have hkernel := (optimum_collision_kernel w hw hs f hopt).2
  unfold totalLoss
  apply sum_congr rfl
  intro y _
  by_cases hlarge : 2 ≤ (fiber f y).card
  · have hsub : fiber f y ⊆ kernelPrefix p k := by
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _, hkernel i ?_⟩
      exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hi).2]; exact hlarge⟩
    rw [inter_eq_left.mpr hsub]
  · have hsmall : (fiber f y).card ≤ 1 := by omega
    have hsmall' : (fiber f y ∩ kernelPrefix p k).card ≤ 1 :=
      (card_le_card inter_subset_left).trans hsmall
    rw [loss_small w _ hsmall,loss_small w _ hsmall']

/-- At least one exact optimum exists, and every one is captured by the
2k-label collision kernel for strictly increasing positive weights. -/
theorem exists_optimum_collision_kernel {p k : ℕ} (hp : 0 < p) (w : Fin (p+k) → ℚ)
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (hs : StrictMono w) :
    ∃ f : Fin (p+k) → Fin p,
      (∀ g : Fin (p+k) → Fin p, totalLoss w f ≤ totalLoss w g) ∧
      Function.Surjective f ∧
      (∀ i ∈ crowded f, i.val < 2*k) ∧
      totalLoss w f = ∑ y : Fin p, loss w (fiber f y ∩ kernelPrefix p k) := by
  classical
  obtain ⟨f,_,hf⟩ := exists_min_image (univ : Finset (Fin (p+k) → Fin p))
    (totalLoss w) ⟨fun _ => ⟨0,hp⟩,mem_univ _⟩
  have hopt (g : Fin (p+k) → Fin p) : totalLoss w f ≤ totalLoss w g :=
    hf g (mem_univ _)
  have h := optimum_collision_kernel w hw hs f hopt
  exact ⟨f,hopt,h.1,h.2,optimum_collision_score w hw hs f hopt⟩

/-- The first 2k labels occupy at most k fibers at an optimum. All other
fibers are singleton and disjoint from this kernel. -/
theorem optimum_kernel_fibers {p k : ℕ} (w : Fin (p+k) → ℚ)
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (hs : StrictMono w)
    (f : Fin (p+k) → Fin p)
    (hopt : ∀ g : Fin (p+k) → Fin p, totalLoss w f ≤ totalLoss w g) :
    ((kernelPrefix p k).image f).card ≤ k := by
  classical
  let S := kernelPrefix p k
  let T := (univ : Finset (Fin (p+k))) \ S
  have hkernel := optimum_collision_kernel w hw hs f hopt
  have hsingle (i : Fin (p+k)) (hi : i ∈ T) : fiber f (f i) = {i} := by
    have hno : i ∉ crowded f := by
      intro hc
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,hkernel.2 i hc⟩)
    have hc : (fiber f (f i)).card ≤ 1 := by
      by_contra! h
      exact hno (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    symm
    apply eq_of_subset_of_card_le
    · exact singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    · simpa using hc
  have hinj : (T : Set (Fin (p+k))).InjOn f := by
    intro a ha b _ hab
    have hb : b ∈ fiber f (f a) := mem_filter.mpr ⟨mem_univ _,hab.symm⟩
    rw [hsingle a ha,mem_singleton] at hb
    exact hb.symm
  have hdis : Disjoint (S.image f) (T.image f) := by
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨a,ha,ha'⟩ := mem_image.mp hy
    obtain ⟨b,hb,hb'⟩ := mem_image.mp hz
    have hba : a ∈ fiber f (f b) := mem_filter.mpr ⟨mem_univ _,ha'.trans hb'.symm⟩
    rw [hsingle b hb,mem_singleton] at hba
    exact (mem_sdiff.mp hb).2 (hba ▸ ha)
  have hu : S.image f ∪ T.image f = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨i,rfl⟩ := hkernel.1 y
    by_cases hi : i ∈ S
    · exact mem_union_left _ (mem_image_of_mem f hi)
    · exact mem_union_right _ (mem_image_of_mem f (mem_sdiff.mpr ⟨mem_univ _,hi⟩))
  have hcard := card_union_of_disjoint hdis
  rw [hu,card_univ,Fintype.card_fin,card_image_of_injOn hinj] at hcard
  have hT : T.card = p+k-S.card := by simp [T,card_sdiff_of_subset (subset_univ S)]
  have hS : S.card ≤ 2*k := by
    have hh : S.image Fin.val ⊆ range (2*k) := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (mem_filter.mp hi).2
    have hc := card_le_card hh
    rwa [card_image_of_injective S Fin.val_injective,card_range] at hc
  have hSub : S.card ≤ p+k := by simpa using card_le_card (subset_univ S)
  change (S.image f).card ≤ k
  omega

#print axioms crowded_bound
#print axioms optimal_surjective
#print axioms swap_singleton_strict
#print axioms optimum_collision_kernel
#print axioms optimum_collision_score
#print axioms optimum_kernel_fibers
#print axioms exists_optimum_collision_kernel
end Erdos278.Overload
