/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import OverloadDominantAnchor

namespace Erdos278.Overload

open Finset
open scoped BigOperators Classical
open Filter Topology
open CongruenceCovering Erdos278.CapacityNaturalDensity

variable {p n : ℕ}

/-- Exact improvement test for moving one label across fibers. -/
theorem dominant_move_strict (w : Fin n → ℚ)
    (hw : ∀ i, 0 < w i) (f : Fin n → Fin p)
    (i : Fin n) (z : Fin p) (hyz : f i ≠ z)
    (hprod : (∏ j ∈ (fiber f (f i)).erase i, (1-w j)) <
      ∏ j ∈ fiber f z, (1-w j)) :
    ∃ g : Fin n → Fin p, totalLoss w g < totalLoss w f := by
  classical
  let g := Function.update f i z
  have hi : i ∈ fiber f (f i) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hz : i ∉ fiber f z := by simp [fiber,hyz]
  have hgy : fiber g (f i) = (fiber f (f i)).erase i := by
    ext j
    by_cases hj : j = i
    · subst j; simp [fiber,g,hyz.symm]
    · simp [fiber,g,hj]
  have hgz : fiber g z = insert i (fiber f z) := by
    ext j
    by_cases hj : j = i
    · subst j; simp [fiber,g]
    · simp [fiber,g,hj]
  have hother (v : Fin p) (hv1 : v ≠ f i) (hv2 : v ≠ z) :
      fiber g v = fiber f v := by
    ext j
    by_cases hj : j = i
    · subst j; simp [fiber,g,hv1.symm,hv2.symm]
    · simp [fiber,g,hj]
  have hsource := loss_insert_delta w ((fiber f (f i)).erase i) i (notMem_erase _ _)
  rw [insert_erase hi] at hsource
  have htarget := loss_insert_delta w (fiber f z) i hz
  have hstrict : loss w (fiber g (f i)) + loss w (fiber g z) <
      loss w (fiber f (f i)) + loss w (fiber f z) := by
    rw [hgy,hgz,hsource,htarget]
    linarith [mul_lt_mul_of_pos_left hprod (hw i)]
  have hsplit (F : Fin p → ℚ) : (∑ v, F v) =
      F (f i) + F z + ∑ v ∈ (univ.erase (f i)).erase z, F v := by
    have h1 := sum_erase_add univ F (mem_univ (f i))
    have h2 := sum_erase_add (univ.erase (f i)) F
      (mem_erase.mpr ⟨hyz.symm,mem_univ _⟩)
    linarith
  have hrest : (∑ v ∈ (univ.erase (f i)).erase z, loss w (fiber g v)) =
      ∑ v ∈ (univ.erase (f i)).erase z, loss w (fiber f v) := by
    apply sum_congr rfl
    intro v hv
    rw [hother v (mem_erase.mp (mem_of_mem_erase hv)).1 (mem_erase.mp hv).1]
  refine ⟨g,?_⟩
  unfold totalLoss
  rw [hsplit (fun v => loss w (fiber g v)),hsplit (fun v => loss w (fiber f v)),hrest]
  linarith

/-- For p-1 strictly dominant anchors, any overlap-minimizing assignment
keeps them all isolated. The remaining fiber holds the entire tail. -/
theorem dominant_anchors_loss {p n : ℕ} (hp : 0 < p)
    (w : Fin n → ℚ) (hw : ∀ i, 0 < w i ∧ w i < 1)
    (H : Finset (Fin n)) (hc : H.card+1 = p)
    (hdom : ∀ a ∈ H, 1-w a < ∏ i ∈ univ \ H, (1-w i)) :
    ∃ f : Fin n → Fin p, (∀ g : Fin n → Fin p, totalLoss w f ≤ totalLoss w g) ∧
      totalLoss w f = loss w (univ \ H) := by
  classical
  obtain ⟨f,_,hf⟩ := exists_min_image (univ : Finset (Fin n → Fin p))
    (totalLoss w) ⟨fun _ => ⟨0,hp⟩,mem_univ _⟩
  have hopt (g : Fin n → Fin p) := hf g (mem_univ _)
  have hnot : H.image f ≠ univ := by
    intro he
    have hle : (H.image f).card ≤ H.card := card_image_le
    rw [he,card_univ,Fintype.card_fin] at hle
    omega
  obtain ⟨z,hz⟩ : ∃ z : Fin p, z ∉ H.image f := by
    by_contra! h
    exact hnot (eq_univ_of_forall h)
  have hzsub : fiber f z ⊆ univ \ H := by
    intro j hj
    exact mem_sdiff.mpr ⟨mem_univ _, fun ha =>
      hz (mem_image.mpr ⟨j,ha,(mem_filter.mp hj).2⟩)⟩
  have hqn (j : Fin n) : 0 ≤ 1-w j := by linarith [(hw j).2]
  have hql (j : Fin n) : 1-w j ≤ 1 := by linarith [(hw j).1]
  have htail := Finset.prod_le_prod_of_subset_of_le_one₀ hzsub
    (f := fun j => 1-w j) (fun j _ => hqn j) (fun j _ _ => hql j)
  have hsingle (a : Fin n) (ha : a ∈ H) : fiber f (f a) = {a} := by
    ext i
    rw [mem_singleton]
    constructor
    · intro hi
      by_contra ne
      have hia : f i = f a := (mem_filter.mp hi).2
      have hiz : f i ≠ z := by
        intro eq
        exact hz (mem_image.mpr ⟨a,ha,hia.symm.trans eq⟩)
      have hamem : a ∈ (fiber f (f i)).erase i := by
        apply mem_erase.mpr
        exact ⟨fun e => ne e.symm,mem_filter.mpr ⟨mem_univ _,hia.symm⟩⟩
      have hasub : ({a} : Finset (Fin n)) ⊆ (fiber f (f i)).erase i :=
        singleton_subset_iff.mpr hamem
      have hq := Finset.prod_le_prod_of_subset_of_le_one₀ hasub
        (f := fun j => 1-w j) (fun j _ => hqn j) (fun j _ _ => hql j)
      have hq' : (∏ j ∈ (fiber f (f i)).erase i, (1-w j)) ≤ 1-w a := by simpa using hq
      obtain ⟨g,hg⟩ := dominant_move_strict w (fun j => (hw j).1) f i z hiz
        ((hq'.trans_lt (hdom a ha)).trans_le htail)
      exact (not_lt_of_ge (hopt g)) hg
    · intro h; subst i; simp [fiber]
  have hinj : (H : Set (Fin n)).InjOn f := by
    intro a ha b _ hab
    have hb : b ∈ fiber f (f a) := mem_filter.mpr ⟨mem_univ _,hab.symm⟩
    rw [hsingle a ha,mem_singleton] at hb
    exact hb.symm
  have hu : insert z (H.image f) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_insert_of_notMem hz,card_image_of_injOn hinj,card_univ,Fintype.card_fin]
    omega
  have hztail : fiber f z = univ \ H := by
    refine le_antisymm hzsub ?_
    intro i hi
    have hi' : i ∉ H := (mem_sdiff.mp hi).2
    have hv : f i ∈ insert z (H.image f) := by rw [hu]; exact mem_univ _
    rcases mem_insert.mp hv with h|h
    · exact mem_filter.mpr ⟨mem_univ _,h⟩
    · obtain ⟨a,ha,he⟩ := mem_image.mp h
      have hamem : i ∈ fiber f (f a) := mem_filter.mpr ⟨mem_univ _,he.symm⟩
      rw [hsingle a ha,mem_singleton] at hamem
      exact (hi' (hamem.symm ▸ ha)).elim
  have hval (y : Fin p) : loss w (fiber f y) = if y = z then loss w (univ \ H) else 0 := by
    by_cases hy : y = z
    · subst y; simp [hztail]
    · have hy' : y ∈ insert z (H.image f) := by rw [hu]; exact mem_univ _
      obtain ⟨a,ha,he⟩ := mem_image.mp ((mem_insert.mp hy').resolve_left hy)
      rw [← he,hsingle a ha]
      simp [loss,show f a ≠ z by simpa [he] using hy] <;> ring
  refine ⟨f,hopt,?_⟩
  unfold totalLoss
  simp_rw [hval]
  simp

def anchorsValue (p : ℕ) (w : Fin n → ℚ) (H : Finset (Fin n)) : ℚ :=
  ((∑ i ∈ H, w i) + 1 - ∏ i ∈ univ \ H, (1-w i))/p

theorem anchor_value_eq (p : ℕ) (w : Fin n → ℚ) (H : Finset (Fin n)) :
    anchorsValue p w H = ((∑ i,w i)-loss w (univ \ H))/p := by
  unfold anchorsValue loss
  have he : (∑ i ∈ univ \ H,w i) + ∑ i ∈ H,w i = ∑ i,w i :=
    Finset.sum_sdiff (subset_univ H)
  rw [← he]
  ring

/-- Exact actual natural density with arbitrary common factor p, arbitrary
overload, and p-1 anchors strictly dominating the independent tail. -/
theorem exact_dominant_anchors_density (hp : 0 < p) (m : Fin n → ℕ)
    (hm : ∀ i, 1 < m i) (hroot : ∀ i, p.Coprime (m i))
    (hpair : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (H : Finset (Fin n)) (hc : H.card+1 = p)
    (hdom : ∀ a ∈ H, 1-weights m a < ∏ i ∈ univ \ H, (1-weights m i)) :
    IsGreatest {δ : ℝ | ∃ b : Fin n → ℤ,
      HasNatDensity {x : ℕ | Covered (fun i => p*m i) b x} δ}
      (anchorsValue p (weights m) H : ℝ) := by
  classical
  have hm' (i : Fin n) : 0 < m i := by have := hm i; omega
  have hw (i : Fin n) : 0 < weights m i ∧ weights m i < 1 := by
    unfold weights
    have hi : (1:ℚ) < m i := by exact_mod_cast hm i
    constructor
    · positivity
    · exact (div_lt_one (by linarith : (0:ℚ) < m i)).mpr hi
  obtain ⟨f,hf,hscore⟩ := dominant_anchors_loss hp (weights m) hw H hc hdom
  let C := commonCRT hp m hm' hroot hpair
  constructor
  · let r (i : Fin n) := C.symm (f i,fun j => ⟨0,hm' j⟩)
    refine ⟨fun i => ((r i).val : ℤ),?_⟩
    have hfr : (fun i => (C (r i)).1) = f := by funext i; simp [r]
    have hr : integerDensity p m r = anchorsValue p (weights m) H := by
      rw [integerDensity_eq hp m hm' hroot hpair]
      change fiberDensity (weights m) (fun i => (C (r i)).1) = _
      rw [hfr,fiberDensity_eq hp,hscore,anchor_value_eq]
    have hd := integerDensity_actual hp m hm' r
    rwa [hr] at hd
  · rintro δ ⟨b,hb⟩
    obtain ⟨r,hr⟩ := normalize_to_period (commonPeriod p m)
      (commonPeriod_positive hp m hm') (fun i => p*m i) (commonPeriod_multiple m) b
    rw [hr] at hb
    have hreal : δ = (integerDensity p m r : ℝ) :=
      tendsto_nhds_unique hb (integerDensity_actual hp m hm' r)
    have hrat : integerDensity p m r ≤ anchorsValue p (weights m) H := by
      rw [integerDensity_eq hp m hm' hroot hpair,fiberDensity_eq hp,anchor_value_eq,← hscore]
      exact div_le_div_of_nonneg_right (sub_le_sub_left (hf _) _) (by positivity)
    rw [hreal]
    exact_mod_cast hrat

theorem dominant_anchors_control :
    (4/5 : ℚ) < (100/101 : ℚ)*(102/103)*(106/107)*(108/109)*(112/113) ∧
    ((1/2 : ℚ)+(1/5)+1-(100/101 : ℚ)*(102/103)*(106/107)*(108/109)*(112/113))/3 =
      (102293341069/411309340710 : ℚ) := by norm_num

#print axioms dominant_anchors_control
#print axioms dominant_move_strict
#print axioms dominant_anchors_loss
#print axioms anchor_value_eq
#print axioms exact_dominant_anchors_density
end Erdos278.Overload
