module

public import Circulant
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace PrimeRota
open Matrix Finset Equiv Function
variable {p : ℕ} [hp : Fact p.Prime]
local notation "F" => ZMod p

def nz (p : ℕ) [Fact p.Prime] := (univ : Finset (ZMod p)).erase 0

lemma nz_card : (nz p).card = p-1 := by simp [nz, card_erase_of_mem, ZMod.card]

lemma all_sum (h : 2 < p) : ∑ i : F, i = 0 := by
  simpa using FiniteField.sum_pow_lt_card_sub_one (F) 1 (by rw [ZMod.card]; omega)

private theorem sieve (r a : Finset F) (z : F) :
    (∑ t ∈ r.powerset, (-1 : F)^t.card * (if a ⊆ r \ t then z else 0)) =
      if a = r then z else 0 := by
  classical
  by_cases h : a ⊆ r
  · let f : F → F := fun i => if i ∈ a then 0 else -1
    have eq (t : Finset F) :
        (-1 : F)^t.card * (if a ⊆ r \ t then z else 0) = (∏ i ∈ t, f i) * z := by
      by_cases g : a ⊆ r \ t
      · have miss : ∀ i ∈ t, f i = -1 := by
          intro i hi
          exact ite_eq_right (fun ha => (mem_sdiff.mp (g ha)).2 hi)
        rw [ite_eq_left g, prod_eq_pow_card miss]
      · have hit : ∃ i ∈ t, i ∈ a := by
          by_contra no
          exact g (fun i hi => mem_sdiff.mpr ⟨h hi, fun e => no ⟨i,e,hi⟩⟩)
        obtain ⟨i,hi,ha⟩ := hit
        rw [ite_eq_right g, prod_eq_zero hi (show f i = 0 from ite_eq_left ha), zero_mul, mul_zero]
    simp_rw [eq]
    rw [← sum_mul, ← prod_add_one]
    by_cases he : a = r
    · subst a
      rw [ite_eq_left rfl, prod_eq_one (fun i hi => by simp [f, hi]), one_mul]
    · obtain ⟨i,hi,ha⟩ := not_subset.mp (show ¬ r ⊆ a from fun q => he (Subset.antisymm h q))
      rw [ite_eq_right he, prod_eq_zero hi (by simp [f, ha]), zero_mul]
  · have miss (t : Finset F) : ¬ a ⊆ r \ t := fun g => h (g.trans sdiff_subset)
    simp [miss, show a ≠ r from fun e => h e.le]

def Complete (σ : Perm F) := σ 0 = 0 ∧ Bijective (fun i => σ i - i)

open scoped Classical in
noncomputable def completeSum (p : ℕ) [Fact p.Prime] : ZMod p :=
  ∑ σ : Perm (ZMod p), if Complete σ then ((Perm.sign σ : ℤ) : ZMod p) else 0

private theorem complete_iff (σ : Perm F) (h : σ 0 = 0) :
    Complete σ ↔ (nz p).image (fun i => σ i - i) = nz p := by
  let f := fun i => σ i - i
  have zero : f 0 = 0 := by simp [f,h]
  constructor
  · rintro ⟨_,bij⟩
    change (nz p).image f = _
    ext y
    simp only [nz, mem_image, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨i,hi,rfl⟩ he
      exact hi (bij.1 (he.trans zero.symm))
    · intro ne
      obtain ⟨i,hi⟩ := bij.2 y
      exact ⟨i, fun e => ne (hi.symm.trans (e ▸ zero)), hi⟩
  · intro eq
    refine ⟨h, Finite.surjective_iff_bijective.mp ?_⟩
    intro y
    by_cases hy : y = 0
    · exact ⟨0,zero.trans hy.symm⟩
    have m : y ∈ nz p := by simp [nz,hy]
    rw [← eq] at m
    exact (mem_image.mp m).imp fun _ e => e.2

private theorem pin_term (s : Finset F) (σ : Perm F) :
    (∏ i, pin s (σ i) i) =
      if (nz p).image (fun i => σ i - i) ⊆ s then (if σ 0 = 0 then 1 else 0) else 0 := by
  have e (i : F) (hi : i ∈ nz p) : pin s (σ i) i = if σ i - i ∈ s then 1 else 0 := by
    rw [pin, Matrix.updateCol_ne (mem_erase.mp hi).1, step_apply]
  rw [← mul_prod_erase univ (fun i => pin s (σ i) i) (mem_univ 0)]
  have h0 : pin s (σ 0) 0 = if σ 0 = 0 then 1 else 0 := by simp [pin, Matrix.one_apply]
  rw [h0]
  change _ * (∏ i ∈ nz p, pin s (σ i) i) = _
  by_cases h : (nz p).image (fun i => σ i - i) ⊆ s
  · rw [ite_eq_left h, prod_eq_one (fun i hi => (e i hi).trans (ite_eq_left (h (mem_image_of_mem _ hi)))), mul_one]
  · rw [ite_eq_right h]
    obtain ⟨z,hz,hn⟩ := not_subset.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [prod_eq_zero (f := fun j => pin s (σ j) j) hi ((e i hi).trans (ite_eq_right hn)), mul_zero]

private theorem word_count (h : 2 < p) :
    (∑ f : Fin (p-1) → F, if univ.image f = nz p then
      (if ∑ i, f i = 0 then (1 : F) else 0) else 0) = (Nat.factorial (p-1) : F) := by
  classical
  let r := nz p
  let W := Fin (p-1) ≃ ↥r
  let g (w : W) (i : Fin (p-1)) : F := (w i).val
  have card : Fintype.card ↥r = p-1 := by rw [Fintype.card_coe, nz_card]
  have bij (w : W) : univ.image (g w) = r := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact (w i).property
    · intro hy
      exact mem_image.mpr ⟨w.symm ⟨y,hy⟩, mem_univ _, by exact congrArg Subtype.val (w.apply_symm_apply ⟨y,hy⟩)⟩
  have total (w : W) : ∑ i, g w i = 0 := by
    calc
      _ = ∑ x : ↥r, (x : F) := Equiv.sum_comp w Subtype.val
      _ = ∑ x ∈ r, x := by exact Finset.sum_attach r (fun i => i)
      _ = 0 := by
        have q := all_sum h
        rw [← add_sum_erase _ _ (mem_univ 0), zero_add] at q
        exact q
  have ec : Fintype.card W = Nat.factorial (p-1) := by
    let w : W := Fintype.equivOfCardEq (by rw [Fintype.card_fin,card])
    rw [Fintype.card_equiv w, Fintype.card_fin]
  have e : (Nat.factorial (p-1) : F) = ∑ _ : W, (1 : F) := by
    simp [ec]
  rw [e, ← sum_filter]
  symm
  refine sum_bij (fun w _ => g w) (fun w _ => mem_filter.mpr ⟨mem_univ _,bij w⟩) ?_ ?_ ?_
  · intro a _ b _ eq
    exact Equiv.ext fun i => Subtype.ext (congrFun eq i)
  · intro f hf
    have ef : univ.image f = r := (mem_filter.mp hf).2
    let u (i) : ↥r := ⟨f i, by rw [← ef]; exact mem_image_of_mem _ (mem_univ _)⟩
    have surj : Function.Surjective u := by
      rintro ⟨y,hy⟩
      rw [← ef] at hy
      obtain ⟨i,_,hi⟩ := mem_image.mp hy
      exact ⟨i,Subtype.ext hi⟩
    have hb : Function.Bijective u :=
      (Fintype.bijective_iff_surjective_and_card u).mpr ⟨surj, by rw [Fintype.card_fin, card]⟩
    exact ⟨Equiv.ofBijective u hb, mem_univ _, rfl⟩
  · intro w _
    exact (ite_eq_left (total w)).symm

/-- The normalized signed count is a unit modulo p. -/
theorem complete_sum (h : 2 < p) : completeSum p = (Nat.factorial (p-1) : F) := by
  classical
  let r := nz p
  let Z := ∑ t ∈ r.powerset, (-1 : F)^t.card * (pin (r \ t)).det
  have left : Z = completeSum p := by
    unfold Z completeSum
    simp only [det_apply', pin_term, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    by_cases e : σ 0 = 0
    · simp only [e, ite_true, mul_ite, mul_one, mul_zero, complete_iff σ e]
      simpa only [mul_ite,mul_zero] using
        sieve r ((nz p).image fun i => σ i - i) ((Perm.sign σ : ℤ) : F)
    · simp [e, Complete]
  rw [← left, ← word_count h]
  unfold Z
  have val (t : Finset F) : (pin (r \ t)).det =
      ∑ f : Fin (p-1) → F, if univ.image f ⊆ r \ t then
        (if ∑ i, f i = 0 then (1 : F) else 0) else 0 := by
    rw [minor (r \ t) (by simp [r,nz]), words]
    refine sum_congr rfl fun f _ => ?_
    simp [image_subset_iff, ite_and]
  simp only [val, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sieve (p := p) _ _ _

end PrimeRota
