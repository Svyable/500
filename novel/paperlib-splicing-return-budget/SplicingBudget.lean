/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Original authors: The PaperLib contributors.

A focused excerpt of PaperLib/GroupTheory/Perm/FirstReturn/Splicing.lean,
git a83cc06f548cf3e81555fba2de928e8d66fbe8e5, blob c5af2b25763ccb185cbb50c4f26e512095a030f4.
Adapted to the shared Mathlib first-return API in Sven Hardy Benson's fork,
git 2edf3f49ab622202475c85736f05cafb93984d61.
The chain budget and profile consumer at the end is independently added.
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Return
import Mathlib.Tactic

/-! # Acyclic chain splicing and the exact return budget
The partial-bijection chain API is PaperLib's, used directly with the
consolidated Finset first-return API. No competing positive-return definition.
-/
public section

open scoped BigOperators

namespace Equiv.Perm

section AcyclicChainExit

variable {α : Type*}

/-- One-step directed transition relation induced by a partial bijection `f : T ≃ A` between
finsets `T, A : Finset α`: `PartialBijStep f x y` holds when `x ∈ T` and `f ⟨x, hx⟩ = y`. -/
@[expose] def PartialBijStep {T A : Finset α} (f : T ≃ A) (x y : α) : Prop :=
  ∃ hx : x ∈ T, (f ⟨x, hx⟩).val = y

/-- Definitional expansion of `Equiv.Perm.PartialBijStep`. -/
theorem partialBijStep_def {T A : Finset α} (f : T ≃ A) (x y : α) :
    PartialBijStep f x y ↔ ∃ hx : x ∈ T, (f ⟨x, hx⟩).val = y :=
  Iff.rfl

/-- Characterization of `Equiv.Perm.PartialBijStep`. -/
theorem partialBijStep_iff {T A : Finset α} (f : T ≃ A) (x y : α) :
    PartialBijStep f x y ↔ ∃ hx : x ∈ T, (f ⟨x, hx⟩).val = y :=
  Iff.rfl

/-- The step relation of `f.symm` is the converse of `PartialBijStep f`. -/
theorem partialBijStep_symm_iff {T A : Finset α} (f : T ≃ A) (y x : α) :
    PartialBijStep f.symm y x ↔ PartialBijStep f x y := by
  constructor
  · rintro ⟨hy, rfl⟩
    exact ⟨(f.symm ⟨y, hy⟩).property, congrArg Subtype.val (f.apply_symm_apply ⟨y, hy⟩)⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨(f ⟨x, hx⟩).property, congrArg Subtype.val (f.symm_apply_apply ⟨x, hx⟩)⟩

/-- Transitive closure of `PartialBijStep f.symm` is the converse of transitive closure of
`PartialBijStep f`. -/
theorem transGen_partialBijStep_symm_iff {T A : Finset α} (f : T ≃ A) (y x : α) :
    Relation.TransGen (PartialBijStep f.symm) y x ↔ Relation.TransGen (PartialBijStep f) x y := by
  have h : PartialBijStep f.symm = Function.swap (PartialBijStep f) := by
    ext u v
    exact partialBijStep_symm_iff f u v
  rw [h, Relation.transGen_swap]

/-- A partial bijection `f : T ≃ A` is acyclic if its transitive step closure contains no
directed cycle. -/
@[expose] def IsAcyclicPartialBij {T A : Finset α} (f : T ≃ A) : Prop :=
  ∀ x : α, ¬ Relation.TransGen (PartialBijStep f) x x

/-- Definitional expansion of `Equiv.Perm.IsAcyclicPartialBij`. -/
theorem isAcyclicPartialBij_def {T A : Finset α} (f : T ≃ A) :
    IsAcyclicPartialBij f ↔ ∀ x : α, ¬ Relation.TransGen (PartialBijStep f) x x :=
  Iff.rfl

/-- Characterization of `Equiv.Perm.IsAcyclicPartialBij`. -/
theorem isAcyclicPartialBij_iff {T A : Finset α} (f : T ≃ A) :
    IsAcyclicPartialBij f ↔ ∀ x : α, ¬ Relation.TransGen (PartialBijStep f) x x :=
  Iff.rfl

/-- The inverse of an acyclic partial bijection is acyclic. -/
theorem IsAcyclicPartialBij.symm {T A : Finset α} {f : T ≃ A} (hf : IsAcyclicPartialBij f) :
    IsAcyclicPartialBij f.symm := fun x hcyc ↦
  hf x ((transGen_partialBijStep_symm_iff f x x).mp hcyc)

/-- Symmetry equivalence for acyclicity of a partial bijection and its inverse. -/
theorem isAcyclicPartialBij_symm {T A : Finset α} (f : T ≃ A) :
    IsAcyclicPartialBij f.symm ↔ IsAcyclicPartialBij f :=
  ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

section ChainStep

variable [DecidableEq α]

/-- Totalized one-step transition along `f : T ≃ A`, acting as the identity off `T`. -/
@[expose] def chainStep {T A : Finset α} (f : T ≃ A) (x : α) : α :=
  if hx : x ∈ T then (f ⟨x, hx⟩).val else x

/-- Definitional expansion of `Equiv.Perm.chainStep`. -/
theorem chainStep_def {T A : Finset α} (f : T ≃ A) (x : α) :
    chainStep f x = if hx : x ∈ T then (f ⟨x, hx⟩).val else x :=
  rfl

/-- On `x ∈ T`, `Equiv.Perm.chainStep` evaluates to `(f ⟨x, hx⟩).1`. -/
@[simp, grind =]
theorem chainStep_of_mem {T A : Finset α} (f : T ≃ A) {x : α} (hx : x ∈ T) :
    chainStep f x = (f ⟨x, hx⟩).val :=
  dite_eq_left hx

/-- Off `T`, `Equiv.Perm.chainStep` fixes `x`. -/
@[simp, grind =]
theorem chainStep_of_notMem {T A : Finset α} (f : T ≃ A) {x : α} (hx : x ∉ T) :
    chainStep f x = x :=
  dite_eq_right hx

private lemma iterate_chainStep_transGen_of_mem {T A : Finset α} (f : T ≃ A) (x : α) (a : ℕ)
    (m : ℕ) (hm : 0 < m) (hmem : ∀ j < m, (chainStep f)^[a + j] x ∈ T) :
    Relation.TransGen (PartialBijStep f) ((chainStep f)^[a] x) ((chainStep f)^[a + m] x) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have ha : (chainStep f)^[a + m] x ∈ T := hmem m (Nat.lt_succ_self m)
    have hstep : PartialBijStep f ((chainStep f)^[a + m] x) ((chainStep f)^[a + (m + 1)] x) := by
      refine ⟨ha, ?_⟩
      rw [← chainStep_of_mem f ha, ← Nat.add_assoc, Function.iterate_succ_apply']
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simpa using Relation.TransGen.single hstep
    · exact Relation.TransGen.tail (ih hmpos fun j hj ↦ hmem j (Nat.lt_succ_of_lt hj)) hstep

/-- Every element exits `T` within `T.card` steps of iterating an acyclic partial bijection `f`. -/
theorem IsAcyclicPartialBij.exists_iterate_notMem {T A : Finset α} {f : T ≃ A}
    (hf : IsAcyclicPartialBij f) (x : α) :
    ∃ k ≤ T.card, (chainStep f)^[k] x ∉ T := by
  by_contra h
  push Not at h
  let g : Fin (T.card + 1) → T :=
      fun i ↦ ⟨(chainStep f)^[i.val] x, h i.val (Nat.le_of_lt_succ i.isLt)⟩
  have hlt : Fintype.card T < Fintype.card (Fin (T.card + 1)) := by
    simp only [Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt
  have hnot_lt : ∀ a b : Fin (T.card + 1), a.val < b.val → g a = g b → False :=
    fun a b hab heq' ↦ by
      have hval : (chainStep f)^[a.val] x = (chainStep f)^[b.val] x := congrArg Subtype.val heq'
      have hcyc := iterate_chainStep_transGen_of_mem f x a.val (b.val -
          a.val) (Nat.sub_pos_of_lt hab)
        fun d _ ↦ h (a.val + d) (by omega)
      rw [Nat.add_sub_cancel' hab.le, ← hval] at hcyc
      exact hf ((chainStep f)^[a.val] x) hcyc
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hijlt | hjilt
  · exact hnot_lt i j hijlt heq
  · exact hnot_lt j i hjilt heq.symm

/-- Least step `k ≥ 0` at which iterating `chainStep f` from `x` exits `T`. -/
@[expose] def chainExitTime {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f)
    (x : α) : ℕ :=
  Nat.find ((hf.exists_iterate_notMem x).imp fun _ h ↦ h.2)

/-- Definitional expansion of `Equiv.Perm.chainExitTime`. -/
theorem chainExitTime_def {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f) (x : α) :
    chainExitTime f hf x = Nat.find ((hf.exists_iterate_notMem x).imp fun _ h ↦ h.2) :=
  rfl

/-- After `chainExitTime f hf x` steps, the iterate has exited `T`. -/
theorem iterate_chainStep_chainExitTime_notMem {T A : Finset α} (f : T ≃ A)
    (hf : IsAcyclicPartialBij f) (x : α) :
    (chainStep f)^[chainExitTime f hf x] x ∉ T :=
  Nat.find_spec ((hf.exists_iterate_notMem x).imp fun _ h ↦ h.2)

/-- Before `chainExitTime f hf x`, all iterates remain in `T`. -/
theorem iterate_chainStep_mem_of_lt_chainExitTime {T A : Finset α} (f : T ≃ A)
    (hf : IsAcyclicPartialBij f) {x : α} {k : ℕ} (hk : k < chainExitTime f hf x) :
    (chainStep f)^[k] x ∈ T := by
  by_contra hnot
  exact Nat.find_min ((hf.exists_iterate_notMem x).imp fun _ h ↦ h.2) hk hnot

/-- Minimality characterization of `Equiv.Perm.chainExitTime`. -/
theorem chainExitTime_eq_iff {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f)
    (x : α) {k : ℕ} :
    chainExitTime f hf x = k ↔
      (chainStep f)^[k] x ∉ T ∧ ∀ j < k, (chainStep f)^[j] x ∈ T := by
  refine ⟨fun h ↦ h ▸ ⟨iterate_chainStep_chainExitTime_notMem f hf x,
    fun _ hj ↦ iterate_chainStep_mem_of_lt_chainExitTime f hf hj⟩, fun ⟨hk, hlt⟩ ↦ ?_⟩
  refine le_antisymm (Nat.find_min' ((hf.exists_iterate_notMem x).imp fun _ h ↦ h.2) hk) ?_
  exact Nat.le_of_not_lt fun hlt' ↦ iterate_chainStep_chainExitTime_notMem f hf x (hlt _ hlt')

/-- `chainExitTime f hf x = 0` if and only if `x ∉ T`. -/
@[simp, grind =]
theorem chainExitTime_eq_zero_iff {T A : Finset α} (f : T ≃ A) (hf : IsAcyclicPartialBij f)
    (x : α) :
    chainExitTime f hf x = 0 ↔ x ∉ T := by
  rw [chainExitTime_eq_iff]
  simp

private lemma iterate_chainStep_mem_codomain_of_pos {T A : Finset α} (f : T ≃ A)
    (hf : IsAcyclicPartialBij f) {x : α} {k : ℕ} (hk₀ : 0 < k)
    (hk : k ≤ chainExitTime f hf x) :
    (chainStep f)^[k] x ∈ A := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
  have hm : (chainStep f)^[m] x ∈ T := iterate_chainStep_mem_of_lt_chainExitTime f hf (by omega)
  rw [Function.iterate_succ_apply', chainStep_of_mem f hm]
  exact (f ⟨(chainStep f)^[m] x, hm⟩).property

end ChainStep

end AcyclicChainExit

section SplicingHelpers

variable {α : Type*}

private lemma symm_apply_of_extends {T A : Finset α} {f : T ≃ A} {w : Perm α}
    (hw : ∀ x : T, w x.val = (f x).val) {y : α} (hy : y ∈ A) :
    w⁻¹ y = (f.symm ⟨y, hy⟩).val := by
  apply w.injective
  change w (w.symm y) = w (f.symm ⟨y, hy⟩).val
  rw [w.apply_symm_apply, hw (f.symm ⟨y, hy⟩)]
  exact (congrArg Subtype.val (f.apply_symm_apply ⟨y, hy⟩)).symm

private lemma apply_notMem_of_extends {T A : Finset α} {f : T ≃ A} {w : Perm α}
    (hw : ∀ x : T, w x.val = (f x).val) {y : α} (hy : y ∉ T) :
    w y ∉ A := by
  intro hmem
  let x := f.symm ⟨w y, hmem⟩
  have heq : w x.val = w y := by
    rw [hw x]
    exact congrArg Subtype.val (f.apply_symm_apply ⟨w y, hmem⟩)
  exact hy ((w.injective heq) ▸ x.property)

/-- Every element `z : α` reaches `{a // a ∉ A}` along backward iterates of any permutation `w`
extending an acyclic partial bijection `f : T ≃ A`. -/
theorem exists_inv_pow_notMem_of_extends {T A : Finset α} {f : T ≃ A}
    (hf : IsAcyclicPartialBij f) {w : Perm α} (hw : ∀ x : T, w x.val = (f x).val) (z : α) :
    ∃ m : ℕ, ((w⁻¹ : Perm α) ^ m) z ∉ A := by
  classical
  have step : ∀ k ≤ chainExitTime f.symm hf.symm z,
      ((w⁻¹ : Perm α) ^ k) z = (chainStep f.symm)^[k] z := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hmem : (chainStep f.symm)^[k] z ∈ A :=
        iterate_chainStep_mem_of_lt_chainExitTime f.symm hf.symm hk
      rw [pow_succ', mul_apply, ih (Nat.le_of_succ_le hk), Function.iterate_succ_apply',
        chainStep_of_mem f.symm hmem, symm_apply_of_extends hw hmem]
  refine ⟨chainExitTime f.symm hf.symm z, ?_⟩
  rw [step _ le_rfl]
  exact iterate_chainStep_chainExitTime_notMem f.symm hf.symm z

end SplicingHelpers


section SplicingBudget
variable {α : Type*} [DecidableEq α]

private lemma pow_apply_eq_iterate_chainStep_of_extends {T A : Finset α} {f : T ≃ A}
    (hf : IsAcyclicPartialBij f) {w : Perm α} (hw : ∀ x : T, w x.val = (f x).val) (x : α) :
    ∀ k ≤ chainExitTime f hf x, (w ^ k) x = (chainStep f)^[k] x := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hmem : (chainStep f)^[k] x ∈ T := iterate_chainStep_mem_of_lt_chainExitTime f hf hk
    rw [pow_succ', mul_apply, ih (Nat.le_of_succ_le hk), Function.iterate_succ_apply',
      chainStep_of_mem f hmem, hw ⟨_, hmem⟩]



omit [DecidableEq α] in
/-- Characterization by a positive hitting time and absence of earlier positive hits. -/
theorem firstReturnTime_eq_of_minimal_hit [Fintype α] (w : Perm α) (S : Finset α)
    (x : S) (k : ℕ) (hk : 0 < k) (hh : (w ^ k) x.val ∈ S)
    (hno : ∀ j, 0 < j → j < k → (w ^ j) x.val ∉ S) :
    w.firstReturnTime S x = k := by
  refine le_antisymm (w.firstReturnTime_le S x hk hh) ?_
  by_contra! h
  exact hno _ (w.firstReturnTime_pos S x) h (w.firstReturnTime_mem S x)

/-- PaperLib's chain-exit/return identity using the consolidated Finset API. -/
theorem firstReturnTime_compl_eq_chainExitTime_add_one [Fintype α]
    {T A : Finset α} {f : T ≃ A} (hf : IsAcyclicPartialBij f) {w : Perm α}
    (hw : ∀ x : T, w x.val = (f x).val) (x : (Aᶜ : Finset α)) :
    w.firstReturnTime Aᶜ x = chainExitTime f hf x.val + 1 := by
  apply firstReturnTime_eq_of_minimal_hit w Aᶜ x _ (Nat.succ_pos _)
  · rw [pow_succ', mul_apply, pow_apply_eq_iterate_chainStep_of_extends hf hw x.val _ le_rfl]
    exact Finset.mem_compl.mpr (apply_notMem_of_extends hw
      (iterate_chainStep_chainExitTime_notMem f hf x.val))
  · intro k hk₀ hk
    rw [pow_apply_eq_iterate_chainStep_of_extends hf hw x.val k (Nat.lt_succ_iff.mp hk)]
    exact fun h => (Finset.mem_compl.mp h)
      (iterate_chainStep_mem_codomain_of_pos f hf hk₀ (Nat.lt_succ_iff.mp hk))

/-- The full profile is independent of how an acyclic partial bijection is completed. -/
theorem firstReturnTime_compl_eq_of_two_extends [Fintype α]
    {T A : Finset α} {f : T ≃ A} (hf : IsAcyclicPartialBij f) {w v : Perm α}
    (hw : ∀ x : T, w x.val = (f x).val) (hv : ∀ x : T, v x.val = (f x).val)
    (x : (Aᶜ : Finset α)) :
    w.firstReturnTime Aᶜ x = v.firstReturnTime Aᶜ x := by
  rw [firstReturnTime_compl_eq_chainExitTime_add_one hf hw,
    firstReturnTime_compl_eq_chainExitTime_add_one hf hv]

/-- Every cycle of every extension hits the retained complement. -/
theorem returnSaturation_compl_eq_univ_of_extends [Fintype α]
    {T A : Finset α} {f : T ≃ A} (hf : IsAcyclicPartialBij f) {w : Perm α}
    (hw : ∀ x : T, w x.val = (f x).val) :
    w.returnSaturation Aᶜ = Finset.univ := by
  classical
  ext z
  rw [mem_returnSaturation]
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨m, hm⟩ := exists_inv_pow_notMem_of_extends hf hw z
  refine ⟨((w⁻¹ : Perm α) ^ m) z, Finset.mem_compl.mpr hm, ?_⟩
  exact ((sameCycle_pow_right.mpr (SameCycle.refl w⁻¹ z)).of_inv).symm

/-- The discarded steps of an acyclic splicing account for exactly the
entire removed set, not just an upper bound or one selected orbit. -/
theorem sum_firstReturnTime_compl_sub_one_eq_card [Fintype α]
    {T A : Finset α} {f : T ≃ A} (hf : IsAcyclicPartialBij f) {w : Perm α}
    (hw : ∀ x : T, w x.val = (f x).val) :
    ∑ x : (Aᶜ : Finset α), (w.firstReturnTime Aᶜ x - 1) = A.card := by
  have hsum := w.sum_firstReturnTime_eq_card_saturation Aᶜ
  rw [returnSaturation_compl_eq_univ_of_extends hf hw, Finset.card_univ] at hsum
  have h : ∑ x : (Aᶜ : Finset α), ((w.firstReturnTime Aᶜ x - 1) + 1) =
      ∑ x : (Aᶜ : Finset α), w.firstReturnTime Aᶜ x :=
    Finset.sum_congr rfl fun x _ => by have := w.firstReturnTime_pos Aᶜ x; omega
  rw [Finset.sum_add_distrib, ← Fintype.card_eq_sum_ones, Fintype.card_coe, Finset.card_compl] at h
  have ha := Finset.card_le_univ A
  omega

omit [DecidableEq α] in
/-- A partial bijection always has a permutation extension on a finite
ambient type, by completing the complements. -/
theorem exists_permutation_extension [Fintype α] {T A : Finset α} (f : T ≃ A) :
    ∃ w : Perm α, ∀ x : T, w x.val = (f x).val := by
  classical
  have hc := Fintype.card_congr f
  let ec : ((↑T : Set α)ᶜ : Set α) ≃ ((↑A : Set α)ᶜ : Set α) :=
    Fintype.equivOfCardEq (Fintype.card_compl_eq_card_compl
      (fun x => x ∈ T) (fun x => x ∈ A) hc)
  let p := (Equiv.Set.compl (show (T : Set α) ≃ (A : Set α) from f)).symm ec
  exact ⟨p.1, p.2⟩

/-- Intrinsic chain lengths sum exactly to the number of removed points.
This statement does not assume a supplied permutation completion. -/
theorem sum_chainExitTime_eq_card [Fintype α]
    {T A : Finset α} {f : T ≃ A} (hf : IsAcyclicPartialBij f) :
    ∑ x : (Aᶜ : Finset α), chainExitTime f hf x.val = A.card := by
  obtain ⟨w, hw⟩ := exists_permutation_extension f
  simpa only [firstReturnTime_compl_eq_chainExitTime_add_one hf hw, Nat.add_sub_cancel] using
    sum_firstReturnTime_compl_sub_one_eq_card hf hw

/-- Sharp deterministic cap on the number of chains with at least ℓ internal
edges, inherited from the same consolidated native return-time budget. -/
theorem card_long_chains_le [Fintype α] {T A : Finset α} {f : T ≃ A}
    (hf : IsAcyclicPartialBij f) (ℓ : ℕ) (hℓ : 0 < ℓ) :
    (Finset.univ.filter (fun x : (Aᶜ : Finset α) => ℓ ≤ chainExitTime f hf x.val)).card ≤
      min (Aᶜ : Finset α).card (A.card / ℓ) := by
  classical
  obtain ⟨w, hw⟩ := exists_permutation_extension f
  have h := w.card_longReturnStarts_le Aᶜ (ℓ+1) (by omega)
  have he : w.longReturnStarts Aᶜ (ℓ+1) =
      Finset.univ.filter (fun x : (Aᶜ : Finset α) => ℓ ≤ chainExitTime f hf x.val) := by
    ext x
    simp [longReturnStarts, firstReturnTime_compl_eq_chainExitTime_add_one hf hw]
  have hcomp : Fintype.card α - (Aᶜ : Finset α).card = A.card := by
    rw [Finset.card_compl]
    have ha := Finset.card_le_univ A
    omega
  simpa only [he, hcomp, Nat.add_sub_cancel] using h

end SplicingBudget

section Controls

def controlT : Finset (Fin 5) := {0,1,3}
def controlA : Finset (Fin 5) := {1,2,4}

def controlP : Perm (Fin 5) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 3 4

def controlQ : Perm (Fin 5) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4

def controlF : controlT ≃ controlA :=
  Equiv.subtypeEquiv controlP (by decide)

theorem control_acyclic : IsAcyclicPartialBij controlF := by
  have hstep (x y : Fin 5) (h : PartialBijStep controlF x y) : x.val < y.val := by
    obtain ⟨hx, rfl⟩ := h
    have hinc : ∀ z : controlT, z.val.val < (controlF z).val.val := by decide
    exact hinc ⟨x, hx⟩
  intro x h
  have hl {x y : Fin 5} (hxy : Relation.TransGen (PartialBijStep controlF) x y) :
      x.val < y.val := by
    induction hxy with
    | single h => exact hstep _ _ h
    | tail _ h ih => exact ih.trans (hstep _ _ h)
  exact (Nat.lt_irrefl x.val) (hl h)

theorem controlP_extends : ∀ x : controlT, controlP x.val = (controlF x).val := by decide
theorem controlQ_extends : ∀ x : controlT, controlQ x.val = (controlF x).val := by decide

def controlStart0 : (controlAᶜ : Finset (Fin 5)) := ⟨0, by decide⟩
def controlStart3 : (controlAᶜ : Finset (Fin 5)) := ⟨3, by decide⟩

theorem controlP_at0 : controlP.firstReturnTime controlAᶜ controlStart0 = 3 := by
  apply firstReturnTime_eq_of_minimal_hit _ _ _ _ (by decide) (by decide)
  intro j hj hk
  interval_cases j <;> decide

theorem controlP_at3 : controlP.firstReturnTime controlAᶜ controlStart3 = 2 := by
  apply firstReturnTime_eq_of_minimal_hit _ _ _ _ (by decide) (by decide)
  intro j hj hk
  interval_cases j; decide

/-- Two completions induce different retained permutations but have identical
whole return profiles: delays 3 and 2, with total excess 3. -/
theorem two_extension_control :
    controlP.firstReturnTime controlAᶜ controlStart0 = 3 ∧
    controlQ.firstReturnTime controlAᶜ controlStart0 = 3 ∧
    controlP.firstReturnTime controlAᶜ controlStart3 = 2 ∧
    controlQ.firstReturnTime controlAᶜ controlStart3 = 2 ∧
    controlP.firstReturnPerm controlAᶜ ≠ controlQ.firstReturnPerm controlAᶜ ∧
    (∑ x : (controlAᶜ : Finset (Fin 5)), chainExitTime controlF control_acyclic x.val) = 3 := by
  have hq0 := (firstReturnTime_compl_eq_of_two_extends control_acyclic
    controlP_extends controlQ_extends controlStart0).symm.trans controlP_at0
  have hq3 := (firstReturnTime_compl_eq_of_two_extends control_acyclic
    controlP_extends controlQ_extends controlStart3).symm.trans controlP_at3
  refine ⟨controlP_at0, hq0, controlP_at3, hq3, ?_, ?_⟩
  · intro h
    have he := congrArg (fun p : Perm (controlAᶜ : Finset (Fin 5)) => (p controlStart0).val) h
    change (controlP.firstReturnMap controlAᶜ controlStart0).val =
      (controlQ.firstReturnMap controlAᶜ controlStart0).val at he
    rw [firstReturnMap_apply, firstReturnMap_apply, controlP_at0, hq0] at he
    exact (by decide : ¬ ((controlP ^ 3) (controlStart0.val) =
      (controlQ ^ 3) (controlStart0.val))) he
  · exact (sum_chainExitTime_eq_card control_acyclic).trans (by decide)

/-- If a removed cycle is missed, full ambient budget would be too large.
Here 0 is a removed fixed point, and 1 returns through the removed point 2. -/
def missedA : Finset (Fin 3) := {0,2}
def missedP : Perm (Fin 3) := Equiv.swap 1 2
def missedStart : (missedAᶜ : Finset (Fin 3)) := ⟨1, by decide⟩

theorem missed_cycle_control :
    missedP.firstReturnTime missedAᶜ missedStart = 2 ∧ missedA.card = 2 ∧
      (∑ x : (missedAᶜ : Finset (Fin 3)), missedP.firstReturnTime missedAᶜ x - 1) = 1 := by
  have ht : missedP.firstReturnTime missedAᶜ missedStart = 2 := by
    apply firstReturnTime_eq_of_minimal_hit _ _ _ _ (by decide) (by decide)
    intro j hj hk
    interval_cases j; decide
  refine ⟨ht, by decide, ?_⟩
  have he : (Finset.univ : Finset (missedAᶜ : Finset (Fin 3))) = {missedStart} := by decide
  rw [he, Finset.sum_singleton, ht]

/-- The two-edge threshold is attained by the same genuine chain fixture. -/
theorem long_chain_sharp_control :
    (Finset.univ.filter (fun x : (controlAᶜ : Finset (Fin 5)) =>
      2 ≤ chainExitTime controlF control_acyclic x.val)).card =
    min (controlAᶜ : Finset (Fin 5)).card (controlA.card / 2) := by
  have h0 := firstReturnTime_compl_eq_chainExitTime_add_one control_acyclic
    controlP_extends controlStart0
  have h3 := firstReturnTime_compl_eq_chainExitTime_add_one control_acyclic
    controlP_extends controlStart3
  rw [controlP_at0] at h0
  rw [controlP_at3] at h3
  have hc0 : chainExitTime controlF control_acyclic controlStart0.val = 2 := by omega
  have hc3 : chainExitTime controlF control_acyclic controlStart3.val = 1 := by omega
  have hu : (Finset.univ : Finset (controlAᶜ : Finset (Fin 5))) =
      {controlStart0, controlStart3} := by decide
  have hfilter : (Finset.univ.filter (fun x : (controlAᶜ : Finset (Fin 5)) =>
      2 ≤ chainExitTime controlF control_acyclic x.val)) = {controlStart0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hx
      have hm : x ∈ ({controlStart0, controlStart3} : Finset _) := by
        rw [← hu]
        exact Finset.mem_univ _
      rcases Finset.mem_insert.mp hm with he | he
      · exact he
      · rw [Finset.mem_singleton] at he
        subst x
        omega
    · rintro rfl
      omega
  rw [hfilter, Finset.card_singleton]
  decide

end Controls

end Equiv.Perm

#print axioms Equiv.Perm.firstReturnTime_compl_eq_chainExitTime_add_one
#print axioms Equiv.Perm.firstReturnTime_compl_eq_of_two_extends
#print axioms Equiv.Perm.returnSaturation_compl_eq_univ_of_extends
#print axioms Equiv.Perm.sum_firstReturnTime_compl_sub_one_eq_card
#print axioms Equiv.Perm.exists_permutation_extension
#print axioms Equiv.Perm.sum_chainExitTime_eq_card
#print axioms Equiv.Perm.card_long_chains_le

#print axioms Equiv.Perm.two_extension_control
#print axioms Equiv.Perm.missed_cycle_control

#print axioms Equiv.Perm.long_chain_sharp_control
