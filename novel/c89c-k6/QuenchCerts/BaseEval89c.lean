module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import QuenchCerts.GraphonDef
public import QuenchCerts.Witness89c
public import QuenchCerts.Algebra89c
public import QuenchCerts.Kernel16
public import QuenchCerts.BaseGraphsCommon
public import QuenchCerts.BaseGraphs0
public import QuenchCerts.BaseGraphs1
public import QuenchCerts.BaseGraphs2
public import QuenchCerts.BaseGraphs3

/- Adapted for Svyable/500 from G. Du and A. V. Parmar. See NOTICE.
   Revised probability, exact certificates and endpoints in this version. -/

@[expose] public section


namespace QuenchCerts


open Finset BigOperators

-- ============================================================================
-- 1. Base density definition and exact symmetry invariances
-- ============================================================================

/-- Exact `Fin 6 → Fin 16` base graph sum for a pair of edge sets `(E, S)`. -/
def baseGraphVSum (c : Bool) (E S : Finset (Fin 6 × Fin 6)) : ℚ :=
  ∑ v : Fin 6 → Fin 16,
    (∏ e ∈ S, sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
    (∏ e ∈ E, Wbase4 c (xor16 (v e.1) (v e.2)))

/-- Inner base contribution for a fixed `w : Fin 6 → Fin 8`. -/
def baseTermW (c : Bool) (w : Fin 6 → Fin 8) : ℚ :=
  (1 / (2 : ℚ) ^ (E_nz w).card) *
  ∑ S ∈ (E_nz w).powerset.filter (isCoker w),
    baseGraphVSum c (E_eq w) S

/-- Base color density (`H = ∅` component of `colorDensityReduced c`). -/
def baseColorDensity (c : Bool) : ℚ :=
  (∑ w : Fin 6 → Fin 8, baseTermW c w) / ((8 : ℚ) ^ 6 * (16 : ℚ) ^ 6)

lemma baseTermW_translate (c : Bool) (w : Fin 6 → Fin 8) (t : Fin 8) :
    baseTermW c (fun i => xor8 (w i) t) = baseTermW c w := by
  unfold baseTermW
  rw [E_eq_translate, E_nz_translate]
  congr 2
  ext S
  simp [isCoker_translate]

lemma baseTermW_linear (c : Bool) (L : Fin 8 → Fin 8)
    (hLin : ∀ a b, L (xor8 a b) = xor8 (L a) (L b))
    (hInj : Function.Injective L) (h0 : L 0 = 0) (w : Fin 6 → Fin 8) :
    baseTermW c (L ∘ w) = baseTermW c w := by
  unfold baseTermW
  rw [E_eq_linear L hInj, E_nz_linear L hInj]
  congr 2
  ext S
  simp [isCoker_linear L hLin hInj h0]

lemma baseTermW_perm (c : Bool) (σ : Equiv.Perm (Fin 6)) (w : Fin 6 → Fin 8) :
    baseTermW c (w ∘ σ.symm) = baseTermW c w := by
  unfold baseTermW
  have hEnzSub : E_nz w ⊆ edgeFinset 6 := Finset.filter_subset _ _
  rw [← permEdges_E_eq σ w, ← permEdges_E_nz σ w, permEdges_card σ hEnzSub]
  congr 1
  symm
  refine Finset.sum_nbij (fun S => permEdges σ S) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    have hSE : S ⊆ edgeFinset 6 := Finset.Subset.trans hS.1 (Finset.filter_subset _ _)
    refine ⟨Finset.image_subset_image hS.1, ?_⟩
    exact (isCoker_permEdges σ w hSE).mpr hS.2
  · intro S1 hS1 S2 hS2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS1 hS2
    have h1 : S1 ⊆ edgeFinset 6 := Finset.Subset.trans hS1.1 (Finset.filter_subset _ _)
    have h2 : S2 ⊆ edgeFinset 6 := Finset.Subset.trans hS2.1 (Finset.filter_subset _ _)
    have := congrArg (permEdges σ.symm) heq
    rwa [permEdges_inv σ h1, permEdges_inv σ h2] at this
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT
    have hTE : T ⊆ edgeFinset 6 := Finset.Subset.trans hT.1 (permEdges_subset_edgeFinset σ (Finset.filter_subset _ _))
    refine ⟨permEdges σ.symm T, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
      have hsub : permEdges σ.symm T ⊆ E_nz w := by
        rw [← permEdges_inv σ hEnzSub]
        exact Finset.image_subset_image hT.1
      refine ⟨hsub, ?_⟩
      have hTinv : permEdges σ (permEdges σ.symm T) = T := by
        simpa using permEdges_inv σ.symm hTE
      have hsubE : permEdges σ.symm T ⊆ edgeFinset 6 :=
        Finset.Subset.trans hsub hEnzSub
      exact (isCoker_permEdges σ w hsubE).mp (by rw [hTinv]; exact hT.2)
    · simpa using permEdges_inv σ.symm hTE
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    have hSE : S ⊆ edgeFinset 6 := Finset.Subset.trans hS.1 (Finset.filter_subset _ _)
    have hEqE : E_eq w ⊆ edgeFinset 6 := Finset.filter_subset _ _
    have h := sum_v_permEdges c σ hSE (Finset.empty_subset _) hEqE
    simp only [permEdges, Finset.image_empty, Finset.prod_empty, mul_one] at h
    exact h.symm

/-- Prepend `0 : Fin 8` to `w5 : Fin 5 → Fin 8`. -/
def consZero8 (w5 : Fin 5 → Fin 8) : Fin 6 → Fin 8 :=
  Fin.cons (α := fun _ => Fin 8) 0 w5

/-- Lift `τ : Equiv.Perm (Fin 5)` to `Equiv.Perm (Fin 6)` fixing `0`. -/
def liftPerm5 (τ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 6) where
  toFun i := Fin.cases 0 (fun j => (τ j).succ) i
  invFun i := Fin.cases 0 (fun j => (τ.symm j).succ) i
  left_inv i := by refine Fin.cases rfl (fun j => by simp) i
  right_inv i := by refine Fin.cases rfl (fun j => by simp) i

lemma baseTermW_consZero8_perm5 (c : Bool) (w5 : Fin 5 → Fin 8) (τ : Equiv.Perm (Fin 5)) :
    baseTermW c (consZero8 (w5 ∘ τ)) = baseTermW c (consZero8 w5) := by
  have heq : consZero8 (w5 ∘ τ) = (consZero8 w5) ∘ (liftPerm5 τ.symm).symm := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; simp [consZero8, liftPerm5]
  rw [heq]
  exact baseTermW_perm c (liftPerm5 τ.symm) (consZero8 w5)

lemma sum_w_fix_w0 (c : Bool) :
    (∑ w : Fin 6 → Fin 8, baseTermW c w) =
    8 * ∑ w5 : Fin 5 → Fin 8, baseTermW c (consZero8 w5) := by
  have h0x : ∀ x : Fin 8, xor8 0 x = x := by decide
  have hxx : ∀ a b : Fin 8, xor8 (xor8 a b) b = a := by decide
  let eSplit : (Fin 6 → Fin 8) ≃ Fin 8 × (Fin 5 → Fin 8) :=
    { toFun := fun w => (w 0, fun j : Fin 5 => xor8 (w j.succ) (w 0))
      invFun := fun p i => xor8 (consZero8 p.2 i) p.1
      left_inv := fun w => by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [consZero8, h0x]
        · intro j; simp only [consZero8, Fin.cons_succ]; exact hxx (w j.succ) (w 0)
      right_inv := fun ⟨t, w5⟩ => by
        apply Prod.ext
        · simp [consZero8, h0x]
        · funext j; simp only [consZero8, Fin.cons_zero, Fin.cons_succ, h0x]; exact hxx (w5 j) t }
  rw [Fintype.sum_equiv eSplit _ (fun p => baseTermW c (consZero8 p.2))]
  · rw [Fintype.sum_prod_type]
    simp [Finset.sum_const, Finset.card_univ]
  · intro w
    have hwt : w = fun i => xor8 (consZero8 (fun j : Fin 5 => xor8 (w j.succ) (w 0)) i) (w 0) :=
      (eSplit.left_inv w).symm
    conv_lhs => rw [hwt]
    exact baseTermW_translate c _ (w 0)

-- ============================================================================
-- 2. Exact Dual F_2 Cokernel Certification (Zero 2^15 Powerset Enumeration!)
-- ============================================================================

private lemma prod_sgnQ_eq_sgnQ_fold {α : Type*} [DecidableEq α] (S : Finset α) (f : α → Bool) :
    (∏ e ∈ S, sgnQ (f e)) = sgnQ (S.fold xor false f) := by
  induction S using Finset.induction_on with
  | empty => simp [sgnQ]
  | @insert a S' ha ih =>
    rw [Finset.prod_insert ha, Finset.fold_insert ha, ih, sgnQ_xor]

private lemma prod_sgnQ_eq_one_iff_fold_xor {α : Type*} [DecidableEq α] (S : Finset α) (f : α → Bool) :
    (∏ e ∈ S, sgnQ (f e)) = 1 ↔ S.fold xor false f = false := by
  rw [prod_sgnQ_eq_sgnQ_fold]
  cases S.fold xor false f <;> norm_num [sgnQ]

private lemma fold_xor_dual_eq_false (w u : Fin 6 → Fin 8)
    {S : Finset (Fin 6 × Fin 6)} (hSE : S ⊆ edgeFinset 6) (hC : isCoker w S) :
    S.fold xor false (fun e => dot3 (xor8 (u e.1) (u e.2)) (xor8 (w e.1) (w e.2))) = false := by
  rw [← prod_sgnQ_eq_one_iff_fold_xor]
  -- Reuse Algebra89c identity via direct induction on S
  have hprod : ∀ T : Finset (Fin 6 × Fin 6), T ⊆ edgeFinset 6 →
      (∏ e ∈ T, sgnQ (dot3 (xor8 (u e.1) (u e.2)) (xor8 (w e.1) (w e.2)))) =
      ∏ i : Fin 6, sgnQ (dot3 (u i) (xiW w T i)) := by
    intro T hTE
    induction T using Finset.induction_on with
    | empty => simp [xiW, dot3_zero_right, sgnQ]
    | @insert e T' he ih =>
      have heE : e ∈ edgeFinset 6 := hTE (Finset.mem_insert_self e T')
      have hne : e.1 ≠ e.2 := ne_of_lt (Finset.mem_filter.mp heE).2
      have hT' : T' ⊆ edgeFinset 6 := Finset.Subset.trans (Finset.subset_insert e T') hTE
      rw [Finset.prod_insert he, ih hT']
      have hR : (∏ i : Fin 6, sgnQ (dot3 (u i) (xiW w (insert e T') i))) =
          (∏ i : Fin 6, sgnQ (dot3 (u i) (if e.1 = i ∨ e.2 = i then xor8 (w e.1) (w e.2) else 0))) *
          (∏ i : Fin 6, sgnQ (dot3 (u i) (xiW w T' i))) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro i _
        have hxi : xiW w (insert e T') i =
            xor8 (if e.1 = i ∨ e.2 = i then xor8 (w e.1) (w e.2) else 0) (xiW w T' i) := by
          unfold xiW; exact Finset.fold_insert he
        rw [hxi, dot3_xor_right, sgnQ_xor]
      rw [hR]
      apply congrArg (· * _)
      have hsub : ({e.1, e.2} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset hsub]
      · rw [Finset.prod_pair hne]; simp [← sgnQ_xor, ← dot3_xor_left]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have hno : ¬(e.1 = i ∨ e.2 = i) := by
          rintro (h1 | h2)
          · exact hi.1 h1.symm
          · exact hi.2 h2.symm
        simp [hno, dot3_zero_right, sgnQ]
  rw [hprod S hSE]
  have hall : ∀ i : Fin 6, sgnQ (dot3 (u i) (xiW w S i)) = 1 := fun i => by
    rw [hC i, dot3_zero_right]; rfl
  simp [hall]

private lemma fold_xor_filter_true {α : Type*} [DecidableEq α] (S : Finset α) (f : α → Bool) :
    S.fold xor false f = (S.filter fun x => f x = true).fold xor false f := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
    rw [Finset.fold_insert ha, Finset.filter_insert]
    by_cases hfa : f a = true
    · rw [ite_eq_left hfa, Finset.fold_insert (by simp [ha]), ih]
    · have hff : f a = false := Bool.eq_false_iff.mpr hfa
      rw [ite_eq_right hfa, hff, Bool.false_xor, ih]

/-- Reconstruct a cokernel subset `S ⊆ E_nz w` uniquely from its free-edge restriction `F = S ∩ freeSet`. -/
def reconstructCoker (w : Fin 6 → Fin 8) (pivots : List (Fin 15 × (Fin 6 → Fin 8)))
    (F : Finset (Fin 6 × Fin 6)) : Finset (Fin 6 × Fin 6) :=
  F ∪ ((pivots.filter fun pu =>
        F.fold xor false (fun e => dot3 (xor8 (pu.2 e.1) (pu.2 e.2)) (xor8 (w e.1) (w e.2)))).map
      (fun pu => edgeAt pu.1)).toFinset

/-- Dual F_2 linear certification lemma: proves `(E_nz w).powerset.filter (isCoker w)` equals
    the tiny list `sMasks.map maskToEdges` WITHOUT enumerating `(E_nz w).powerset`! -/
theorem baseTermW_eq_list_sum (c : Bool) (w : Fin 6 → Fin 8) (eqM nNz : Nat)
    (freeEdges : List (Fin 15)) (pivots : List (Fin 15 × (Fin 6 → Fin 8)))
    (sMasks : List Nat)
    (hEq : E_eq w = maskToEdges eqM)
    (hCardNz : (E_nz w).card = nNz)
    (hCover : ∀ e ∈ E_nz w,
      e ∈ (freeEdges.map edgeAt).toFinset ∨ ∃ pu ∈ pivots, e = edgeAt pu.1)
    (hPivDual : ∀ pu ∈ pivots,
      dot3 (xor8 (pu.2 (edgeAt pu.1).1) (pu.2 (edgeAt pu.1).2))
           (xor8 (w (edgeAt pu.1).1) (w (edgeAt pu.1).2)) = true ∧
      edgeAt pu.1 ∉ (freeEdges.map edgeAt).toFinset ∧
      ∀ e ∈ E_nz w,
        dot3 (xor8 (pu.2 e.1) (pu.2 e.2)) (xor8 (w e.1) (w e.2)) = true →
        e = edgeAt pu.1 ∨ e ∈ (freeEdges.map edgeAt).toFinset)
    (hRecon : ((freeEdges.map edgeAt).toFinset.powerset.image (reconstructCoker w pivots)).filter
        (fun S => S ⊆ E_nz w ∧ isCoker w S) = (sMasks.map maskToEdges).toFinset)
    (hNodup : (sMasks.map maskToEdges).Nodup) :
    baseTermW c w =
      (1 / (2 : ℚ) ^ nNz) *
      (sMasks.map fun sM => baseGraphVSum c (maskToEdges eqM) (maskToEdges sM)).sum := by
  unfold baseTermW
  rw [hEq, hCardNz]
  congr 1
  have hsetEq :
      (E_nz w).powerset.filter (isCoker w) = (sMasks.map maskToEdges).toFinset := by
    rw [← hRecon]
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hSnz, hC⟩
      refine ⟨⟨S ∩ (freeEdges.map edgeAt).toFinset, Finset.inter_subset_right, ?_⟩, hSnz, hC⟩
      -- Prove reconstructCoker w pivots (S ∩ freeSet) = S
      set freeSet := (freeEdges.map edgeAt).toFinset
      have hSE : S ⊆ edgeFinset 6 := Finset.Subset.trans hSnz (Finset.filter_subset _ _)
      have hpivMem : ∀ pu ∈ pivots,
          (edgeAt pu.1 ∈ S) ↔
          (S ∩ freeSet).fold xor false (fun e => dot3 (xor8 (pu.2 e.1) (pu.2 e.2)) (xor8 (w e.1) (w e.2))) = true := by
        intro pu hpu
        rcases hPivDual pu hpu with ⟨hself, hnotfree, hisol⟩
        set f : Fin 6 × Fin 6 → Bool := fun e => dot3 (xor8 (pu.2 e.1) (pu.2 e.2)) (xor8 (w e.1) (w e.2))
        have hzero : S.fold xor false f = false := fold_xor_dual_eq_false w pu.2 hSE hC
        have hpart : S.filter (fun e => f e = true) =
            (if edgeAt pu.1 ∈ S then {edgeAt pu.1} else ∅) ∪
            (S ∩ freeSet).filter (fun e => f e = true) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro ⟨heS, hfe⟩
            rcases hisol e (hSnz heS) hfe with rfl | heF
            · left; simp [heS]
            · right; exact ⟨⟨heS, heF⟩, hfe⟩
          · rintro (h1 | ⟨⟨heS, _⟩, hfe⟩)
            · split_ifs at h1 with hm
              · rw [Finset.mem_singleton.mp h1]; exact ⟨hm, hself⟩
              · exact absurd h1 (Finset.notMem_empty _)
            · exact ⟨heS, hfe⟩
        have hfold_eq :
            S.fold xor false f =
            xor (decide (edgeAt pu.1 ∈ S)) ((S ∩ freeSet).fold xor false f) := by
          rw [fold_xor_filter_true S f, fold_xor_filter_true (S ∩ freeSet) f, hpart]
          by_cases hm : edgeAt pu.1 ∈ S
          · rw [ite_eq_left hm, Finset.singleton_union]
            have hnotmem : edgeAt pu.1 ∉ (S ∩ freeSet).filter (fun e => f e = true) := by
              intro h; exact hnotfree (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).2
            have hfself : f (edgeAt pu.1) = true := hself
            rw [Finset.fold_insert hnotmem, hfself]
            simp [hm]
          · rw [ite_eq_right hm, Finset.empty_union]
            simp [hm]
        rw [hfold_eq] at hzero
        by_cases hm : edgeAt pu.1 ∈ S <;> cases hF : (S ∩ freeSet).fold xor false f <;> simp_all
      ext e
      unfold reconstructCoker
      simp only [Finset.mem_union, Finset.mem_inter, List.mem_toFinset, List.mem_map, List.mem_filter]
      constructor
      · rintro (⟨heS, _⟩ | ⟨pu, ⟨hpu, hcond⟩, rfl⟩)
        · exact heS
        · exact (hpivMem pu hpu).mpr hcond
      · intro heS
        rcases hCover e (hSnz heS) with heF | ⟨pu, hpu, rfl⟩
        · left; exact ⟨heS, heF⟩
        · right; exact ⟨pu, ⟨hpu, (hpivMem pu hpu).mp heS⟩, rfl⟩
    · rintro ⟨_, hSnz, hC⟩
      exact ⟨hSnz, hC⟩
  rw [hsetEq]
  have hsum :
      (∑ S ∈ (sMasks.map maskToEdges).toFinset, baseGraphVSum c (maskToEdges eqM) S) =
      ((sMasks.map maskToEdges).map fun S => baseGraphVSum c (maskToEdges eqM) S).sum := by
    rw [List.sum_toFinset _ hNodup]
  rw [hsum, List.map_map]
  rfl

/-- Single-term S_6 relabeling helper invoking `baseGraphSum_eq_eval2gWalsh`. -/
lemma evalBaseGraphTerm (c : Bool) (eqM sM optEq optS nEq nS : Nat) (σ : Equiv.Perm (Fin 6))
    (hE : permEdges σ (maskToEdges eqM) = maskToEdges optEq)
    (hS : permEdges σ (maskToEdges sM) = maskToEdges optS)
    (hDisj : ∀ k : Fin 15, ¬(((optEq >>> k.val) &&& 1) == 1 ∧ ((optS >>> k.val) &&& 1) == 1))
    (hCardEq : (maskToEdges optEq).card = nEq)
    (hCardS : (maskToEdges optS).card = nS)
    {val : ℚ}
    (hVal : ((16 : ℚ) * (if c then (-1 : ℚ) ^ nS else 1) /
              (200000000000000000000000000000000000000000000000000 : ℚ) ^ nEq) * (eval2gWalsh c optEq optS : ℚ) = val) :
    baseGraphVSum c (maskToEdges eqM) (maskToEdges sM) = val := by
  unfold baseGraphVSum
  have hperm := sum_v_permEdges c σ (maskToEdges_subset sM) (Finset.empty_subset _) (maskToEdges_subset eqM)
  simp only [permEdges, Finset.image_empty, Finset.prod_empty, mul_one] at hperm
  change (∑ v : Fin 6 → Fin 16,
      (∏ e ∈ permEdges σ (maskToEdges sM), sgnQ (xor c (Q4 (xor16 (v e.1) (v e.2))))) *
      (∏ e ∈ permEdges σ (maskToEdges eqM), Wbase4 c (xor16 (v e.1) (v e.2)))) = _ at hperm
  rw [← hperm, hE, hS, baseGraphSum_eq_eval2gWalsh c optEq optS hDisj, hCardEq, hCardS, hVal]

-- ============================================================================
-- 3. GL(3,2), S_5, 792 Monotone 5-tuples, and 26 Orbit Representatives
-- ============================================================================

def gl3Basis (g : Fin 168) : Nat × Nat × Nat :=
  match g.val / 16 with
  | 0 => match g.val % 16 with | 0 => (1, 2, 4) | 1 => (1, 2, 5) | 2 => (1, 2, 6) | 3 => (1, 2, 7) | 4 => (1, 3, 4) | 5 => (1, 3, 5) | 6 => (1, 3, 6) | 7 => (1, 3, 7) | 8 => (1, 4, 2) | 9 => (1, 4, 3) | 10 => (1, 4, 6) | 11 => (1, 4, 7) | 12 => (1, 5, 2) | 13 => (1, 5, 3) | 14 => (1, 5, 6) | 15 => (1, 5, 7) | _ => (1, 2, 4)
  | 1 => match g.val % 16 with | 0 => (1, 6, 2) | 1 => (1, 6, 3) | 2 => (1, 6, 4) | 3 => (1, 6, 5) | 4 => (1, 7, 2) | 5 => (1, 7, 3) | 6 => (1, 7, 4) | 7 => (1, 7, 5) | 8 => (2, 1, 4) | 9 => (2, 1, 5) | 10 => (2, 1, 6) | 11 => (2, 1, 7) | 12 => (2, 3, 4) | 13 => (2, 3, 5) | 14 => (2, 3, 6) | 15 => (2, 3, 7) | _ => (1, 2, 4)
  | 2 => match g.val % 16 with | 0 => (2, 4, 1) | 1 => (2, 4, 3) | 2 => (2, 4, 5) | 3 => (2, 4, 7) | 4 => (2, 5, 1) | 5 => (2, 5, 3) | 6 => (2, 5, 4) | 7 => (2, 5, 6) | 8 => (2, 6, 1) | 9 => (2, 6, 3) | 10 => (2, 6, 5) | 11 => (2, 6, 7) | 12 => (2, 7, 1) | 13 => (2, 7, 3) | 14 => (2, 7, 4) | 15 => (2, 7, 6) | _ => (1, 2, 4)
  | 3 => match g.val % 16 with | 0 => (3, 1, 4) | 1 => (3, 1, 5) | 2 => (3, 1, 6) | 3 => (3, 1, 7) | 4 => (3, 2, 4) | 5 => (3, 2, 5) | 6 => (3, 2, 6) | 7 => (3, 2, 7) | 8 => (3, 4, 1) | 9 => (3, 4, 2) | 10 => (3, 4, 5) | 11 => (3, 4, 6) | 12 => (3, 5, 1) | 13 => (3, 5, 2) | 14 => (3, 5, 4) | 15 => (3, 5, 7) | _ => (1, 2, 4)
  | 4 => match g.val % 16 with | 0 => (3, 6, 1) | 1 => (3, 6, 2) | 2 => (3, 6, 4) | 3 => (3, 6, 7) | 4 => (3, 7, 1) | 5 => (3, 7, 2) | 6 => (3, 7, 5) | 7 => (3, 7, 6) | 8 => (4, 1, 2) | 9 => (4, 1, 3) | 10 => (4, 1, 6) | 11 => (4, 1, 7) | 12 => (4, 2, 1) | 13 => (4, 2, 3) | 14 => (4, 2, 5) | 15 => (4, 2, 7) | _ => (1, 2, 4)
  | 5 => match g.val % 16 with | 0 => (4, 3, 1) | 1 => (4, 3, 2) | 2 => (4, 3, 5) | 3 => (4, 3, 6) | 4 => (4, 5, 2) | 5 => (4, 5, 3) | 6 => (4, 5, 6) | 7 => (4, 5, 7) | 8 => (4, 6, 1) | 9 => (4, 6, 3) | 10 => (4, 6, 5) | 11 => (4, 6, 7) | 12 => (4, 7, 1) | 13 => (4, 7, 2) | 14 => (4, 7, 5) | 15 => (4, 7, 6) | _ => (1, 2, 4)
  | 6 => match g.val % 16 with | 0 => (5, 1, 2) | 1 => (5, 1, 3) | 2 => (5, 1, 6) | 3 => (5, 1, 7) | 4 => (5, 2, 1) | 5 => (5, 2, 3) | 6 => (5, 2, 4) | 7 => (5, 2, 6) | 8 => (5, 3, 1) | 9 => (5, 3, 2) | 10 => (5, 3, 4) | 11 => (5, 3, 7) | 12 => (5, 4, 2) | 13 => (5, 4, 3) | 14 => (5, 4, 6) | 15 => (5, 4, 7) | _ => (1, 2, 4)
  | 7 => match g.val % 16 with | 0 => (5, 6, 1) | 1 => (5, 6, 2) | 2 => (5, 6, 4) | 3 => (5, 6, 7) | 4 => (5, 7, 1) | 5 => (5, 7, 3) | 6 => (5, 7, 4) | 7 => (5, 7, 6) | 8 => (6, 1, 2) | 9 => (6, 1, 3) | 10 => (6, 1, 4) | 11 => (6, 1, 5) | 12 => (6, 2, 1) | 13 => (6, 2, 3) | 14 => (6, 2, 5) | 15 => (6, 2, 7) | _ => (1, 2, 4)
  | 8 => match g.val % 16 with | 0 => (6, 3, 1) | 1 => (6, 3, 2) | 2 => (6, 3, 4) | 3 => (6, 3, 7) | 4 => (6, 4, 1) | 5 => (6, 4, 3) | 6 => (6, 4, 5) | 7 => (6, 4, 7) | 8 => (6, 5, 1) | 9 => (6, 5, 2) | 10 => (6, 5, 4) | 11 => (6, 5, 7) | 12 => (6, 7, 2) | 13 => (6, 7, 3) | 14 => (6, 7, 4) | 15 => (6, 7, 5) | _ => (1, 2, 4)
  | 9 => match g.val % 16 with | 0 => (7, 1, 2) | 1 => (7, 1, 3) | 2 => (7, 1, 4) | 3 => (7, 1, 5) | 4 => (7, 2, 1) | 5 => (7, 2, 3) | 6 => (7, 2, 4) | 7 => (7, 2, 6) | 8 => (7, 3, 1) | 9 => (7, 3, 2) | 10 => (7, 3, 5) | 11 => (7, 3, 6) | 12 => (7, 4, 1) | 13 => (7, 4, 2) | 14 => (7, 4, 5) | 15 => (7, 4, 6) | _ => (1, 2, 4)
  | 10 => match g.val % 16 with | 0 => (7, 5, 1) | 1 => (7, 5, 3) | 2 => (7, 5, 4) | 3 => (7, 5, 6) | 4 => (7, 6, 2) | 5 => (7, 6, 3) | 6 => (7, 6, 4) | 7 => (7, 6, 5) | _ => (1, 2, 4)
  | _ => (1, 2, 4)

/-- Linear map `gl3 g : Fin 8 → Fin 8` for `g : Fin 168`. -/
def gl3 (g : Fin 168) (x : Fin 8) : Fin 8 :=
  let (a, b, c) := gl3Basis g
  let y := (if (x.val &&& 1) != 0 then a else 0)
       ^^^ (if (x.val &&& 2) != 0 then b else 0)
       ^^^ (if (x.val &&& 4) != 0 then c else 0)
  ⟨y % 8, Nat.mod_lt _ (by decide)⟩

def gl3Inv (g : Fin 168) : Fin 168 :=
  match g.val / 16 with
  | 0 => match g.val % 16 with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨4, by decide⟩ | 5 => ⟨5, by decide⟩ | 6 => ⟨7, by decide⟩ | 7 => ⟨6, by decide⟩ | 8 => ⟨8, by decide⟩ | 9 => ⟨12, by decide⟩ | 10 => ⟨16, by decide⟩ | 11 => ⟨20, by decide⟩ | 12 => ⟨9, by decide⟩ | 13 => ⟨13, by decide⟩ | 14 => ⟨21, by decide⟩ | 15 => ⟨17, by decide⟩ | _ => 0
  | 1 => match g.val % 16 with | 0 => ⟨10, by decide⟩ | 1 => ⟨15, by decide⟩ | 2 => ⟨18, by decide⟩ | 3 => ⟨23, by decide⟩ | 4 => ⟨11, by decide⟩ | 5 => ⟨14, by decide⟩ | 6 => ⟨22, by decide⟩ | 7 => ⟨19, by decide⟩ | 8 => ⟨24, by decide⟩ | 9 => ⟨26, by decide⟩ | 10 => ⟨25, by decide⟩ | 11 => ⟨27, by decide⟩ | 12 => ⟨48, by decide⟩ | 13 => ⟨51, by decide⟩ | 14 => ⟨49, by decide⟩ | 15 => ⟨50, by decide⟩ | _ => 0
  | 2 => match g.val % 16 with | 0 => ⟨72, by decide⟩ | 1 => ⟨96, by decide⟩ | 2 => ⟨120, by decide⟩ | 3 => ⟨144, by decide⟩ | 4 => ⟨74, by decide⟩ | 5 => ⟨99, by decide⟩ | 6 => ⟨122, by decide⟩ | 7 => ⟨147, by decide⟩ | 8 => ⟨73, by decide⟩ | 9 => ⟨97, by decide⟩ | 10 => ⟨145, by decide⟩ | 11 => ⟨121, by decide⟩ | 12 => ⟨75, by decide⟩ | 13 => ⟨98, by decide⟩ | 14 => ⟨146, by decide⟩ | 15 => ⟨123, by decide⟩ | _ => 0
  | 3 => match g.val % 16 with | 0 => ⟨28, by decide⟩ | 1 => ⟨30, by decide⟩ | 2 => ⟨31, by decide⟩ | 3 => ⟨29, by decide⟩ | 4 => ⟨52, by decide⟩ | 5 => ⟨55, by decide⟩ | 6 => ⟨54, by decide⟩ | 7 => ⟨53, by decide⟩ | 8 => ⟨84, by decide⟩ | 9 => ⟨108, by decide⟩ | 10 => ⟨140, by decide⟩ | 11 => ⟨164, by decide⟩ | 12 => ⟨86, by decide⟩ | 13 => ⟨111, by decide⟩ | 14 => ⟨142, by decide⟩ | 15 => ⟨167, by decide⟩ | _ => 0
  | 4 => match g.val % 16 with | 0 => ⟨87, by decide⟩ | 1 => ⟨110, by decide⟩ | 2 => ⟨166, by decide⟩ | 3 => ⟨143, by decide⟩ | 4 => ⟨85, by decide⟩ | 5 => ⟨109, by decide⟩ | 6 => ⟨165, by decide⟩ | 7 => ⟨141, by decide⟩ | 8 => ⟨32, by decide⟩ | 9 => ⟨40, by decide⟩ | 10 => ⟨36, by decide⟩ | 11 => ⟨44, by decide⟩ | 12 => ⟨76, by decide⟩ | 13 => ⟨124, by decide⟩ | 14 => ⟨100, by decide⟩ | 15 => ⟨148, by decide⟩ | _ => 0
  | 5 => match g.val % 16 with | 0 => ⟨88, by decide⟩ | 1 => ⟨132, by decide⟩ | 2 => ⟨116, by decide⟩ | 3 => ⟨160, by decide⟩ | 4 => ⟨56, by decide⟩ | 5 => ⟨68, by decide⟩ | 6 => ⟨60, by decide⟩ | 7 => ⟨64, by decide⟩ | 8 => ⟨80, by decide⟩ | 9 => ⟨152, by decide⟩ | 10 => ⟨104, by decide⟩ | 11 => ⟨128, by decide⟩ | 12 => ⟨92, by decide⟩ | 13 => ⟨156, by decide⟩ | 14 => ⟨112, by decide⟩ | 15 => ⟨136, by decide⟩ | _ => 0
  | 6 => match g.val % 16 with | 0 => ⟨33, by decide⟩ | 1 => ⟨41, by decide⟩ | 2 => ⟨45, by decide⟩ | 3 => ⟨37, by decide⟩ | 4 => ⟨78, by decide⟩ | 5 => ⟨127, by decide⟩ | 6 => ⟨102, by decide⟩ | 7 => ⟨151, by decide⟩ | 8 => ⟨90, by decide⟩ | 9 => ⟨135, by decide⟩ | 10 => ⟨118, by decide⟩ | 11 => ⟨163, by decide⟩ | 12 => ⟨57, by decide⟩ | 13 => ⟨69, by decide⟩ | 14 => ⟨65, by decide⟩ | 15 => ⟨61, by decide⟩ | _ => 0
  | 7 => match g.val % 16 with | 0 => ⟨94, by decide⟩ | 1 => ⟨159, by decide⟩ | 2 => ⟨114, by decide⟩ | 3 => ⟨139, by decide⟩ | 4 => ⟨82, by decide⟩ | 5 => ⟨155, by decide⟩ | 6 => ⟨106, by decide⟩ | 7 => ⟨131, by decide⟩ | 8 => ⟨34, by decide⟩ | 9 => ⟨43, by decide⟩ | 10 => ⟨38, by decide⟩ | 11 => ⟨47, by decide⟩ | 12 => ⟨77, by decide⟩ | 13 => ⟨125, by decide⟩ | 14 => ⟨149, by decide⟩ | 15 => ⟨101, by decide⟩ | _ => 0
  | 8 => match g.val % 16 with | 0 => ⟨91, by decide⟩ | 1 => ⟨134, by decide⟩ | 2 => ⟨162, by decide⟩ | 3 => ⟨119, by decide⟩ | 4 => ⟨81, by decide⟩ | 5 => ⟨153, by decide⟩ | 6 => ⟨129, by decide⟩ | 7 => ⟨105, by decide⟩ | 8 => ⟨95, by decide⟩ | 9 => ⟨158, by decide⟩ | 10 => ⟨138, by decide⟩ | 11 => ⟨115, by decide⟩ | 12 => ⟨58, by decide⟩ | 13 => ⟨71, by decide⟩ | 14 => ⟨62, by decide⟩ | 15 => ⟨67, by decide⟩ | _ => 0
  | 9 => match g.val % 16 with | 0 => ⟨35, by decide⟩ | 1 => ⟨42, by decide⟩ | 2 => ⟨46, by decide⟩ | 3 => ⟨39, by decide⟩ | 4 => ⟨79, by decide⟩ | 5 => ⟨126, by decide⟩ | 6 => ⟨150, by decide⟩ | 7 => ⟨103, by decide⟩ | 8 => ⟨89, by decide⟩ | 9 => ⟨133, by decide⟩ | 10 => ⟨161, by decide⟩ | 11 => ⟨117, by decide⟩ | 12 => ⟨93, by decide⟩ | 13 => ⟨157, by decide⟩ | 14 => ⟨137, by decide⟩ | 15 => ⟨113, by decide⟩ | _ => 0
  | 10 => match g.val % 16 with | 0 => ⟨83, by decide⟩ | 1 => ⟨154, by decide⟩ | 2 => ⟨130, by decide⟩ | 3 => ⟨107, by decide⟩ | 4 => ⟨59, by decide⟩ | 5 => ⟨70, by decide⟩ | 6 => ⟨66, by decide⟩ | 7 => ⟨63, by decide⟩ | _ => 0
  | _ => 0

lemma gl3_linear (g : Fin 168) (x y : Fin 8) : gl3 g (xor8 x y) = xor8 (gl3 g x) (gl3 g y) := by
  have hlin : ∀ a b c : Fin 8, ∀ x y : Fin 8,
      let f : Fin 8 → Fin 8 := fun z =>
        ⟨((if (z.val &&& 1) != 0 then a.val else 0) ^^^
          (if (z.val &&& 2) != 0 then b.val else 0) ^^^
          (if (z.val &&& 4) != 0 then c.val else 0)) % 8, Nat.mod_lt _ (by decide)⟩
      f (xor8 x y) = xor8 (f x) (f y) := by decide
  have hlt : ∀ g : Fin 168, (gl3Basis g).1 < 8 ∧ (gl3Basis g).2.1 < 8 ∧ (gl3Basis g).2.2 < 8 := by decide +kernel
  rcases hlt g with ⟨ha, hb, hc⟩
  exact hlin ⟨(gl3Basis g).1, ha⟩ ⟨(gl3Basis g).2.1, hb⟩ ⟨(gl3Basis g).2.2, hc⟩ x y

lemma gl3_zero (g : Fin 168) : gl3 g 0 = 0 := by
  unfold gl3; simp

lemma gl3_left_inv (g : Fin 168) (x : Fin 8) : gl3 (gl3Inv g) (gl3 g x) = x := by
  decide +revert +kernel

lemma gl3_injective (g : Fin 168) : Function.Injective (gl3 g) := fun x y h => by
  have := congrArg (gl3 (gl3Inv g)) h
  rwa [gl3_left_inv, gl3_left_inv] at this

def perm5Tuple (p : Fin 120) : Nat × Nat × Nat × Nat × Nat :=
  match p.val / 16 with
  | 0 => match p.val % 16 with | 0 => (0, 1, 2, 3, 4) | 1 => (0, 1, 2, 4, 3) | 2 => (0, 1, 3, 2, 4) | 3 => (0, 1, 3, 4, 2) | 4 => (0, 1, 4, 2, 3) | 5 => (0, 1, 4, 3, 2) | 6 => (0, 2, 1, 3, 4) | 7 => (0, 2, 1, 4, 3) | 8 => (0, 2, 3, 1, 4) | 9 => (0, 2, 3, 4, 1) | 10 => (0, 2, 4, 1, 3) | 11 => (0, 2, 4, 3, 1) | 12 => (0, 3, 1, 2, 4) | 13 => (0, 3, 1, 4, 2) | 14 => (0, 3, 2, 1, 4) | 15 => (0, 3, 2, 4, 1) | _ => (0, 1, 2, 3, 4)
  | 1 => match p.val % 16 with | 0 => (0, 3, 4, 1, 2) | 1 => (0, 3, 4, 2, 1) | 2 => (0, 4, 1, 2, 3) | 3 => (0, 4, 1, 3, 2) | 4 => (0, 4, 2, 1, 3) | 5 => (0, 4, 2, 3, 1) | 6 => (0, 4, 3, 1, 2) | 7 => (0, 4, 3, 2, 1) | 8 => (1, 0, 2, 3, 4) | 9 => (1, 0, 2, 4, 3) | 10 => (1, 0, 3, 2, 4) | 11 => (1, 0, 3, 4, 2) | 12 => (1, 0, 4, 2, 3) | 13 => (1, 0, 4, 3, 2) | 14 => (1, 2, 0, 3, 4) | 15 => (1, 2, 0, 4, 3) | _ => (0, 1, 2, 3, 4)
  | 2 => match p.val % 16 with | 0 => (1, 2, 3, 0, 4) | 1 => (1, 2, 3, 4, 0) | 2 => (1, 2, 4, 0, 3) | 3 => (1, 2, 4, 3, 0) | 4 => (1, 3, 0, 2, 4) | 5 => (1, 3, 0, 4, 2) | 6 => (1, 3, 2, 0, 4) | 7 => (1, 3, 2, 4, 0) | 8 => (1, 3, 4, 0, 2) | 9 => (1, 3, 4, 2, 0) | 10 => (1, 4, 0, 2, 3) | 11 => (1, 4, 0, 3, 2) | 12 => (1, 4, 2, 0, 3) | 13 => (1, 4, 2, 3, 0) | 14 => (1, 4, 3, 0, 2) | 15 => (1, 4, 3, 2, 0) | _ => (0, 1, 2, 3, 4)
  | 3 => match p.val % 16 with | 0 => (2, 0, 1, 3, 4) | 1 => (2, 0, 1, 4, 3) | 2 => (2, 0, 3, 1, 4) | 3 => (2, 0, 3, 4, 1) | 4 => (2, 0, 4, 1, 3) | 5 => (2, 0, 4, 3, 1) | 6 => (2, 1, 0, 3, 4) | 7 => (2, 1, 0, 4, 3) | 8 => (2, 1, 3, 0, 4) | 9 => (2, 1, 3, 4, 0) | 10 => (2, 1, 4, 0, 3) | 11 => (2, 1, 4, 3, 0) | 12 => (2, 3, 0, 1, 4) | 13 => (2, 3, 0, 4, 1) | 14 => (2, 3, 1, 0, 4) | 15 => (2, 3, 1, 4, 0) | _ => (0, 1, 2, 3, 4)
  | 4 => match p.val % 16 with | 0 => (2, 3, 4, 0, 1) | 1 => (2, 3, 4, 1, 0) | 2 => (2, 4, 0, 1, 3) | 3 => (2, 4, 0, 3, 1) | 4 => (2, 4, 1, 0, 3) | 5 => (2, 4, 1, 3, 0) | 6 => (2, 4, 3, 0, 1) | 7 => (2, 4, 3, 1, 0) | 8 => (3, 0, 1, 2, 4) | 9 => (3, 0, 1, 4, 2) | 10 => (3, 0, 2, 1, 4) | 11 => (3, 0, 2, 4, 1) | 12 => (3, 0, 4, 1, 2) | 13 => (3, 0, 4, 2, 1) | 14 => (3, 1, 0, 2, 4) | 15 => (3, 1, 0, 4, 2) | _ => (0, 1, 2, 3, 4)
  | 5 => match p.val % 16 with | 0 => (3, 1, 2, 0, 4) | 1 => (3, 1, 2, 4, 0) | 2 => (3, 1, 4, 0, 2) | 3 => (3, 1, 4, 2, 0) | 4 => (3, 2, 0, 1, 4) | 5 => (3, 2, 0, 4, 1) | 6 => (3, 2, 1, 0, 4) | 7 => (3, 2, 1, 4, 0) | 8 => (3, 2, 4, 0, 1) | 9 => (3, 2, 4, 1, 0) | 10 => (3, 4, 0, 1, 2) | 11 => (3, 4, 0, 2, 1) | 12 => (3, 4, 1, 0, 2) | 13 => (3, 4, 1, 2, 0) | 14 => (3, 4, 2, 0, 1) | 15 => (3, 4, 2, 1, 0) | _ => (0, 1, 2, 3, 4)
  | 6 => match p.val % 16 with | 0 => (4, 0, 1, 2, 3) | 1 => (4, 0, 1, 3, 2) | 2 => (4, 0, 2, 1, 3) | 3 => (4, 0, 2, 3, 1) | 4 => (4, 0, 3, 1, 2) | 5 => (4, 0, 3, 2, 1) | 6 => (4, 1, 0, 2, 3) | 7 => (4, 1, 0, 3, 2) | 8 => (4, 1, 2, 0, 3) | 9 => (4, 1, 2, 3, 0) | 10 => (4, 1, 3, 0, 2) | 11 => (4, 1, 3, 2, 0) | 12 => (4, 2, 0, 1, 3) | 13 => (4, 2, 0, 3, 1) | 14 => (4, 2, 1, 0, 3) | 15 => (4, 2, 1, 3, 0) | _ => (0, 1, 2, 3, 4)
  | 7 => match p.val % 16 with | 0 => (4, 2, 3, 0, 1) | 1 => (4, 2, 3, 1, 0) | 2 => (4, 3, 0, 1, 2) | 3 => (4, 3, 0, 2, 1) | 4 => (4, 3, 1, 0, 2) | 5 => (4, 3, 1, 2, 0) | 6 => (4, 3, 2, 0, 1) | 7 => (4, 3, 2, 1, 0) | _ => (0, 1, 2, 3, 4)
  | _ => (0, 1, 2, 3, 4)

def perm5InvIdx (p : Fin 120) : Fin 120 :=
  match p.val / 16 with
  | 0 => match p.val % 16 with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨4, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨5, by decide⟩ | 6 => ⟨6, by decide⟩ | 7 => ⟨7, by decide⟩ | 8 => ⟨12, by decide⟩ | 9 => ⟨18, by decide⟩ | 10 => ⟨13, by decide⟩ | 11 => ⟨19, by decide⟩ | 12 => ⟨8, by decide⟩ | 13 => ⟨10, by decide⟩ | 14 => ⟨14, by decide⟩ | 15 => ⟨20, by decide⟩ | _ => 0
  | 1 => match p.val % 16 with | 0 => ⟨16, by decide⟩ | 1 => ⟨22, by decide⟩ | 2 => ⟨9, by decide⟩ | 3 => ⟨11, by decide⟩ | 4 => ⟨15, by decide⟩ | 5 => ⟨21, by decide⟩ | 6 => ⟨17, by decide⟩ | 7 => ⟨23, by decide⟩ | 8 => ⟨24, by decide⟩ | 9 => ⟨25, by decide⟩ | 10 => ⟨26, by decide⟩ | 11 => ⟨28, by decide⟩ | 12 => ⟨27, by decide⟩ | 13 => ⟨29, by decide⟩ | 14 => ⟨48, by decide⟩ | 15 => ⟨49, by decide⟩ | _ => 0
  | 2 => match p.val % 16 with | 0 => ⟨72, by decide⟩ | 1 => ⟨96, by decide⟩ | 2 => ⟨73, by decide⟩ | 3 => ⟨97, by decide⟩ | 4 => ⟨50, by decide⟩ | 5 => ⟨52, by decide⟩ | 6 => ⟨74, by decide⟩ | 7 => ⟨98, by decide⟩ | 8 => ⟨76, by decide⟩ | 9 => ⟨100, by decide⟩ | 10 => ⟨51, by decide⟩ | 11 => ⟨53, by decide⟩ | 12 => ⟨75, by decide⟩ | 13 => ⟨99, by decide⟩ | 14 => ⟨77, by decide⟩ | 15 => ⟨101, by decide⟩ | _ => 0
  | 3 => match p.val % 16 with | 0 => ⟨30, by decide⟩ | 1 => ⟨31, by decide⟩ | 2 => ⟨36, by decide⟩ | 3 => ⟨42, by decide⟩ | 4 => ⟨37, by decide⟩ | 5 => ⟨43, by decide⟩ | 6 => ⟨54, by decide⟩ | 7 => ⟨55, by decide⟩ | 8 => ⟨78, by decide⟩ | 9 => ⟨102, by decide⟩ | 10 => ⟨79, by decide⟩ | 11 => ⟨103, by decide⟩ | 12 => ⟨60, by decide⟩ | 13 => ⟨66, by decide⟩ | 14 => ⟨84, by decide⟩ | 15 => ⟨108, by decide⟩ | _ => 0
  | 4 => match p.val % 16 with | 0 => ⟨90, by decide⟩ | 1 => ⟨114, by decide⟩ | 2 => ⟨61, by decide⟩ | 3 => ⟨67, by decide⟩ | 4 => ⟨85, by decide⟩ | 5 => ⟨109, by decide⟩ | 6 => ⟨91, by decide⟩ | 7 => ⟨115, by decide⟩ | 8 => ⟨32, by decide⟩ | 9 => ⟨34, by decide⟩ | 10 => ⟨38, by decide⟩ | 11 => ⟨44, by decide⟩ | 12 => ⟨40, by decide⟩ | 13 => ⟨46, by decide⟩ | 14 => ⟨56, by decide⟩ | 15 => ⟨58, by decide⟩ | _ => 0
  | 5 => match p.val % 16 with | 0 => ⟨80, by decide⟩ | 1 => ⟨104, by decide⟩ | 2 => ⟨82, by decide⟩ | 3 => ⟨106, by decide⟩ | 4 => ⟨62, by decide⟩ | 5 => ⟨68, by decide⟩ | 6 => ⟨86, by decide⟩ | 7 => ⟨110, by decide⟩ | 8 => ⟨92, by decide⟩ | 9 => ⟨116, by decide⟩ | 10 => ⟨64, by decide⟩ | 11 => ⟨70, by decide⟩ | 12 => ⟨88, by decide⟩ | 13 => ⟨112, by decide⟩ | 14 => ⟨94, by decide⟩ | 15 => ⟨118, by decide⟩ | _ => 0
  | 6 => match p.val % 16 with | 0 => ⟨33, by decide⟩ | 1 => ⟨35, by decide⟩ | 2 => ⟨39, by decide⟩ | 3 => ⟨45, by decide⟩ | 4 => ⟨41, by decide⟩ | 5 => ⟨47, by decide⟩ | 6 => ⟨57, by decide⟩ | 7 => ⟨59, by decide⟩ | 8 => ⟨81, by decide⟩ | 9 => ⟨105, by decide⟩ | 10 => ⟨83, by decide⟩ | 11 => ⟨107, by decide⟩ | 12 => ⟨63, by decide⟩ | 13 => ⟨69, by decide⟩ | 14 => ⟨87, by decide⟩ | 15 => ⟨111, by decide⟩ | _ => 0
  | 7 => match p.val % 16 with | 0 => ⟨93, by decide⟩ | 1 => ⟨117, by decide⟩ | 2 => ⟨65, by decide⟩ | 3 => ⟨71, by decide⟩ | 4 => ⟨89, by decide⟩ | 5 => ⟨113, by decide⟩ | 6 => ⟨95, by decide⟩ | 7 => ⟨119, by decide⟩ | _ => 0
  | _ => 0

def perm5Apply (p : Fin 120) (i : Fin 5) : Fin 5 :=
  let (a, b, c, d, e) := perm5Tuple p
  let v := match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e
  ⟨v % 5, Nat.mod_lt _ (by decide)⟩

lemma perm5Apply_left_inv (p : Fin 120) (i : Fin 5) :
    perm5Apply (perm5InvIdx p) (perm5Apply p i) = i := by
  decide +revert +kernel

lemma perm5Apply_right_inv (p : Fin 120) (i : Fin 5) :
    perm5Apply p (perm5Apply (perm5InvIdx p) i) = i := by
  decide +revert +kernel

/-- Explicit `p`-th permutation of `Fin 5`. -/
def perm5Equiv (p : Fin 120) : Equiv.Perm (Fin 5) where
  toFun := perm5Apply p
  invFun := perm5Apply (perm5InvIdx p)
  left_inv := perm5Apply_left_inv p
  right_inv := perm5Apply_right_inv p

def mono5Tuple (i : Fin 792) : Nat × Nat × Nat × Nat × Nat :=
  match i.val / 256 with
  | 0 => match (i.val % 256) / 16 with
    | 0 => match i.val % 16 with | 0 => (0, 0, 0, 0, 0) | 1 => (0, 0, 0, 0, 1) | 2 => (0, 0, 0, 0, 2) | 3 => (0, 0, 0, 0, 3) | 4 => (0, 0, 0, 0, 4) | 5 => (0, 0, 0, 0, 5) | 6 => (0, 0, 0, 0, 6) | 7 => (0, 0, 0, 0, 7) | 8 => (0, 0, 0, 1, 1) | 9 => (0, 0, 0, 1, 2) | 10 => (0, 0, 0, 1, 3) | 11 => (0, 0, 0, 1, 4) | 12 => (0, 0, 0, 1, 5) | 13 => (0, 0, 0, 1, 6) | 14 => (0, 0, 0, 1, 7) | 15 => (0, 0, 0, 2, 2) | _ => (0, 0, 0, 0, 0)
    | 1 => match i.val % 16 with | 0 => (0, 0, 0, 2, 3) | 1 => (0, 0, 0, 2, 4) | 2 => (0, 0, 0, 2, 5) | 3 => (0, 0, 0, 2, 6) | 4 => (0, 0, 0, 2, 7) | 5 => (0, 0, 0, 3, 3) | 6 => (0, 0, 0, 3, 4) | 7 => (0, 0, 0, 3, 5) | 8 => (0, 0, 0, 3, 6) | 9 => (0, 0, 0, 3, 7) | 10 => (0, 0, 0, 4, 4) | 11 => (0, 0, 0, 4, 5) | 12 => (0, 0, 0, 4, 6) | 13 => (0, 0, 0, 4, 7) | 14 => (0, 0, 0, 5, 5) | 15 => (0, 0, 0, 5, 6) | _ => (0, 0, 0, 0, 0)
    | 2 => match i.val % 16 with | 0 => (0, 0, 0, 5, 7) | 1 => (0, 0, 0, 6, 6) | 2 => (0, 0, 0, 6, 7) | 3 => (0, 0, 0, 7, 7) | 4 => (0, 0, 1, 1, 1) | 5 => (0, 0, 1, 1, 2) | 6 => (0, 0, 1, 1, 3) | 7 => (0, 0, 1, 1, 4) | 8 => (0, 0, 1, 1, 5) | 9 => (0, 0, 1, 1, 6) | 10 => (0, 0, 1, 1, 7) | 11 => (0, 0, 1, 2, 2) | 12 => (0, 0, 1, 2, 3) | 13 => (0, 0, 1, 2, 4) | 14 => (0, 0, 1, 2, 5) | 15 => (0, 0, 1, 2, 6) | _ => (0, 0, 0, 0, 0)
    | 3 => match i.val % 16 with | 0 => (0, 0, 1, 2, 7) | 1 => (0, 0, 1, 3, 3) | 2 => (0, 0, 1, 3, 4) | 3 => (0, 0, 1, 3, 5) | 4 => (0, 0, 1, 3, 6) | 5 => (0, 0, 1, 3, 7) | 6 => (0, 0, 1, 4, 4) | 7 => (0, 0, 1, 4, 5) | 8 => (0, 0, 1, 4, 6) | 9 => (0, 0, 1, 4, 7) | 10 => (0, 0, 1, 5, 5) | 11 => (0, 0, 1, 5, 6) | 12 => (0, 0, 1, 5, 7) | 13 => (0, 0, 1, 6, 6) | 14 => (0, 0, 1, 6, 7) | 15 => (0, 0, 1, 7, 7) | _ => (0, 0, 0, 0, 0)
    | 4 => match i.val % 16 with | 0 => (0, 0, 2, 2, 2) | 1 => (0, 0, 2, 2, 3) | 2 => (0, 0, 2, 2, 4) | 3 => (0, 0, 2, 2, 5) | 4 => (0, 0, 2, 2, 6) | 5 => (0, 0, 2, 2, 7) | 6 => (0, 0, 2, 3, 3) | 7 => (0, 0, 2, 3, 4) | 8 => (0, 0, 2, 3, 5) | 9 => (0, 0, 2, 3, 6) | 10 => (0, 0, 2, 3, 7) | 11 => (0, 0, 2, 4, 4) | 12 => (0, 0, 2, 4, 5) | 13 => (0, 0, 2, 4, 6) | 14 => (0, 0, 2, 4, 7) | 15 => (0, 0, 2, 5, 5) | _ => (0, 0, 0, 0, 0)
    | 5 => match i.val % 16 with | 0 => (0, 0, 2, 5, 6) | 1 => (0, 0, 2, 5, 7) | 2 => (0, 0, 2, 6, 6) | 3 => (0, 0, 2, 6, 7) | 4 => (0, 0, 2, 7, 7) | 5 => (0, 0, 3, 3, 3) | 6 => (0, 0, 3, 3, 4) | 7 => (0, 0, 3, 3, 5) | 8 => (0, 0, 3, 3, 6) | 9 => (0, 0, 3, 3, 7) | 10 => (0, 0, 3, 4, 4) | 11 => (0, 0, 3, 4, 5) | 12 => (0, 0, 3, 4, 6) | 13 => (0, 0, 3, 4, 7) | 14 => (0, 0, 3, 5, 5) | 15 => (0, 0, 3, 5, 6) | _ => (0, 0, 0, 0, 0)
    | 6 => match i.val % 16 with | 0 => (0, 0, 3, 5, 7) | 1 => (0, 0, 3, 6, 6) | 2 => (0, 0, 3, 6, 7) | 3 => (0, 0, 3, 7, 7) | 4 => (0, 0, 4, 4, 4) | 5 => (0, 0, 4, 4, 5) | 6 => (0, 0, 4, 4, 6) | 7 => (0, 0, 4, 4, 7) | 8 => (0, 0, 4, 5, 5) | 9 => (0, 0, 4, 5, 6) | 10 => (0, 0, 4, 5, 7) | 11 => (0, 0, 4, 6, 6) | 12 => (0, 0, 4, 6, 7) | 13 => (0, 0, 4, 7, 7) | 14 => (0, 0, 5, 5, 5) | 15 => (0, 0, 5, 5, 6) | _ => (0, 0, 0, 0, 0)
    | 7 => match i.val % 16 with | 0 => (0, 0, 5, 5, 7) | 1 => (0, 0, 5, 6, 6) | 2 => (0, 0, 5, 6, 7) | 3 => (0, 0, 5, 7, 7) | 4 => (0, 0, 6, 6, 6) | 5 => (0, 0, 6, 6, 7) | 6 => (0, 0, 6, 7, 7) | 7 => (0, 0, 7, 7, 7) | 8 => (0, 1, 1, 1, 1) | 9 => (0, 1, 1, 1, 2) | 10 => (0, 1, 1, 1, 3) | 11 => (0, 1, 1, 1, 4) | 12 => (0, 1, 1, 1, 5) | 13 => (0, 1, 1, 1, 6) | 14 => (0, 1, 1, 1, 7) | 15 => (0, 1, 1, 2, 2) | _ => (0, 0, 0, 0, 0)
    | 8 => match i.val % 16 with | 0 => (0, 1, 1, 2, 3) | 1 => (0, 1, 1, 2, 4) | 2 => (0, 1, 1, 2, 5) | 3 => (0, 1, 1, 2, 6) | 4 => (0, 1, 1, 2, 7) | 5 => (0, 1, 1, 3, 3) | 6 => (0, 1, 1, 3, 4) | 7 => (0, 1, 1, 3, 5) | 8 => (0, 1, 1, 3, 6) | 9 => (0, 1, 1, 3, 7) | 10 => (0, 1, 1, 4, 4) | 11 => (0, 1, 1, 4, 5) | 12 => (0, 1, 1, 4, 6) | 13 => (0, 1, 1, 4, 7) | 14 => (0, 1, 1, 5, 5) | 15 => (0, 1, 1, 5, 6) | _ => (0, 0, 0, 0, 0)
    | 9 => match i.val % 16 with | 0 => (0, 1, 1, 5, 7) | 1 => (0, 1, 1, 6, 6) | 2 => (0, 1, 1, 6, 7) | 3 => (0, 1, 1, 7, 7) | 4 => (0, 1, 2, 2, 2) | 5 => (0, 1, 2, 2, 3) | 6 => (0, 1, 2, 2, 4) | 7 => (0, 1, 2, 2, 5) | 8 => (0, 1, 2, 2, 6) | 9 => (0, 1, 2, 2, 7) | 10 => (0, 1, 2, 3, 3) | 11 => (0, 1, 2, 3, 4) | 12 => (0, 1, 2, 3, 5) | 13 => (0, 1, 2, 3, 6) | 14 => (0, 1, 2, 3, 7) | 15 => (0, 1, 2, 4, 4) | _ => (0, 0, 0, 0, 0)
    | 10 => match i.val % 16 with | 0 => (0, 1, 2, 4, 5) | 1 => (0, 1, 2, 4, 6) | 2 => (0, 1, 2, 4, 7) | 3 => (0, 1, 2, 5, 5) | 4 => (0, 1, 2, 5, 6) | 5 => (0, 1, 2, 5, 7) | 6 => (0, 1, 2, 6, 6) | 7 => (0, 1, 2, 6, 7) | 8 => (0, 1, 2, 7, 7) | 9 => (0, 1, 3, 3, 3) | 10 => (0, 1, 3, 3, 4) | 11 => (0, 1, 3, 3, 5) | 12 => (0, 1, 3, 3, 6) | 13 => (0, 1, 3, 3, 7) | 14 => (0, 1, 3, 4, 4) | 15 => (0, 1, 3, 4, 5) | _ => (0, 0, 0, 0, 0)
    | 11 => match i.val % 16 with | 0 => (0, 1, 3, 4, 6) | 1 => (0, 1, 3, 4, 7) | 2 => (0, 1, 3, 5, 5) | 3 => (0, 1, 3, 5, 6) | 4 => (0, 1, 3, 5, 7) | 5 => (0, 1, 3, 6, 6) | 6 => (0, 1, 3, 6, 7) | 7 => (0, 1, 3, 7, 7) | 8 => (0, 1, 4, 4, 4) | 9 => (0, 1, 4, 4, 5) | 10 => (0, 1, 4, 4, 6) | 11 => (0, 1, 4, 4, 7) | 12 => (0, 1, 4, 5, 5) | 13 => (0, 1, 4, 5, 6) | 14 => (0, 1, 4, 5, 7) | 15 => (0, 1, 4, 6, 6) | _ => (0, 0, 0, 0, 0)
    | 12 => match i.val % 16 with | 0 => (0, 1, 4, 6, 7) | 1 => (0, 1, 4, 7, 7) | 2 => (0, 1, 5, 5, 5) | 3 => (0, 1, 5, 5, 6) | 4 => (0, 1, 5, 5, 7) | 5 => (0, 1, 5, 6, 6) | 6 => (0, 1, 5, 6, 7) | 7 => (0, 1, 5, 7, 7) | 8 => (0, 1, 6, 6, 6) | 9 => (0, 1, 6, 6, 7) | 10 => (0, 1, 6, 7, 7) | 11 => (0, 1, 7, 7, 7) | 12 => (0, 2, 2, 2, 2) | 13 => (0, 2, 2, 2, 3) | 14 => (0, 2, 2, 2, 4) | 15 => (0, 2, 2, 2, 5) | _ => (0, 0, 0, 0, 0)
    | 13 => match i.val % 16 with | 0 => (0, 2, 2, 2, 6) | 1 => (0, 2, 2, 2, 7) | 2 => (0, 2, 2, 3, 3) | 3 => (0, 2, 2, 3, 4) | 4 => (0, 2, 2, 3, 5) | 5 => (0, 2, 2, 3, 6) | 6 => (0, 2, 2, 3, 7) | 7 => (0, 2, 2, 4, 4) | 8 => (0, 2, 2, 4, 5) | 9 => (0, 2, 2, 4, 6) | 10 => (0, 2, 2, 4, 7) | 11 => (0, 2, 2, 5, 5) | 12 => (0, 2, 2, 5, 6) | 13 => (0, 2, 2, 5, 7) | 14 => (0, 2, 2, 6, 6) | 15 => (0, 2, 2, 6, 7) | _ => (0, 0, 0, 0, 0)
    | 14 => match i.val % 16 with | 0 => (0, 2, 2, 7, 7) | 1 => (0, 2, 3, 3, 3) | 2 => (0, 2, 3, 3, 4) | 3 => (0, 2, 3, 3, 5) | 4 => (0, 2, 3, 3, 6) | 5 => (0, 2, 3, 3, 7) | 6 => (0, 2, 3, 4, 4) | 7 => (0, 2, 3, 4, 5) | 8 => (0, 2, 3, 4, 6) | 9 => (0, 2, 3, 4, 7) | 10 => (0, 2, 3, 5, 5) | 11 => (0, 2, 3, 5, 6) | 12 => (0, 2, 3, 5, 7) | 13 => (0, 2, 3, 6, 6) | 14 => (0, 2, 3, 6, 7) | 15 => (0, 2, 3, 7, 7) | _ => (0, 0, 0, 0, 0)
    | 15 => match i.val % 16 with | 0 => (0, 2, 4, 4, 4) | 1 => (0, 2, 4, 4, 5) | 2 => (0, 2, 4, 4, 6) | 3 => (0, 2, 4, 4, 7) | 4 => (0, 2, 4, 5, 5) | 5 => (0, 2, 4, 5, 6) | 6 => (0, 2, 4, 5, 7) | 7 => (0, 2, 4, 6, 6) | 8 => (0, 2, 4, 6, 7) | 9 => (0, 2, 4, 7, 7) | 10 => (0, 2, 5, 5, 5) | 11 => (0, 2, 5, 5, 6) | 12 => (0, 2, 5, 5, 7) | 13 => (0, 2, 5, 6, 6) | 14 => (0, 2, 5, 6, 7) | 15 => (0, 2, 5, 7, 7) | _ => (0, 0, 0, 0, 0)
    | _ => (0, 0, 0, 0, 0)
  | 1 => match (i.val % 256) / 16 with
    | 0 => match i.val % 16 with | 0 => (0, 2, 6, 6, 6) | 1 => (0, 2, 6, 6, 7) | 2 => (0, 2, 6, 7, 7) | 3 => (0, 2, 7, 7, 7) | 4 => (0, 3, 3, 3, 3) | 5 => (0, 3, 3, 3, 4) | 6 => (0, 3, 3, 3, 5) | 7 => (0, 3, 3, 3, 6) | 8 => (0, 3, 3, 3, 7) | 9 => (0, 3, 3, 4, 4) | 10 => (0, 3, 3, 4, 5) | 11 => (0, 3, 3, 4, 6) | 12 => (0, 3, 3, 4, 7) | 13 => (0, 3, 3, 5, 5) | 14 => (0, 3, 3, 5, 6) | 15 => (0, 3, 3, 5, 7) | _ => (0, 0, 0, 0, 0)
    | 1 => match i.val % 16 with | 0 => (0, 3, 3, 6, 6) | 1 => (0, 3, 3, 6, 7) | 2 => (0, 3, 3, 7, 7) | 3 => (0, 3, 4, 4, 4) | 4 => (0, 3, 4, 4, 5) | 5 => (0, 3, 4, 4, 6) | 6 => (0, 3, 4, 4, 7) | 7 => (0, 3, 4, 5, 5) | 8 => (0, 3, 4, 5, 6) | 9 => (0, 3, 4, 5, 7) | 10 => (0, 3, 4, 6, 6) | 11 => (0, 3, 4, 6, 7) | 12 => (0, 3, 4, 7, 7) | 13 => (0, 3, 5, 5, 5) | 14 => (0, 3, 5, 5, 6) | 15 => (0, 3, 5, 5, 7) | _ => (0, 0, 0, 0, 0)
    | 2 => match i.val % 16 with | 0 => (0, 3, 5, 6, 6) | 1 => (0, 3, 5, 6, 7) | 2 => (0, 3, 5, 7, 7) | 3 => (0, 3, 6, 6, 6) | 4 => (0, 3, 6, 6, 7) | 5 => (0, 3, 6, 7, 7) | 6 => (0, 3, 7, 7, 7) | 7 => (0, 4, 4, 4, 4) | 8 => (0, 4, 4, 4, 5) | 9 => (0, 4, 4, 4, 6) | 10 => (0, 4, 4, 4, 7) | 11 => (0, 4, 4, 5, 5) | 12 => (0, 4, 4, 5, 6) | 13 => (0, 4, 4, 5, 7) | 14 => (0, 4, 4, 6, 6) | 15 => (0, 4, 4, 6, 7) | _ => (0, 0, 0, 0, 0)
    | 3 => match i.val % 16 with | 0 => (0, 4, 4, 7, 7) | 1 => (0, 4, 5, 5, 5) | 2 => (0, 4, 5, 5, 6) | 3 => (0, 4, 5, 5, 7) | 4 => (0, 4, 5, 6, 6) | 5 => (0, 4, 5, 6, 7) | 6 => (0, 4, 5, 7, 7) | 7 => (0, 4, 6, 6, 6) | 8 => (0, 4, 6, 6, 7) | 9 => (0, 4, 6, 7, 7) | 10 => (0, 4, 7, 7, 7) | 11 => (0, 5, 5, 5, 5) | 12 => (0, 5, 5, 5, 6) | 13 => (0, 5, 5, 5, 7) | 14 => (0, 5, 5, 6, 6) | 15 => (0, 5, 5, 6, 7) | _ => (0, 0, 0, 0, 0)
    | 4 => match i.val % 16 with | 0 => (0, 5, 5, 7, 7) | 1 => (0, 5, 6, 6, 6) | 2 => (0, 5, 6, 6, 7) | 3 => (0, 5, 6, 7, 7) | 4 => (0, 5, 7, 7, 7) | 5 => (0, 6, 6, 6, 6) | 6 => (0, 6, 6, 6, 7) | 7 => (0, 6, 6, 7, 7) | 8 => (0, 6, 7, 7, 7) | 9 => (0, 7, 7, 7, 7) | 10 => (1, 1, 1, 1, 1) | 11 => (1, 1, 1, 1, 2) | 12 => (1, 1, 1, 1, 3) | 13 => (1, 1, 1, 1, 4) | 14 => (1, 1, 1, 1, 5) | 15 => (1, 1, 1, 1, 6) | _ => (0, 0, 0, 0, 0)
    | 5 => match i.val % 16 with | 0 => (1, 1, 1, 1, 7) | 1 => (1, 1, 1, 2, 2) | 2 => (1, 1, 1, 2, 3) | 3 => (1, 1, 1, 2, 4) | 4 => (1, 1, 1, 2, 5) | 5 => (1, 1, 1, 2, 6) | 6 => (1, 1, 1, 2, 7) | 7 => (1, 1, 1, 3, 3) | 8 => (1, 1, 1, 3, 4) | 9 => (1, 1, 1, 3, 5) | 10 => (1, 1, 1, 3, 6) | 11 => (1, 1, 1, 3, 7) | 12 => (1, 1, 1, 4, 4) | 13 => (1, 1, 1, 4, 5) | 14 => (1, 1, 1, 4, 6) | 15 => (1, 1, 1, 4, 7) | _ => (0, 0, 0, 0, 0)
    | 6 => match i.val % 16 with | 0 => (1, 1, 1, 5, 5) | 1 => (1, 1, 1, 5, 6) | 2 => (1, 1, 1, 5, 7) | 3 => (1, 1, 1, 6, 6) | 4 => (1, 1, 1, 6, 7) | 5 => (1, 1, 1, 7, 7) | 6 => (1, 1, 2, 2, 2) | 7 => (1, 1, 2, 2, 3) | 8 => (1, 1, 2, 2, 4) | 9 => (1, 1, 2, 2, 5) | 10 => (1, 1, 2, 2, 6) | 11 => (1, 1, 2, 2, 7) | 12 => (1, 1, 2, 3, 3) | 13 => (1, 1, 2, 3, 4) | 14 => (1, 1, 2, 3, 5) | 15 => (1, 1, 2, 3, 6) | _ => (0, 0, 0, 0, 0)
    | 7 => match i.val % 16 with | 0 => (1, 1, 2, 3, 7) | 1 => (1, 1, 2, 4, 4) | 2 => (1, 1, 2, 4, 5) | 3 => (1, 1, 2, 4, 6) | 4 => (1, 1, 2, 4, 7) | 5 => (1, 1, 2, 5, 5) | 6 => (1, 1, 2, 5, 6) | 7 => (1, 1, 2, 5, 7) | 8 => (1, 1, 2, 6, 6) | 9 => (1, 1, 2, 6, 7) | 10 => (1, 1, 2, 7, 7) | 11 => (1, 1, 3, 3, 3) | 12 => (1, 1, 3, 3, 4) | 13 => (1, 1, 3, 3, 5) | 14 => (1, 1, 3, 3, 6) | 15 => (1, 1, 3, 3, 7) | _ => (0, 0, 0, 0, 0)
    | 8 => match i.val % 16 with | 0 => (1, 1, 3, 4, 4) | 1 => (1, 1, 3, 4, 5) | 2 => (1, 1, 3, 4, 6) | 3 => (1, 1, 3, 4, 7) | 4 => (1, 1, 3, 5, 5) | 5 => (1, 1, 3, 5, 6) | 6 => (1, 1, 3, 5, 7) | 7 => (1, 1, 3, 6, 6) | 8 => (1, 1, 3, 6, 7) | 9 => (1, 1, 3, 7, 7) | 10 => (1, 1, 4, 4, 4) | 11 => (1, 1, 4, 4, 5) | 12 => (1, 1, 4, 4, 6) | 13 => (1, 1, 4, 4, 7) | 14 => (1, 1, 4, 5, 5) | 15 => (1, 1, 4, 5, 6) | _ => (0, 0, 0, 0, 0)
    | 9 => match i.val % 16 with | 0 => (1, 1, 4, 5, 7) | 1 => (1, 1, 4, 6, 6) | 2 => (1, 1, 4, 6, 7) | 3 => (1, 1, 4, 7, 7) | 4 => (1, 1, 5, 5, 5) | 5 => (1, 1, 5, 5, 6) | 6 => (1, 1, 5, 5, 7) | 7 => (1, 1, 5, 6, 6) | 8 => (1, 1, 5, 6, 7) | 9 => (1, 1, 5, 7, 7) | 10 => (1, 1, 6, 6, 6) | 11 => (1, 1, 6, 6, 7) | 12 => (1, 1, 6, 7, 7) | 13 => (1, 1, 7, 7, 7) | 14 => (1, 2, 2, 2, 2) | 15 => (1, 2, 2, 2, 3) | _ => (0, 0, 0, 0, 0)
    | 10 => match i.val % 16 with | 0 => (1, 2, 2, 2, 4) | 1 => (1, 2, 2, 2, 5) | 2 => (1, 2, 2, 2, 6) | 3 => (1, 2, 2, 2, 7) | 4 => (1, 2, 2, 3, 3) | 5 => (1, 2, 2, 3, 4) | 6 => (1, 2, 2, 3, 5) | 7 => (1, 2, 2, 3, 6) | 8 => (1, 2, 2, 3, 7) | 9 => (1, 2, 2, 4, 4) | 10 => (1, 2, 2, 4, 5) | 11 => (1, 2, 2, 4, 6) | 12 => (1, 2, 2, 4, 7) | 13 => (1, 2, 2, 5, 5) | 14 => (1, 2, 2, 5, 6) | 15 => (1, 2, 2, 5, 7) | _ => (0, 0, 0, 0, 0)
    | 11 => match i.val % 16 with | 0 => (1, 2, 2, 6, 6) | 1 => (1, 2, 2, 6, 7) | 2 => (1, 2, 2, 7, 7) | 3 => (1, 2, 3, 3, 3) | 4 => (1, 2, 3, 3, 4) | 5 => (1, 2, 3, 3, 5) | 6 => (1, 2, 3, 3, 6) | 7 => (1, 2, 3, 3, 7) | 8 => (1, 2, 3, 4, 4) | 9 => (1, 2, 3, 4, 5) | 10 => (1, 2, 3, 4, 6) | 11 => (1, 2, 3, 4, 7) | 12 => (1, 2, 3, 5, 5) | 13 => (1, 2, 3, 5, 6) | 14 => (1, 2, 3, 5, 7) | 15 => (1, 2, 3, 6, 6) | _ => (0, 0, 0, 0, 0)
    | 12 => match i.val % 16 with | 0 => (1, 2, 3, 6, 7) | 1 => (1, 2, 3, 7, 7) | 2 => (1, 2, 4, 4, 4) | 3 => (1, 2, 4, 4, 5) | 4 => (1, 2, 4, 4, 6) | 5 => (1, 2, 4, 4, 7) | 6 => (1, 2, 4, 5, 5) | 7 => (1, 2, 4, 5, 6) | 8 => (1, 2, 4, 5, 7) | 9 => (1, 2, 4, 6, 6) | 10 => (1, 2, 4, 6, 7) | 11 => (1, 2, 4, 7, 7) | 12 => (1, 2, 5, 5, 5) | 13 => (1, 2, 5, 5, 6) | 14 => (1, 2, 5, 5, 7) | 15 => (1, 2, 5, 6, 6) | _ => (0, 0, 0, 0, 0)
    | 13 => match i.val % 16 with | 0 => (1, 2, 5, 6, 7) | 1 => (1, 2, 5, 7, 7) | 2 => (1, 2, 6, 6, 6) | 3 => (1, 2, 6, 6, 7) | 4 => (1, 2, 6, 7, 7) | 5 => (1, 2, 7, 7, 7) | 6 => (1, 3, 3, 3, 3) | 7 => (1, 3, 3, 3, 4) | 8 => (1, 3, 3, 3, 5) | 9 => (1, 3, 3, 3, 6) | 10 => (1, 3, 3, 3, 7) | 11 => (1, 3, 3, 4, 4) | 12 => (1, 3, 3, 4, 5) | 13 => (1, 3, 3, 4, 6) | 14 => (1, 3, 3, 4, 7) | 15 => (1, 3, 3, 5, 5) | _ => (0, 0, 0, 0, 0)
    | 14 => match i.val % 16 with | 0 => (1, 3, 3, 5, 6) | 1 => (1, 3, 3, 5, 7) | 2 => (1, 3, 3, 6, 6) | 3 => (1, 3, 3, 6, 7) | 4 => (1, 3, 3, 7, 7) | 5 => (1, 3, 4, 4, 4) | 6 => (1, 3, 4, 4, 5) | 7 => (1, 3, 4, 4, 6) | 8 => (1, 3, 4, 4, 7) | 9 => (1, 3, 4, 5, 5) | 10 => (1, 3, 4, 5, 6) | 11 => (1, 3, 4, 5, 7) | 12 => (1, 3, 4, 6, 6) | 13 => (1, 3, 4, 6, 7) | 14 => (1, 3, 4, 7, 7) | 15 => (1, 3, 5, 5, 5) | _ => (0, 0, 0, 0, 0)
    | 15 => match i.val % 16 with | 0 => (1, 3, 5, 5, 6) | 1 => (1, 3, 5, 5, 7) | 2 => (1, 3, 5, 6, 6) | 3 => (1, 3, 5, 6, 7) | 4 => (1, 3, 5, 7, 7) | 5 => (1, 3, 6, 6, 6) | 6 => (1, 3, 6, 6, 7) | 7 => (1, 3, 6, 7, 7) | 8 => (1, 3, 7, 7, 7) | 9 => (1, 4, 4, 4, 4) | 10 => (1, 4, 4, 4, 5) | 11 => (1, 4, 4, 4, 6) | 12 => (1, 4, 4, 4, 7) | 13 => (1, 4, 4, 5, 5) | 14 => (1, 4, 4, 5, 6) | 15 => (1, 4, 4, 5, 7) | _ => (0, 0, 0, 0, 0)
    | _ => (0, 0, 0, 0, 0)
  | 2 => match (i.val % 256) / 16 with
    | 0 => match i.val % 16 with | 0 => (1, 4, 4, 6, 6) | 1 => (1, 4, 4, 6, 7) | 2 => (1, 4, 4, 7, 7) | 3 => (1, 4, 5, 5, 5) | 4 => (1, 4, 5, 5, 6) | 5 => (1, 4, 5, 5, 7) | 6 => (1, 4, 5, 6, 6) | 7 => (1, 4, 5, 6, 7) | 8 => (1, 4, 5, 7, 7) | 9 => (1, 4, 6, 6, 6) | 10 => (1, 4, 6, 6, 7) | 11 => (1, 4, 6, 7, 7) | 12 => (1, 4, 7, 7, 7) | 13 => (1, 5, 5, 5, 5) | 14 => (1, 5, 5, 5, 6) | 15 => (1, 5, 5, 5, 7) | _ => (0, 0, 0, 0, 0)
    | 1 => match i.val % 16 with | 0 => (1, 5, 5, 6, 6) | 1 => (1, 5, 5, 6, 7) | 2 => (1, 5, 5, 7, 7) | 3 => (1, 5, 6, 6, 6) | 4 => (1, 5, 6, 6, 7) | 5 => (1, 5, 6, 7, 7) | 6 => (1, 5, 7, 7, 7) | 7 => (1, 6, 6, 6, 6) | 8 => (1, 6, 6, 6, 7) | 9 => (1, 6, 6, 7, 7) | 10 => (1, 6, 7, 7, 7) | 11 => (1, 7, 7, 7, 7) | 12 => (2, 2, 2, 2, 2) | 13 => (2, 2, 2, 2, 3) | 14 => (2, 2, 2, 2, 4) | 15 => (2, 2, 2, 2, 5) | _ => (0, 0, 0, 0, 0)
    | 2 => match i.val % 16 with | 0 => (2, 2, 2, 2, 6) | 1 => (2, 2, 2, 2, 7) | 2 => (2, 2, 2, 3, 3) | 3 => (2, 2, 2, 3, 4) | 4 => (2, 2, 2, 3, 5) | 5 => (2, 2, 2, 3, 6) | 6 => (2, 2, 2, 3, 7) | 7 => (2, 2, 2, 4, 4) | 8 => (2, 2, 2, 4, 5) | 9 => (2, 2, 2, 4, 6) | 10 => (2, 2, 2, 4, 7) | 11 => (2, 2, 2, 5, 5) | 12 => (2, 2, 2, 5, 6) | 13 => (2, 2, 2, 5, 7) | 14 => (2, 2, 2, 6, 6) | 15 => (2, 2, 2, 6, 7) | _ => (0, 0, 0, 0, 0)
    | 3 => match i.val % 16 with | 0 => (2, 2, 2, 7, 7) | 1 => (2, 2, 3, 3, 3) | 2 => (2, 2, 3, 3, 4) | 3 => (2, 2, 3, 3, 5) | 4 => (2, 2, 3, 3, 6) | 5 => (2, 2, 3, 3, 7) | 6 => (2, 2, 3, 4, 4) | 7 => (2, 2, 3, 4, 5) | 8 => (2, 2, 3, 4, 6) | 9 => (2, 2, 3, 4, 7) | 10 => (2, 2, 3, 5, 5) | 11 => (2, 2, 3, 5, 6) | 12 => (2, 2, 3, 5, 7) | 13 => (2, 2, 3, 6, 6) | 14 => (2, 2, 3, 6, 7) | 15 => (2, 2, 3, 7, 7) | _ => (0, 0, 0, 0, 0)
    | 4 => match i.val % 16 with | 0 => (2, 2, 4, 4, 4) | 1 => (2, 2, 4, 4, 5) | 2 => (2, 2, 4, 4, 6) | 3 => (2, 2, 4, 4, 7) | 4 => (2, 2, 4, 5, 5) | 5 => (2, 2, 4, 5, 6) | 6 => (2, 2, 4, 5, 7) | 7 => (2, 2, 4, 6, 6) | 8 => (2, 2, 4, 6, 7) | 9 => (2, 2, 4, 7, 7) | 10 => (2, 2, 5, 5, 5) | 11 => (2, 2, 5, 5, 6) | 12 => (2, 2, 5, 5, 7) | 13 => (2, 2, 5, 6, 6) | 14 => (2, 2, 5, 6, 7) | 15 => (2, 2, 5, 7, 7) | _ => (0, 0, 0, 0, 0)
    | 5 => match i.val % 16 with | 0 => (2, 2, 6, 6, 6) | 1 => (2, 2, 6, 6, 7) | 2 => (2, 2, 6, 7, 7) | 3 => (2, 2, 7, 7, 7) | 4 => (2, 3, 3, 3, 3) | 5 => (2, 3, 3, 3, 4) | 6 => (2, 3, 3, 3, 5) | 7 => (2, 3, 3, 3, 6) | 8 => (2, 3, 3, 3, 7) | 9 => (2, 3, 3, 4, 4) | 10 => (2, 3, 3, 4, 5) | 11 => (2, 3, 3, 4, 6) | 12 => (2, 3, 3, 4, 7) | 13 => (2, 3, 3, 5, 5) | 14 => (2, 3, 3, 5, 6) | 15 => (2, 3, 3, 5, 7) | _ => (0, 0, 0, 0, 0)
    | 6 => match i.val % 16 with | 0 => (2, 3, 3, 6, 6) | 1 => (2, 3, 3, 6, 7) | 2 => (2, 3, 3, 7, 7) | 3 => (2, 3, 4, 4, 4) | 4 => (2, 3, 4, 4, 5) | 5 => (2, 3, 4, 4, 6) | 6 => (2, 3, 4, 4, 7) | 7 => (2, 3, 4, 5, 5) | 8 => (2, 3, 4, 5, 6) | 9 => (2, 3, 4, 5, 7) | 10 => (2, 3, 4, 6, 6) | 11 => (2, 3, 4, 6, 7) | 12 => (2, 3, 4, 7, 7) | 13 => (2, 3, 5, 5, 5) | 14 => (2, 3, 5, 5, 6) | 15 => (2, 3, 5, 5, 7) | _ => (0, 0, 0, 0, 0)
    | 7 => match i.val % 16 with | 0 => (2, 3, 5, 6, 6) | 1 => (2, 3, 5, 6, 7) | 2 => (2, 3, 5, 7, 7) | 3 => (2, 3, 6, 6, 6) | 4 => (2, 3, 6, 6, 7) | 5 => (2, 3, 6, 7, 7) | 6 => (2, 3, 7, 7, 7) | 7 => (2, 4, 4, 4, 4) | 8 => (2, 4, 4, 4, 5) | 9 => (2, 4, 4, 4, 6) | 10 => (2, 4, 4, 4, 7) | 11 => (2, 4, 4, 5, 5) | 12 => (2, 4, 4, 5, 6) | 13 => (2, 4, 4, 5, 7) | 14 => (2, 4, 4, 6, 6) | 15 => (2, 4, 4, 6, 7) | _ => (0, 0, 0, 0, 0)
    | 8 => match i.val % 16 with | 0 => (2, 4, 4, 7, 7) | 1 => (2, 4, 5, 5, 5) | 2 => (2, 4, 5, 5, 6) | 3 => (2, 4, 5, 5, 7) | 4 => (2, 4, 5, 6, 6) | 5 => (2, 4, 5, 6, 7) | 6 => (2, 4, 5, 7, 7) | 7 => (2, 4, 6, 6, 6) | 8 => (2, 4, 6, 6, 7) | 9 => (2, 4, 6, 7, 7) | 10 => (2, 4, 7, 7, 7) | 11 => (2, 5, 5, 5, 5) | 12 => (2, 5, 5, 5, 6) | 13 => (2, 5, 5, 5, 7) | 14 => (2, 5, 5, 6, 6) | 15 => (2, 5, 5, 6, 7) | _ => (0, 0, 0, 0, 0)
    | 9 => match i.val % 16 with | 0 => (2, 5, 5, 7, 7) | 1 => (2, 5, 6, 6, 6) | 2 => (2, 5, 6, 6, 7) | 3 => (2, 5, 6, 7, 7) | 4 => (2, 5, 7, 7, 7) | 5 => (2, 6, 6, 6, 6) | 6 => (2, 6, 6, 6, 7) | 7 => (2, 6, 6, 7, 7) | 8 => (2, 6, 7, 7, 7) | 9 => (2, 7, 7, 7, 7) | 10 => (3, 3, 3, 3, 3) | 11 => (3, 3, 3, 3, 4) | 12 => (3, 3, 3, 3, 5) | 13 => (3, 3, 3, 3, 6) | 14 => (3, 3, 3, 3, 7) | 15 => (3, 3, 3, 4, 4) | _ => (0, 0, 0, 0, 0)
    | 10 => match i.val % 16 with | 0 => (3, 3, 3, 4, 5) | 1 => (3, 3, 3, 4, 6) | 2 => (3, 3, 3, 4, 7) | 3 => (3, 3, 3, 5, 5) | 4 => (3, 3, 3, 5, 6) | 5 => (3, 3, 3, 5, 7) | 6 => (3, 3, 3, 6, 6) | 7 => (3, 3, 3, 6, 7) | 8 => (3, 3, 3, 7, 7) | 9 => (3, 3, 4, 4, 4) | 10 => (3, 3, 4, 4, 5) | 11 => (3, 3, 4, 4, 6) | 12 => (3, 3, 4, 4, 7) | 13 => (3, 3, 4, 5, 5) | 14 => (3, 3, 4, 5, 6) | 15 => (3, 3, 4, 5, 7) | _ => (0, 0, 0, 0, 0)
    | 11 => match i.val % 16 with | 0 => (3, 3, 4, 6, 6) | 1 => (3, 3, 4, 6, 7) | 2 => (3, 3, 4, 7, 7) | 3 => (3, 3, 5, 5, 5) | 4 => (3, 3, 5, 5, 6) | 5 => (3, 3, 5, 5, 7) | 6 => (3, 3, 5, 6, 6) | 7 => (3, 3, 5, 6, 7) | 8 => (3, 3, 5, 7, 7) | 9 => (3, 3, 6, 6, 6) | 10 => (3, 3, 6, 6, 7) | 11 => (3, 3, 6, 7, 7) | 12 => (3, 3, 7, 7, 7) | 13 => (3, 4, 4, 4, 4) | 14 => (3, 4, 4, 4, 5) | 15 => (3, 4, 4, 4, 6) | _ => (0, 0, 0, 0, 0)
    | 12 => match i.val % 16 with | 0 => (3, 4, 4, 4, 7) | 1 => (3, 4, 4, 5, 5) | 2 => (3, 4, 4, 5, 6) | 3 => (3, 4, 4, 5, 7) | 4 => (3, 4, 4, 6, 6) | 5 => (3, 4, 4, 6, 7) | 6 => (3, 4, 4, 7, 7) | 7 => (3, 4, 5, 5, 5) | 8 => (3, 4, 5, 5, 6) | 9 => (3, 4, 5, 5, 7) | 10 => (3, 4, 5, 6, 6) | 11 => (3, 4, 5, 6, 7) | 12 => (3, 4, 5, 7, 7) | 13 => (3, 4, 6, 6, 6) | 14 => (3, 4, 6, 6, 7) | 15 => (3, 4, 6, 7, 7) | _ => (0, 0, 0, 0, 0)
    | 13 => match i.val % 16 with | 0 => (3, 4, 7, 7, 7) | 1 => (3, 5, 5, 5, 5) | 2 => (3, 5, 5, 5, 6) | 3 => (3, 5, 5, 5, 7) | 4 => (3, 5, 5, 6, 6) | 5 => (3, 5, 5, 6, 7) | 6 => (3, 5, 5, 7, 7) | 7 => (3, 5, 6, 6, 6) | 8 => (3, 5, 6, 6, 7) | 9 => (3, 5, 6, 7, 7) | 10 => (3, 5, 7, 7, 7) | 11 => (3, 6, 6, 6, 6) | 12 => (3, 6, 6, 6, 7) | 13 => (3, 6, 6, 7, 7) | 14 => (3, 6, 7, 7, 7) | 15 => (3, 7, 7, 7, 7) | _ => (0, 0, 0, 0, 0)
    | 14 => match i.val % 16 with | 0 => (4, 4, 4, 4, 4) | 1 => (4, 4, 4, 4, 5) | 2 => (4, 4, 4, 4, 6) | 3 => (4, 4, 4, 4, 7) | 4 => (4, 4, 4, 5, 5) | 5 => (4, 4, 4, 5, 6) | 6 => (4, 4, 4, 5, 7) | 7 => (4, 4, 4, 6, 6) | 8 => (4, 4, 4, 6, 7) | 9 => (4, 4, 4, 7, 7) | 10 => (4, 4, 5, 5, 5) | 11 => (4, 4, 5, 5, 6) | 12 => (4, 4, 5, 5, 7) | 13 => (4, 4, 5, 6, 6) | 14 => (4, 4, 5, 6, 7) | 15 => (4, 4, 5, 7, 7) | _ => (0, 0, 0, 0, 0)
    | 15 => match i.val % 16 with | 0 => (4, 4, 6, 6, 6) | 1 => (4, 4, 6, 6, 7) | 2 => (4, 4, 6, 7, 7) | 3 => (4, 4, 7, 7, 7) | 4 => (4, 5, 5, 5, 5) | 5 => (4, 5, 5, 5, 6) | 6 => (4, 5, 5, 5, 7) | 7 => (4, 5, 5, 6, 6) | 8 => (4, 5, 5, 6, 7) | 9 => (4, 5, 5, 7, 7) | 10 => (4, 5, 6, 6, 6) | 11 => (4, 5, 6, 6, 7) | 12 => (4, 5, 6, 7, 7) | 13 => (4, 5, 7, 7, 7) | 14 => (4, 6, 6, 6, 6) | 15 => (4, 6, 6, 6, 7) | _ => (0, 0, 0, 0, 0)
    | _ => (0, 0, 0, 0, 0)
  | 3 => match (i.val % 256) / 16 with
    | 0 => match i.val % 16 with | 0 => (4, 6, 6, 7, 7) | 1 => (4, 6, 7, 7, 7) | 2 => (4, 7, 7, 7, 7) | 3 => (5, 5, 5, 5, 5) | 4 => (5, 5, 5, 5, 6) | 5 => (5, 5, 5, 5, 7) | 6 => (5, 5, 5, 6, 6) | 7 => (5, 5, 5, 6, 7) | 8 => (5, 5, 5, 7, 7) | 9 => (5, 5, 6, 6, 6) | 10 => (5, 5, 6, 6, 7) | 11 => (5, 5, 6, 7, 7) | 12 => (5, 5, 7, 7, 7) | 13 => (5, 6, 6, 6, 6) | 14 => (5, 6, 6, 6, 7) | 15 => (5, 6, 6, 7, 7) | _ => (0, 0, 0, 0, 0)
    | 1 => match i.val % 16 with | 0 => (5, 6, 7, 7, 7) | 1 => (5, 7, 7, 7, 7) | 2 => (6, 6, 6, 6, 6) | 3 => (6, 6, 6, 6, 7) | 4 => (6, 6, 6, 7, 7) | 5 => (6, 6, 7, 7, 7) | 6 => (6, 7, 7, 7, 7) | 7 => (7, 7, 7, 7, 7) | _ => (0, 0, 0, 0, 0)
    | _ => (0, 0, 0, 0, 0)
  | _ => (0, 0, 0, 0, 0)

/-- The `i`-th monotone 5-tuple in `Fin 5 → Fin 8` (`792` total). -/
def mono5Arr (i : Fin 792) : Fin 5 → Fin 8 :=
  let (a, b, c, d, e) := mono5Tuple i
  fun k =>
    let v := match k.val with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e
    ⟨v % 8, Nat.mod_lt _ (by decide)⟩

lemma mono5Arr_monotone (i : Fin 792) : Monotone (mono5Arr i) := by
  have h : ∀ i : Fin 792, ∀ a b : Fin 5, a ≤ b → mono5Arr i a ≤ mono5Arr i b := by decide +kernel
  exact h i

/-- Combinatorial rank of a monotone 5-tuple `a0 ≤ a1 ≤ a2 ≤ a3 ≤ a4` in `0..791`. -/
def mono5Rank (f : Fin 5 → Fin 8) : Nat :=
  let c5 (n : Nat) : Nat := n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 120
  let c4 (n : Nat) : Nat := n * (n - 1) * (n - 2) * (n - 3) / 24
  let c3 (n : Nat) : Nat := n * (n - 1) * (n - 2) / 6
  let c2 (n : Nat) : Nat := n * (n - 1) / 2
  let c1 (n : Nat) : Nat := n
  791 - (c5 (11 - (f 0).val) + c4 (10 - (f 1).val) + c3 (9 - (f 2).val) + c2 (8 - (f 3).val) + c1 (7 - (f 4).val))

lemma mono5Rank_lt (i : Fin 792) : mono5Rank (mono5Arr i) = i.val := by
  decide +revert +kernel

/-- Verify `mono5Rank` inverts `mono5Arr` on ALL monotone 5-tuples (`792` bounded-diff checks!). -/
lemma mono5Arr_mono5Rank (f : Fin 5 → Fin 8) (hf : Monotone f) :
    ∃ i : Fin 792, mono5Arr i = f := by
  have hcheck :
      ∀ (a0 : Fin 8)
        (d1 : Fin (8 - a0.val))
        (d2 : Fin (8 - (a0.val + d1.val)))
        (d3 : Fin (8 - (a0.val + d1.val + d2.val)))
        (d4 : Fin (8 - (a0.val + d1.val + d2.val + d3.val))),
        let v0 := a0.val
        let v1 := v0 + d1.val
        let v2 := v1 + d2.val
        let v3 := v2 + d3.val
        let v4 := v3 + d4.val
        let g : Fin 5 → Fin 8 := fun k =>
          match k.val with
          | 0 => ⟨v0, by omega⟩ | 1 => ⟨v1, by omega⟩ | 2 => ⟨v2, by omega⟩
          | 3 => ⟨v3, by omega⟩ | _ => ⟨v4, by omega⟩
        let r := mono5Rank g
        if hr : r < 792 then ∀ k : Fin 5, mono5Arr ⟨r, hr⟩ k = g k else False := by
    decide +kernel
  have h01 : (f 0).val ≤ (f 1).val := hf (by decide : (0 : Fin 5) ≤ 1)
  have h12 : (f 1).val ≤ (f 2).val := hf (by decide : (1 : Fin 5) ≤ 2)
  have h23 : (f 2).val ≤ (f 3).val := hf (by decide : (2 : Fin 5) ≤ 3)
  have h34 : (f 3).val ≤ (f 4).val := hf (by decide : (3 : Fin 5) ≤ 4)
  have hspec := hcheck (f 0)
    ⟨(f 1).val - (f 0).val, by omega⟩
    ⟨(f 2).val - (f 1).val, by dsimp; omega⟩
    ⟨(f 3).val - (f 2).val, by dsimp; omega⟩
    ⟨(f 4).val - (f 3).val, by dsimp; omega⟩
  have hgf : (fun k : Fin 5 =>
      match k.val with
      | 0 => ⟨(f 0).val, by omega⟩
      | 1 => ⟨(f 0).val + ((f 1).val - (f 0).val), by omega⟩
      | 2 => ⟨(f 0).val + ((f 1).val - (f 0).val) + ((f 2).val - (f 1).val), by omega⟩
      | 3 => ⟨(f 0).val + ((f 1).val - (f 0).val) + ((f 2).val - (f 1).val) + ((f 3).val - (f 2).val), by omega⟩
      | _ => ⟨(f 0).val + ((f 1).val - (f 0).val) + ((f 2).val - (f 1).val) + ((f 3).val - (f 2).val) + ((f 4).val - (f 3).val), by omega⟩) = f := by
    funext k; fin_cases k <;> ext <;> simp <;> omega
  dsimp only at hspec
  rw [hgf] at hspec
  by_cases hr : mono5Rank f < 792
  · rw [dite_eq_left hr] at hspec
    exact ⟨⟨mono5Rank f, hr⟩, funext fun k => (hspec k).trans (congrFun hgf k)⟩
  · rw [dite_eq_right hr] at hspec
    exact False.elim hspec

lemma mono5Arr_injective : Function.Injective mono5Arr := fun i j h => by
  have := congrArg mono5Rank h
  rw [mono5Rank_lt, mono5Rank_lt] at this
  exact Fin.ext this

/-- 4-bit adjacent-equality pattern of a monotone 5-tuple. -/
def eqPat5 (m : Fin 5 → Fin 8) : Fin 16 :=
  ⟨(if m 0 == m 1 then 1 else 0) +
   (if m 1 == m 2 then 2 else 0) +
   (if m 2 == m 3 then 4 else 0) +
   (if m 3 == m 4 then 8 else 0), by split_ifs <;> omega⟩

/-- Canonical `Fin 5 → Fin 5` monotone tuple with equality pattern `p : Fin 16`. -/
def patRep5 (p : Fin 16) : Fin 5 → Fin 5 :=
  let b0 := if (p.val &&& 1) != 0 then 0 else 1
  let b1 := b0 + if (p.val &&& 2) != 0 then 0 else 1
  let b2 := b1 + if (p.val &&& 4) != 0 then 0 else 1
  let b3 := b2 + if (p.val &&& 8) != 0 then 0 else 1
  fun k => match k.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨b0, by dsimp [b0]; split_ifs <;> omega⟩
    | 2 => ⟨b1, by dsimp [b1, b0]; split_ifs <;> omega⟩
    | 3 => ⟨b2, by dsimp [b2, b1, b0]; split_ifs <;> omega⟩
    | _ => ⟨b3, by dsimp [b3, b2, b1, b0]; split_ifs <;> omega⟩

/-- Stabilizer size `|Stab_{S_5}(m)|` indexed by adjacent-equality pattern `p : Fin 16`. -/
def stabSizePat (p : Fin 16) : Nat :=
  match p.val with
  | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 6 | 4 => 2 | 5 => 4 | 6 => 6 | 7 => 24
  | 8 => 2 | 9 => 4 | 10 => 4 | 11 => 12 | 12 => 6 | 13 => 12 | 14 => 24 | _ => 120

lemma stabSizePat_pos (p : Fin 16) : 0 < stabSizePat p := by
  decide +revert

lemma stabSizePat_eq_card (p : Fin 16) :
    ((Finset.univ : Finset (Fin 120)).filter fun q =>
      ∀ i : Fin 5, patRep5 p (perm5Apply q i) = patRep5 p i).card = stabSizePat p := by
  decide +revert +kernel

lemma perm5Equiv_bijective : Function.Bijective perm5Equiv := by
  have hinj : Function.Injective perm5Equiv := by
    intro p q h
    have h1 : ∀ i : Fin 5, perm5Apply p i = perm5Apply q i := fun i => congrArg (fun e => e i) h
    have hall : ∀ p q : Fin 120, (∀ i : Fin 5, perm5Apply p i = perm5Apply q i) → p = q := by decide +kernel
    exact hall p q h1
  exact (Fintype.bijective_iff_injective_and_card perm5Equiv).mpr
    ⟨hinj, by simp [Fintype.card_perm]; decide⟩

lemma monotone_eq_iff_patRep5 (m : Fin 5 → Fin 8) (hm : Monotone m) (i j : Fin 5) :
    m i = m j ↔ patRep5 (eqPat5 m) i = patRep5 (eqPat5 m) j := by
  rcases mono5Arr_mono5Rank m hm with ⟨idx, rfl⟩
  have h : ∀ idx : Fin 792, ∀ i j : Fin 5,
      mono5Arr idx i = mono5Arr idx j ↔
      patRep5 (eqPat5 (mono5Arr idx)) i = patRep5 (eqPat5 (mono5Arr idx)) j := by
    decide +kernel
  exact h idx i j

lemma stabCard_eq_stabSizePat (m : Fin 5 → Fin 8) (hm : Monotone m) :
    ((Finset.univ : Finset (Equiv.Perm (Fin 5))).filter fun σ : Equiv.Perm (Fin 5) => m ∘ σ = m).card =
    stabSizePat (eqPat5 m) := by
  let e120 : Fin 120 ≃ Equiv.Perm (Fin 5) := Equiv.ofBijective perm5Equiv perm5Equiv_bijective
  rw [← stabSizePat_eq_card (eqPat5 m)]
  symm
  refine Finset.card_bij (fun q _ => e120 q) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    funext i
    exact (monotone_eq_iff_patRep5 m hm (perm5Apply q i) i).mpr (hq i)
  · intro q1 _ q2 _ h; exact e120.injective h
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨e120.symm σ, ?_, e120.apply_symm_apply σ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    have h1 : m (e120 (e120.symm σ) i) = m i := by
      rw [e120.apply_symm_apply]; exact congrFun hσ i
    exact (monotone_eq_iff_patRep5 m hm _ i).mp h1

/-- Two monotone functions on `Fin 5 → Fin 8` related by a permutation are EQUAL. -/
lemma monotone_comp_perm_eq (m : Fin 5 → Fin 8) (hm : Monotone m)
    (σ : Equiv.Perm (Fin 5)) (hmp : Monotone (m ∘ σ)) : m ∘ σ = m := by
  have hperm : ((List.finRange 5).map (m ∘ σ)).Perm ((List.finRange 5).map m) := by
    rw [← List.map_map]
    refine List.Perm.map m ?_
    rw [List.perm_ext_iff_of_nodup]
    · intro x
      simp only [List.mem_map, List.mem_finRange, true_and]
      exact ⟨fun _ => trivial, fun _ => ⟨σ.symm x, σ.apply_symm_apply x⟩⟩
    · exact (List.nodup_finRange 5).map σ.injective
    · exact List.nodup_finRange 5
  have hs1 : ((List.finRange 5).map (m ∘ σ)).Pairwise (· ≤ ·) :=
    (List.pairwise_lt_finRange 5).map (m ∘ σ) (fun _ _ h => hmp (le_of_lt h))
  have hs2 : ((List.finRange 5).map m).Pairwise (· ≤ ·) :=
    (List.pairwise_lt_finRange 5).map m (fun _ _ h => hm (le_of_lt h))
  have hlist : (List.finRange 5).map (m ∘ σ) = (List.finRange 5).map m :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hs1 hs2 hperm
  funext i
  have := congrArg (fun l => l[i.val]?) hlist
  simpa using this

/-- Exact fiber cardinality `|{w5 : Fin 5 → Fin 8 | w5 ∘ Tuple.sort w5 = m}| * stabSizePat (eqPat5 m) = 120`. -/
lemma sort_fiber_card_mul_stab (m : Fin 5 → Fin 8) (hm : Monotone m) :
    ((Finset.univ : Finset (Fin 5 → Fin 8)).filter fun w5 => w5 ∘ Tuple.sort w5 = m).card *
      stabSizePat (eqPat5 m) = 120 := by
  set fib := (Finset.univ : Finset (Fin 5 → Fin 8)).filter fun w5 => w5 ∘ Tuple.sort w5 = m
  have hmaps : ∀ σ : Equiv.Perm (Fin 5), m ∘ σ ∈ fib := by
    intro σ
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcomp : (m ∘ σ) ∘ Tuple.sort (m ∘ σ) = m ∘ (σ * Tuple.sort (m ∘ σ)) := rfl
    rw [hcomp]
    exact monotone_comp_perm_eq m hm (σ * Tuple.sort (m ∘ σ)) (Tuple.monotone_sort (m ∘ σ))
  have htotal : (Finset.univ : Finset (Equiv.Perm (Fin 5))).card =
      ∑ w5 ∈ fib, ((Finset.univ : Finset (Equiv.Perm (Fin 5))).filter fun σ : Equiv.Perm (Fin 5) => m ∘ σ = w5).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext σ
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨m ∘ σ, hmaps σ, rfl⟩
    · intro w1 _ w2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hconst : ∀ w5 ∈ fib,
      ((Finset.univ : Finset (Equiv.Perm (Fin 5))).filter fun σ : Equiv.Perm (Fin 5) => m ∘ σ = w5).card =
      stabSizePat (eqPat5 m) := by
    intro w5 hw5
    have hwm : w5 ∘ Tuple.sort w5 = m := (Finset.mem_filter.mp hw5).2
    let σ0 : Equiv.Perm (Fin 5) := (Tuple.sort w5).symm
    have hσ0 : m ∘ σ0 = w5 := by
      funext i; rw [← hwm]; simp [σ0]
    rw [← stabCard_eq_stabSizePat m hm]
    refine Finset.card_bij (fun σ _ => σ * σ0.symm) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      funext i
      have h1 := congrFun hσ (σ0.symm i)
      have h2 := congrFun hσ0 (σ0.symm i)
      simpa [Function.comp, Equiv.Perm.mul_apply] using h1.trans h2.symm
    · intro σ1 _ σ2 _ h; exact mul_right_cancel h
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      refine ⟨τ * σ0, ?_, by ext i; simp [Equiv.Perm.mul_apply]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      funext i
      have h1 := congrFun hτ (σ0 i)
      have h2 := congrFun hσ0 i
      simpa [Function.comp, Equiv.Perm.mul_apply] using h1.trans h2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul] at htotal
  have h120 : (Finset.univ : Finset (Equiv.Perm (Fin 5))).card = 120 := by
    simp [Fintype.card_perm]
    decide
  omega

/-- The 26 `GL(3,2) × S_5` orbit representatives. -/
def orbWRepTuple (r : Fin 26) : Nat × Nat × Nat × Nat × Nat :=
  match r.val / 16 with
  | 0 => match r.val % 16 with | 0 => (0, 0, 0, 0, 0) | 1 => (0, 0, 0, 0, 1) | 2 => (0, 0, 0, 1, 1) | 3 => (0, 0, 0, 1, 2) | 4 => (0, 0, 1, 1, 1) | 5 => (0, 0, 1, 1, 2) | 6 => (0, 0, 1, 2, 3) | 7 => (0, 0, 1, 2, 4) | 8 => (0, 1, 1, 1, 1) | 9 => (0, 1, 1, 1, 2) | 10 => (0, 1, 1, 2, 2) | 11 => (0, 1, 1, 2, 3) | 12 => (0, 1, 1, 2, 4) | 13 => (0, 1, 2, 3, 4) | 14 => (0, 1, 2, 4, 7) | 15 => (1, 1, 1, 1, 1) | _ => (0, 0, 0, 0, 0)
  | 1 => match r.val % 16 with | 0 => (1, 1, 1, 1, 2) | 1 => (1, 1, 1, 2, 2) | 2 => (1, 1, 1, 2, 3) | 3 => (1, 1, 1, 2, 4) | 4 => (1, 1, 2, 2, 3) | 5 => (1, 1, 2, 2, 4) | 6 => (1, 1, 2, 3, 4) | 7 => (1, 1, 2, 4, 6) | 8 => (1, 1, 2, 4, 7) | 9 => (1, 2, 3, 4, 5) | _ => (0, 0, 0, 0, 0)
  | _ => (0, 0, 0, 0, 0)

def orbWRep (r : Fin 26) : Fin 5 → Fin 8 :=
  let (a, b, c, d, e) := orbWRepTuple r
  fun k =>
    let v := match k.val with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e
    ⟨v % 8, Nat.mod_lt _ (by decide)⟩

/-- Orbit multiplicities summing to `32,768`. -/
def orbWMult (r : Fin 26) : Nat :=
  match r.val / 16 with
  | 0 => match r.val % 16 with | 0 => 1 | 1 => 35 | 2 => 70 | 3 => 420 | 4 => 70 | 5 => 1260 | 6 => 420 | 7 => 1680 | 8 => 35 | 9 => 840 | 10 => 630 | 11 => 1260 | 12 => 5040 | 13 => 3360 | 14 => 840 | 15 => 7 | _ => 0
  | 1 => match r.val % 16 with | 0 => 210 | 1 => 420 | 2 => 420 | 3 => 1680 | 4 => 630 | 5 => 2520 | 6 => 5040 | 7 => 1680 | 8 => 1680 | 9 => 2520 | _ => 0
  | _ => 0

def orbMapWRaw (i : Fin 792) : Nat × Nat × Nat :=
  match i.val / 256 with
  | 0 => match (i.val % 256) / 16 with
    | 0 => match i.val % 16 with | 0 => (0, 0, 0) | 1 => (1, 0, 0) | 2 => (1, 24, 0) | 3 => (1, 28, 0) | 4 => (1, 32, 0) | 5 => (1, 33, 0) | 6 => (1, 34, 0) | 7 => (1, 35, 0) | 8 => (2, 0, 0) | 9 => (3, 0, 0) | 10 => (3, 4, 0) | 11 => (3, 8, 0) | 12 => (3, 9, 0) | 13 => (3, 10, 0) | 14 => (3, 11, 0) | 15 => (2, 24, 0) | _ => (0, 0, 0)
    | 1 => match i.val % 16 with | 0 => (3, 48, 0) | 1 => (3, 72, 0) | 2 => (3, 74, 0) | 3 => (3, 73, 0) | 4 => (3, 75, 0) | 5 => (2, 28, 0) | 6 => (3, 84, 0) | 7 => (3, 86, 0) | 8 => (3, 87, 0) | 9 => (3, 85, 0) | 10 => (2, 32, 0) | 11 => (3, 56, 0) | 12 => (3, 80, 0) | 13 => (3, 92, 0) | 14 => (2, 33, 0) | 15 => (3, 94, 0) | _ => (0, 0, 0)
    | 2 => match i.val % 16 with | 0 => (3, 82, 0) | 1 => (2, 34, 0) | 2 => (3, 58, 0) | 3 => (2, 35, 0) | 4 => (4, 0, 0) | 5 => (5, 0, 0) | 6 => (5, 4, 0) | 7 => (5, 8, 0) | 8 => (5, 9, 0) | 9 => (5, 10, 0) | 10 => (5, 11, 0) | 11 => (5, 24, 4) | 12 => (6, 0, 0) | 13 => (7, 0, 0) | 14 => (7, 1, 0) | 15 => (7, 2, 0) | _ => (0, 0, 0)
    | 3 => match i.val % 16 with | 0 => (7, 3, 0) | 1 => (5, 28, 4) | 2 => (7, 4, 0) | 3 => (7, 5, 0) | 4 => (7, 7, 0) | 5 => (7, 6, 0) | 6 => (5, 32, 4) | 7 => (6, 8, 0) | 8 => (7, 16, 0) | 9 => (7, 20, 0) | 10 => (5, 33, 4) | 11 => (7, 21, 0) | 12 => (7, 17, 0) | 13 => (5, 34, 4) | 14 => (6, 10, 0) | 15 => (5, 35, 4) | _ => (0, 0, 0)
    | 4 => match i.val % 16 with | 0 => (4, 24, 0) | 1 => (5, 48, 0) | 2 => (5, 72, 0) | 3 => (5, 74, 0) | 4 => (5, 73, 0) | 5 => (5, 75, 0) | 6 => (5, 52, 4) | 7 => (7, 48, 0) | 8 => (7, 51, 0) | 9 => (7, 49, 0) | 10 => (7, 50, 0) | 11 => (5, 76, 4) | 12 => (7, 56, 4) | 13 => (6, 72, 0) | 14 => (7, 144, 0) | 15 => (5, 78, 4) | _ => (0, 0, 0)
    | 5 => match i.val % 16 with | 0 => (7, 145, 1) | 1 => (6, 74, 0) | 2 => (5, 77, 4) | 3 => (7, 58, 4) | 4 => (5, 79, 4) | 5 => (4, 28, 0) | 6 => (5, 84, 0) | 7 => (5, 86, 0) | 8 => (5, 87, 0) | 9 => (5, 85, 0) | 10 => (5, 88, 4) | 11 => (7, 68, 4) | 12 => (7, 152, 4) | 13 => (6, 84, 0) | 14 => (5, 90, 4) | 15 => (6, 86, 0) | _ => (0, 0, 0)
    | 6 => match i.val % 16 with | 0 => (7, 154, 5) | 1 => (5, 91, 4) | 2 => (7, 70, 5) | 3 => (5, 89, 4) | 4 => (4, 32, 0) | 5 => (5, 56, 0) | 6 => (5, 80, 0) | 7 => (5, 92, 0) | 8 => (5, 57, 4) | 9 => (7, 60, 0) | 10 => (7, 61, 2) | 11 => (5, 81, 4) | 12 => (7, 62, 4) | 13 => (5, 93, 4) | 14 => (4, 33, 0) | 15 => (5, 94, 0) | _ => (0, 0, 0)
    | 7 => match i.val % 16 with | 0 => (5, 82, 0) | 1 => (5, 95, 4) | 2 => (7, 63, 5) | 3 => (5, 83, 4) | 4 => (4, 34, 0) | 5 => (5, 58, 0) | 6 => (5, 59, 4) | 7 => (4, 35, 0) | 8 => (8, 0, 0) | 9 => (9, 0, 0) | 10 => (9, 4, 0) | 11 => (9, 8, 0) | 12 => (9, 9, 0) | 13 => (9, 10, 0) | 14 => (9, 11, 0) | 15 => (10, 0, 0) | _ => (0, 0, 0)
    | 8 => match i.val % 16 with | 0 => (11, 0, 0) | 1 => (12, 0, 0) | 2 => (12, 1, 0) | 3 => (12, 2, 0) | 4 => (12, 3, 0) | 5 => (10, 4, 0) | 6 => (12, 4, 0) | 7 => (12, 5, 0) | 8 => (12, 7, 0) | 9 => (12, 6, 0) | 10 => (10, 8, 0) | 11 => (11, 8, 0) | 12 => (12, 16, 0) | 13 => (12, 20, 0) | 14 => (10, 9, 0) | 15 => (12, 21, 0) | _ => (0, 0, 0)
    | 9 => match i.val % 16 with | 0 => (12, 17, 0) | 1 => (10, 10, 0) | 2 => (11, 10, 0) | 3 => (10, 11, 0) | 4 => (9, 24, 18) | 5 => (11, 24, 12) | 6 => (12, 24, 12) | 7 => (12, 26, 12) | 8 => (12, 25, 12) | 9 => (12, 27, 12) | 10 => (11, 28, 16) | 11 => (13, 0, 0) | 12 => (13, 1, 0) | 13 => (13, 2, 0) | 14 => (13, 3, 0) | 15 => (12, 32, 16) | _ => (0, 0, 0)
    | 10 => match i.val % 16 with | 0 => (13, 8, 4) | 1 => (13, 72, 18) | 2 => (14, 0, 0) | 3 => (12, 33, 16) | 4 => (14, 1, 0) | 5 => (13, 74, 18) | 6 => (12, 34, 16) | 7 => (13, 10, 4) | 8 => (12, 35, 16) | 9 => (9, 28, 18) | 10 => (12, 28, 12) | 11 => (12, 30, 12) | 12 => (12, 31, 12) | 13 => (12, 29, 12) | 14 => (12, 40, 16) | 15 => (13, 12, 4) | _ => (0, 0, 0)
    | 11 => match i.val % 16 with | 0 => (14, 4, 0) | 1 => (13, 84, 18) | 2 => (12, 41, 16) | 3 => (13, 86, 18) | 4 => (14, 5, 0) | 5 => (12, 43, 16) | 6 => (13, 14, 5) | 7 => (12, 42, 16) | 8 => (9, 32, 18) | 9 => (11, 32, 12) | 10 => (12, 36, 12) | 11 => (12, 44, 12) | 12 => (11, 33, 16) | 13 => (13, 16, 0) | 14 => (13, 17, 2) | 15 => (12, 38, 16) | _ => (0, 0, 0)
    | 12 => match i.val % 16 with | 0 => (13, 18, 4) | 1 => (12, 46, 16) | 2 => (9, 33, 18) | 3 => (12, 45, 12) | 4 => (12, 37, 12) | 5 => (12, 47, 16) | 6 => (13, 19, 5) | 7 => (12, 39, 16) | 8 => (9, 34, 18) | 9 => (11, 34, 12) | 10 => (11, 35, 16) | 11 => (9, 35, 18) | 12 => (8, 24, 0) | 13 => (9, 48, 0) | 14 => (9, 72, 0) | 15 => (9, 74, 0) | _ => (0, 0, 0)
    | 13 => match i.val % 16 with | 0 => (9, 73, 0) | 1 => (9, 75, 0) | 2 => (10, 48, 0) | 3 => (12, 48, 0) | 4 => (12, 51, 0) | 5 => (12, 49, 0) | 6 => (12, 50, 0) | 7 => (10, 72, 0) | 8 => (12, 120, 0) | 9 => (11, 72, 0) | 10 => (12, 144, 0) | 11 => (10, 74, 0) | 12 => (12, 145, 1) | 13 => (11, 74, 0) | 14 => (10, 73, 0) | 15 => (12, 121, 0) | _ => (0, 0, 0)
    | 14 => match i.val % 16 with | 0 => (10, 75, 0) | 1 => (9, 52, 18) | 2 => (12, 52, 12) | 3 => (12, 55, 12) | 4 => (12, 54, 12) | 5 => (12, 53, 12) | 6 => (12, 124, 16) | 7 => (14, 48, 0) | 8 => (13, 96, 4) | 9 => (13, 108, 18) | 10 => (12, 127, 16) | 11 => (13, 110, 19) | 12 => (13, 98, 5) | 13 => (12, 125, 16) | 14 => (14, 49, 0) | 15 => (12, 126, 16) | _ => (0, 0, 0)
    | 15 => match i.val % 16 with | 0 => (9, 76, 18) | 1 => (12, 56, 18) | 2 => (11, 76, 12) | 3 => (12, 148, 12) | 4 => (12, 57, 22) | 5 => (13, 100, 7) | 6 => (13, 102, 10) | 7 => (11, 77, 16) | 8 => (13, 101, 8) | 9 => (12, 150, 16) | 10 => (9, 78, 18) | 11 => (12, 151, 12) | 12 => (11, 78, 12) | 13 => (12, 149, 16) | 14 => (13, 103, 9) | 15 => (11, 79, 16) | _ => (0, 0, 0)
    | _ => (0, 0, 0)
  | 1 => match (i.val % 256) / 16 with
    | 0 => match i.val % 16 with | 0 => (9, 77, 18) | 1 => (12, 58, 18) | 2 => (12, 59, 22) | 3 => (9, 79, 18) | 4 => (8, 28, 0) | 5 => (9, 84, 0) | 6 => (9, 86, 0) | 7 => (9, 87, 0) | 8 => (9, 85, 0) | 9 => (10, 84, 0) | 10 => (12, 140, 0) | 11 => (12, 164, 0) | 12 => (11, 84, 0) | 13 => (10, 86, 0) | 14 => (11, 86, 0) | 15 => (12, 165, 1) | _ => (0, 0, 0)
    | 1 => match i.val % 16 with | 0 => (10, 87, 0) | 1 => (12, 141, 1) | 2 => (10, 85, 0) | 3 => (9, 88, 18) | 4 => (12, 68, 18) | 5 => (12, 152, 18) | 6 => (11, 88, 12) | 7 => (12, 69, 22) | 8 => (13, 114, 16) | 9 => (13, 112, 13) | 10 => (12, 153, 22) | 11 => (13, 113, 15) | 12 => (11, 89, 16) | 13 => (9, 90, 18) | 14 => (11, 90, 12) | 15 => (12, 155, 18) | _ => (0, 0, 0)
    | 2 => match i.val % 16 with | 0 => (11, 91, 16) | 1 => (13, 115, 14) | 2 => (12, 154, 22) | 3 => (9, 91, 18) | 4 => (12, 71, 18) | 5 => (12, 70, 22) | 6 => (9, 89, 18) | 7 => (8, 32, 0) | 8 => (9, 56, 0) | 9 => (9, 80, 0) | 10 => (9, 92, 0) | 11 => (10, 56, 0) | 12 => (12, 60, 0) | 13 => (12, 64, 0) | 14 => (10, 80, 0) | 15 => (12, 128, 0) | _ => (0, 0, 0)
    | 3 => match i.val % 16 with | 0 => (10, 92, 0) | 1 => (9, 57, 18) | 2 => (12, 65, 12) | 3 => (12, 61, 12) | 4 => (12, 129, 16) | 5 => (14, 60, 0) | 6 => (12, 130, 22) | 7 => (9, 81, 18) | 8 => (12, 62, 18) | 9 => (12, 66, 22) | 10 => (9, 93, 18) | 11 => (8, 33, 0) | 12 => (9, 94, 0) | 13 => (9, 82, 0) | 14 => (10, 94, 0) | 15 => (12, 131, 1) | _ => (0, 0, 0)
    | 4 => match i.val % 16 with | 0 => (10, 82, 0) | 1 => (9, 95, 18) | 2 => (12, 67, 18) | 3 => (12, 63, 22) | 4 => (9, 83, 18) | 5 => (8, 34, 0) | 6 => (9, 58, 0) | 7 => (10, 58, 0) | 8 => (9, 59, 18) | 9 => (8, 35, 0) | 10 => (15, 0, 0) | 11 => (16, 0, 0) | 12 => (16, 4, 0) | 13 => (16, 8, 0) | 14 => (16, 9, 0) | 15 => (16, 10, 0) | _ => (0, 0, 0)
    | 5 => match i.val % 16 with | 0 => (16, 11, 0) | 1 => (17, 0, 0) | 2 => (18, 0, 0) | 3 => (19, 0, 0) | 4 => (19, 1, 0) | 5 => (19, 2, 0) | 6 => (19, 3, 0) | 7 => (17, 4, 0) | 8 => (19, 4, 0) | 9 => (19, 5, 0) | 10 => (19, 7, 0) | 11 => (19, 6, 0) | 12 => (17, 8, 0) | 13 => (18, 8, 0) | 14 => (19, 16, 0) | 15 => (19, 20, 0) | _ => (0, 0, 0)
    | 6 => match i.val % 16 with | 0 => (17, 9, 0) | 1 => (19, 21, 0) | 2 => (19, 17, 0) | 3 => (17, 10, 0) | 4 => (18, 10, 0) | 5 => (17, 11, 0) | 6 => (17, 24, 90) | 7 => (20, 0, 0) | 8 => (21, 0, 0) | 9 => (21, 1, 0) | 10 => (21, 2, 0) | 11 => (21, 3, 0) | 12 => (20, 4, 4) | 13 => (22, 0, 0) | 14 => (22, 1, 0) | 15 => (22, 2, 0) | _ => (0, 0, 0)
    | 7 => match i.val % 16 with | 0 => (22, 3, 0) | 1 => (21, 8, 4) | 2 => (22, 8, 4) | 3 => (23, 0, 0) | 4 => (24, 0, 0) | 5 => (21, 9, 4) | 6 => (24, 1, 0) | 7 => (23, 1, 0) | 8 => (21, 10, 4) | 9 => (22, 10, 4) | 10 => (21, 11, 4) | 11 => (17, 28, 90) | 12 => (21, 4, 0) | 13 => (21, 5, 0) | 14 => (21, 7, 0) | 15 => (21, 6, 0) | _ => (0, 0, 0)
    | 8 => match i.val % 16 with | 0 => (21, 12, 4) | 1 => (22, 12, 4) | 2 => (24, 4, 0) | 3 => (23, 4, 0) | 4 => (21, 13, 4) | 5 => (23, 5, 0) | 6 => (24, 5, 0) | 7 => (21, 15, 4) | 8 => (22, 14, 5) | 9 => (21, 14, 4) | 10 => (17, 32, 90) | 11 => (20, 8, 0) | 12 => (21, 16, 0) | 13 => (21, 20, 0) | 14 => (20, 9, 4) | 15 => (22, 16, 0) | _ => (0, 0, 0)
    | 9 => match i.val % 16 with | 0 => (22, 17, 2) | 1 => (21, 18, 4) | 2 => (22, 18, 4) | 3 => (21, 22, 4) | 4 => (17, 33, 90) | 5 => (21, 21, 0) | 6 => (21, 17, 0) | 7 => (21, 23, 4) | 8 => (22, 19, 5) | 9 => (21, 19, 4) | 10 => (17, 34, 90) | 11 => (20, 10, 0) | 12 => (20, 11, 4) | 13 => (17, 35, 90) | 14 => (16, 24, 96) | 15 => (18, 24, 72) | _ => (0, 0, 0)
    | 10 => match i.val % 16 with | 0 => (19, 24, 72) | 1 => (19, 26, 72) | 2 => (19, 25, 72) | 3 => (19, 27, 72) | 4 => (20, 48, 96) | 5 => (22, 24, 48) | 6 => (22, 26, 48) | 7 => (22, 25, 48) | 8 => (22, 27, 48) | 9 => (21, 72, 96) | 10 => (23, 24, 48) | 11 => (22, 72, 96) | 12 => (24, 24, 48) | 13 => (21, 74, 96) | 14 => (24, 25, 49) | 15 => (22, 74, 96) | _ => (0, 0, 0)
    | 11 => match i.val % 16 with | 0 => (21, 73, 96) | 1 => (23, 25, 48) | 2 => (21, 75, 96) | 3 => (18, 28, 90) | 4 => (22, 28, 60) | 5 => (22, 30, 60) | 6 => (22, 31, 60) | 7 => (22, 29, 60) | 8 => (23, 32, 64) | 9 => (25, 0, 0) | 10 => (25, 24, 24) | 11 => (25, 28, 30) | 12 => (23, 33, 64) | 13 => (25, 30, 30) | 14 => (25, 26, 24) | 15 => (23, 34, 64) | _ => (0, 0, 0)
    | 12 => match i.val % 16 with | 0 => (25, 2, 0) | 1 => (23, 35, 64) | 2 => (19, 32, 90) | 3 => (22, 32, 66) | 4 => (22, 76, 108) | 5 => (24, 32, 60) | 6 => (22, 33, 70) | 7 => (25, 32, 36) | 8 => (25, 33, 38) | 9 => (22, 77, 112) | 10 => (25, 34, 40) | 11 => (24, 35, 64) | 12 => (19, 33, 90) | 13 => (24, 33, 60) | 14 => (22, 78, 108) | 15 => (24, 34, 64) | _ => (0, 0, 0)
    | 13 => match i.val % 16 with | 0 => (25, 35, 41) | 1 => (22, 79, 112) | 2 => (19, 34, 90) | 3 => (22, 34, 66) | 4 => (22, 35, 70) | 5 => (19, 35, 90) | 6 => (16, 28, 96) | 7 => (19, 28, 72) | 8 => (19, 30, 72) | 9 => (19, 31, 72) | 10 => (19, 29, 72) | 11 => (21, 84, 96) | 12 => (23, 28, 48) | 13 => (24, 28, 48) | 14 => (22, 84, 96) | 15 => (21, 86, 96) | _ => (0, 0, 0)
    | 14 => match i.val % 16 with | 0 => (22, 86, 96) | 1 => (24, 29, 49) | 2 => (21, 87, 96) | 3 => (23, 29, 49) | 4 => (21, 85, 96) | 5 => (19, 40, 90) | 6 => (22, 40, 66) | 7 => (24, 36, 66) | 8 => (22, 88, 108) | 9 => (22, 41, 70) | 10 => (25, 41, 38) | 11 => (25, 40, 36) | 12 => (24, 38, 70) | 13 => (25, 42, 41) | 14 => (22, 89, 112) | 15 => (19, 41, 90) | _ => (0, 0, 0)
    | 15 => match i.val % 16 with | 0 => (22, 90, 108) | 1 => (24, 37, 66) | 2 => (22, 91, 112) | 3 => (25, 43, 40) | 4 => (24, 39, 70) | 5 => (19, 43, 90) | 6 => (22, 43, 66) | 7 => (22, 42, 70) | 8 => (19, 42, 90) | 9 => (16, 32, 96) | 10 => (18, 32, 72) | 11 => (19, 36, 72) | 12 => (19, 44, 72) | 13 => (20, 56, 96) | 14 => (22, 36, 48) | 15 => (22, 44, 48) | _ => (0, 0, 0)
    | _ => (0, 0, 0)
  | 2 => match (i.val % 256) / 16 with
    | 0 => match i.val % 16 with | 0 => (21, 80, 96) | 1 => (23, 36, 48) | 2 => (21, 92, 96) | 3 => (18, 33, 90) | 4 => (22, 45, 60) | 5 => (22, 37, 60) | 6 => (23, 38, 64) | 7 => (25, 16, 0) | 8 => (23, 39, 70) | 9 => (19, 38, 90) | 10 => (22, 38, 66) | 11 => (22, 46, 70) | 12 => (19, 46, 90) | 13 => (16, 33, 96) | 14 => (19, 45, 72) | 15 => (19, 37, 72) | _ => (0, 0, 0)
    | 1 => match i.val % 16 with | 0 => (21, 94, 96) | 1 => (23, 37, 49) | 2 => (21, 82, 96) | 3 => (19, 47, 90) | 4 => (22, 47, 66) | 5 => (22, 39, 70) | 6 => (19, 39, 90) | 7 => (16, 34, 96) | 8 => (18, 34, 72) | 9 => (20, 58, 96) | 10 => (18, 35, 90) | 11 => (16, 35, 96) | 12 => (15, 24, 0) | 13 => (16, 48, 0) | 14 => (16, 72, 0) | 15 => (16, 74, 0) | _ => (0, 0, 0)
    | 2 => match i.val % 16 with | 0 => (16, 73, 0) | 1 => (16, 75, 0) | 2 => (17, 48, 0) | 3 => (19, 48, 0) | 4 => (19, 51, 0) | 5 => (19, 49, 0) | 6 => (19, 50, 0) | 7 => (17, 72, 0) | 8 => (19, 120, 0) | 9 => (18, 72, 0) | 10 => (19, 144, 0) | 11 => (17, 74, 0) | 12 => (19, 145, 1) | 13 => (18, 74, 0) | 14 => (17, 73, 0) | 15 => (19, 121, 0) | _ => (0, 0, 0)
    | 3 => match i.val % 16 with | 0 => (17, 75, 0) | 1 => (17, 52, 90) | 2 => (21, 48, 0) | 3 => (21, 51, 0) | 4 => (21, 49, 0) | 5 => (21, 50, 0) | 6 => (21, 96, 4) | 7 => (24, 48, 0) | 8 => (22, 96, 4) | 9 => (23, 48, 0) | 10 => (21, 99, 4) | 11 => (23, 49, 1) | 12 => (22, 98, 5) | 13 => (21, 97, 4) | 14 => (24, 49, 0) | 15 => (21, 98, 4) | _ => (0, 0, 0)
    | 4 => match i.val % 16 with | 0 => (17, 76, 90) | 1 => (21, 100, 60) | 2 => (20, 72, 0) | 3 => (21, 144, 0) | 4 => (21, 102, 64) | 5 => (22, 120, 1) | 6 => (22, 122, 4) | 7 => (20, 73, 4) | 8 => (22, 121, 2) | 9 => (21, 146, 4) | 10 => (17, 78, 90) | 11 => (21, 147, 0) | 12 => (20, 74, 0) | 13 => (21, 145, 4) | 14 => (22, 123, 3) | 15 => (20, 75, 4) | _ => (0, 0, 0)
    | 5 => match i.val % 16 with | 0 => (17, 77, 90) | 1 => (21, 101, 60) | 2 => (21, 103, 64) | 3 => (17, 79, 90) | 4 => (16, 52, 96) | 5 => (19, 52, 72) | 6 => (19, 55, 72) | 7 => (19, 54, 72) | 8 => (19, 53, 72) | 9 => (21, 108, 96) | 10 => (24, 52, 48) | 11 => (23, 52, 48) | 12 => (22, 108, 96) | 13 => (21, 111, 96) | 14 => (22, 110, 97) | 15 => (23, 53, 49) | _ => (0, 0, 0)
    | 6 => match i.val % 16 with | 0 => (21, 110, 96) | 1 => (24, 53, 49) | 2 => (21, 109, 96) | 3 => (19, 124, 90) | 4 => (24, 56, 90) | 5 => (22, 124, 66) | 6 => (22, 132, 108) | 7 => (24, 57, 94) | 8 => (25, 125, 39) | 9 => (25, 126, 41) | 10 => (22, 125, 70) | 11 => (25, 124, 36) | 12 => (22, 133, 112) | 13 => (19, 127, 90) | 14 => (22, 135, 108) | 15 => (22, 127, 66) | _ => (0, 0, 0)
    | 7 => match i.val % 16 with | 0 => (22, 134, 112) | 1 => (25, 127, 37) | 2 => (22, 126, 70) | 3 => (19, 125, 90) | 4 => (24, 58, 90) | 5 => (24, 59, 94) | 6 => (19, 126, 90) | 7 => (16, 76, 96) | 8 => (19, 56, 96) | 9 => (18, 76, 72) | 10 => (19, 148, 72) | 11 => (21, 56, 96) | 12 => (22, 100, 49) | 13 => (23, 56, 72) | 14 => (20, 80, 96) | 15 => (22, 128, 72) | _ => (0, 0, 0)
    | 8 => match i.val % 16 with | 0 => (21, 156, 96) | 1 => (19, 57, 114) | 2 => (23, 57, 84) | 3 => (22, 102, 66) | 4 => (22, 129, 88) | 5 => (25, 120, 2) | 6 => (22, 130, 94) | 7 => (18, 77, 90) | 8 => (22, 101, 60) | 9 => (23, 59, 94) | 10 => (19, 150, 90) | 11 => (16, 78, 96) | 12 => (19, 151, 72) | 13 => (18, 78, 72) | 14 => (21, 158, 112) | 15 => (22, 131, 73) | _ => (0, 0, 0)
    | 9 => match i.val % 16 with | 0 => (20, 82, 96) | 1 => (19, 149, 90) | 2 => (23, 58, 90) | 3 => (22, 103, 64) | 4 => (18, 79, 90) | 5 => (16, 77, 96) | 6 => (19, 58, 96) | 7 => (21, 58, 96) | 8 => (19, 59, 114) | 9 => (16, 79, 96) | 10 => (15, 28, 0) | 11 => (16, 84, 0) | 12 => (16, 86, 0) | 13 => (16, 87, 0) | 14 => (16, 85, 0) | 15 => (17, 84, 0) | _ => (0, 0, 0)
    | 10 => match i.val % 16 with | 0 => (19, 140, 0) | 1 => (19, 164, 0) | 2 => (18, 84, 0) | 3 => (17, 86, 0) | 4 => (18, 86, 0) | 5 => (19, 165, 1) | 6 => (17, 87, 0) | 7 => (19, 141, 1) | 8 => (17, 85, 0) | 9 => (17, 88, 90) | 10 => (21, 116, 60) | 11 => (21, 160, 60) | 12 => (20, 84, 0) | 13 => (21, 118, 64) | 14 => (22, 142, 4) | 15 => (22, 140, 1) | _ => (0, 0, 0)
    | 11 => match i.val % 16 with | 0 => (21, 162, 64) | 1 => (22, 141, 3) | 2 => (20, 85, 4) | 3 => (17, 90, 90) | 4 => (20, 86, 0) | 5 => (21, 163, 60) | 6 => (20, 87, 4) | 7 => (22, 143, 2) | 8 => (21, 161, 64) | 9 => (17, 91, 90) | 10 => (21, 119, 60) | 11 => (21, 117, 64) | 12 => (17, 89, 90) | 13 => (16, 88, 96) | 14 => (19, 68, 96) | 15 => (19, 152, 96) | _ => (0, 0, 0)
    | 12 => match i.val % 16 with | 0 => (18, 88, 72) | 1 => (21, 68, 96) | 2 => (23, 60, 96) | 3 => (22, 112, 73) | 4 => (21, 152, 96) | 5 => (22, 136, 73) | 6 => (20, 92, 96) | 7 => (19, 69, 114) | 8 => (22, 114, 90) | 9 => (23, 61, 108) | 10 => (22, 138, 94) | 11 => (25, 140, 3) | 12 => (22, 137, 88) | 13 => (19, 153, 114) | 14 => (23, 62, 114) | 15 => (22, 113, 88) | _ => (0, 0, 0)
    | 13 => match i.val % 16 with | 0 => (18, 89, 90) | 1 => (16, 90, 96) | 2 => (18, 90, 72) | 3 => (19, 155, 96) | 4 => (20, 94, 96) | 5 => (22, 139, 72) | 6 => (21, 154, 112) | 7 => (18, 91, 90) | 8 => (22, 115, 84) | 9 => (23, 63, 118) | 10 => (19, 154, 114) | 11 => (16, 91, 96) | 12 => (19, 71, 96) | 13 => (21, 70, 112) | 14 => (19, 70, 114) | 15 => (16, 89, 96) | _ => (0, 0, 0)
    | 14 => match i.val % 16 with | 0 => (15, 32, 0) | 1 => (16, 56, 0) | 2 => (16, 80, 0) | 3 => (16, 92, 0) | 4 => (17, 56, 0) | 5 => (19, 60, 0) | 6 => (19, 64, 0) | 7 => (17, 80, 0) | 8 => (19, 128, 0) | 9 => (17, 92, 0) | 10 => (17, 57, 90) | 11 => (21, 60, 0) | 12 => (21, 61, 60) | 13 => (21, 104, 4) | 14 => (24, 60, 0) | 15 => (21, 112, 4) | _ => (0, 0, 0)
    | 15 => match i.val % 16 with | 0 => (17, 81, 90) | 1 => (21, 105, 60) | 2 => (21, 113, 64) | 3 => (17, 93, 90) | 4 => (16, 57, 96) | 5 => (19, 65, 72) | 6 => (19, 61, 72) | 7 => (21, 114, 96) | 8 => (24, 61, 49) | 9 => (21, 106, 96) | 10 => (19, 129, 90) | 11 => (24, 62, 90) | 12 => (24, 63, 118) | 13 => (19, 130, 114) | 14 => (16, 81, 96) | 15 => (19, 62, 96) | _ => (0, 0, 0)
    | _ => (0, 0, 0)
  | 3 => match (i.val % 256) / 16 with
    | 0 => match i.val % 16 with | 0 => (21, 62, 96) | 1 => (19, 66, 114) | 2 => (16, 93, 96) | 3 => (15, 33, 0) | 4 => (16, 94, 0) | 5 => (16, 82, 0) | 6 => (17, 94, 0) | 7 => (19, 131, 1) | 8 => (17, 82, 0) | 9 => (17, 95, 90) | 10 => (21, 115, 60) | 11 => (21, 107, 64) | 12 => (17, 83, 90) | 13 => (16, 95, 96) | 14 => (19, 67, 96) | 15 => (21, 63, 112) | _ => (0, 0, 0)
    | 1 => match i.val % 16 with | 0 => (19, 63, 114) | 1 => (16, 83, 96) | 2 => (15, 34, 0) | 3 => (16, 58, 0) | 4 => (17, 58, 0) | 5 => (17, 59, 90) | 6 => (16, 59, 96) | 7 => (15, 35, 0) | _ => (0, 0, 0)
    | _ => (0, 0, 0)
  | _ => (0, 0, 0)

lemma orbMapWRaw_lt (i : Fin 792) :
    (orbMapWRaw i).1 < 26 ∧ (orbMapWRaw i).2.1 < 168 ∧ (orbMapWRaw i).2.2 < 120 := by
  decide +revert +kernel

def orbMapW (i : Fin 792) : Fin 26 × Fin 168 × Fin 120 :=
  (⟨(orbMapWRaw i).1, (orbMapWRaw_lt i).1⟩,
   ⟨(orbMapWRaw i).2.1, (orbMapWRaw_lt i).2.1⟩,
   ⟨(orbMapWRaw i).2.2, (orbMapWRaw_lt i).2.2⟩)

lemma orbMapW_spec (i : Fin 792) (k : Fin 5) :
    gl3 (orbMapW i).2.1 (mono5Arr i k) = orbWRep (orbMapW i).1 (perm5Apply (orbMapW i).2.2 k) := by
  decide +revert +kernel

lemma orbMapW_mult_sum (r : Fin 26) :
    (∑ i ∈ (Finset.univ : Finset (Fin 792)).filter (fun i => (orbMapW i).1 = r),
      120 / stabSizePat (eqPat5 (mono5Arr i))) = orbWMult r := by
  decide +revert +kernel

lemma stabSizePat_dvd_120 (p : Fin 16) : stabSizePat p ∣ 120 := by
  decide +revert

/-- Exact `32,768 → 26` orbit collapse theorem (NO `32,768` enumeration!). -/
theorem sum_w5_eq_sum_orbits26 (c : Bool) :
    (∑ w5 : Fin 5 → Fin 8, baseTermW c (consZero8 w5)) =
    ∑ r : Fin 26, (orbWMult r : ℚ) * baseTermW c (consZero8 (orbWRep r)) := by
  -- Step 1: Fiber over sorted monotone index `i : Fin 792`
  have hidx : ∀ w5 : Fin 5 → Fin 8, mono5Rank (w5 ∘ Tuple.sort w5) < 792 := fun w5 => by
    rcases mono5Arr_mono5Rank (w5 ∘ Tuple.sort w5) (Tuple.monotone_sort w5) with ⟨i, hi⟩
    rw [← hi, mono5Rank_lt]; exact i.isLt
  let toMonoIdx : (Fin 5 → Fin 8) → Fin 792 := fun w5 =>
    ⟨mono5Rank (w5 ∘ Tuple.sort w5), hidx w5⟩
  have htoMonoEq : ∀ w5 : Fin 5 → Fin 8, mono5Arr (toMonoIdx w5) = w5 ∘ Tuple.sort w5 := fun w5 => by
    rcases mono5Arr_mono5Rank (w5 ∘ Tuple.sort w5) (Tuple.monotone_sort w5) with ⟨i, hi⟩
    have hi2 : toMonoIdx w5 = i := by
      ext; dsimp [toMonoIdx]; rw [← hi, mono5Rank_lt]
    rw [hi2, hi]
  rw [← Finset.sum_fiberwise_of_maps_to (g := toMonoIdx) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hmonoTerm : ∀ i : Fin 792,
      (∑ w5 ∈ (Finset.univ : Finset (Fin 5 → Fin 8)).filter (fun w5 => toMonoIdx w5 = i),
        baseTermW c (consZero8 w5)) =
      ((120 / stabSizePat (eqPat5 (mono5Arr i)) : Nat) : ℚ) *
        baseTermW c (consZero8 (orbWRep (orbMapW i).1)) := by
    intro i
    have hfiltEq :
        (Finset.univ : Finset (Fin 5 → Fin 8)).filter (fun w5 => toMonoIdx w5 = i) =
        (Finset.univ : Finset (Fin 5 → Fin 8)).filter (fun w5 => w5 ∘ Tuple.sort w5 = mono5Arr i) := by
      ext w5
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; rw [← h, htoMonoEq]
      · intro h; apply mono5Arr_injective; rw [htoMonoEq, h]
    rw [hfiltEq]
    have hconst : ∀ w5 ∈ (Finset.univ : Finset (Fin 5 → Fin 8)).filter (fun w5 => w5 ∘ Tuple.sort w5 = mono5Arr i),
        baseTermW c (consZero8 w5) = baseTermW c (consZero8 (orbWRep (orbMapW i).1)) := by
      intro w5 hw5
      have hsort : w5 ∘ Tuple.sort w5 = mono5Arr i := (Finset.mem_filter.mp hw5).2
      rw [← baseTermW_consZero8_perm5 c w5 (Tuple.sort w5), hsort]
      -- Apply GL(3,2) linear map gl3 (orbMapW i).2.1
      have hgl : consZero8 (gl3 (orbMapW i).2.1 ∘ mono5Arr i) =
          gl3 (orbMapW i).2.1 ∘ consZero8 (mono5Arr i) := by
        funext k; refine Fin.cases (by simp [consZero8, gl3_zero]) (fun j => rfl) k
      rw [← baseTermW_linear c (gl3 (orbMapW i).2.1) (gl3_linear _) (gl3_injective _) (gl3_zero _)]
      rw [← hgl]
      have hspec : gl3 (orbMapW i).2.1 ∘ mono5Arr i =
          orbWRep (orbMapW i).1 ∘ perm5Equiv (orbMapW i).2.2 := by
        funext k; exact orbMapW_spec i k
      rw [hspec]
      exact baseTermW_consZero8_perm5 c _ _
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard := sort_fiber_card_mul_stab (mono5Arr i) (mono5Arr_monotone i)
    have hpos := stabSizePat_pos (eqPat5 (mono5Arr i))
    have hdiv : ((Finset.univ : Finset (Fin 5 → Fin 8)).filter fun w5 => w5 ∘ Tuple.sort w5 = mono5Arr i).card =
        120 / stabSizePat (eqPat5 (mono5Arr i)) := by
      exact Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt hpos) hcard
    rw [hdiv]
  simp_rw [hmonoTerm]
  -- Step 2: Fiber 792 monotone tuples over 26 orbit reps!
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin 792 => (orbMapW i).1) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl; intro r _
  have hcr : ∀ i ∈ (Finset.univ : Finset (Fin 792)).filter (fun i => (orbMapW i).1 = r),
      ((120 / stabSizePat (eqPat5 (mono5Arr i)) : Nat) : ℚ) *
        baseTermW c (consZero8 (orbWRep (orbMapW i).1)) =
      ((120 / stabSizePat (eqPat5 (mono5Arr i)) : Nat) : ℚ) *
        baseTermW c (consZero8 (orbWRep r)) := by
    intro i hi; rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl hcr, ← Finset.sum_mul]
  have hsumEq : (∑ i ∈ (Finset.univ : Finset (Fin 792)).filter (fun i => (orbMapW i).1 = r),
      ((120 / stabSizePat (eqPat5 (mono5Arr i)) : Nat) : ℚ)) = (orbWMult r : ℚ) := by
    exact_mod_cast orbMapW_mult_sum r
  rw [hsumEq]

-- ============================================================================
-- 4. Exact Evaluation of All 26 Orbits (Red & Blue)
-- ============================================================================

private lemma orbitW_0_r :
    baseTermW true (consZero8 (orbWRep 0)) = (0 : ℚ) / 1 := by
  have hsum : baseTermW true (consZero8 (orbWRep 0)) =
      (1 / (2 : ℚ) ^ 0) *
      (([0] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 32767) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 0)) 32767 0
      []
      []
      [0]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 32767) (maskToEdges 0) = (0 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 32767 0 32767 0 15 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g0_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0]
  norm_num

private lemma orbitW_0_b :
    baseTermW false (consZero8 (orbWRep 0)) = (3224250993845813653378583952222765366236310468676686894141080735902314281727659864884458262991012343853225904160871297166268620474444853240187120943506617521488043186325271958144522855317916442413322173310241594962723448891888486929114617394306970711435809542231878033244337804514940007776007400248294823380139035643942727410934987729819815830402107603703839142407769789322339779213338508460922251268319458715027091874167487839404132577469208146030493011 : ℚ) / 800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 0)) =
      (1 / (2 : ℚ) ^ 0) *
      (([0] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 32767) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 0)) 32767 0
      []
      []
      [0]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 32767) (maskToEdges 0) = (3224250993845813653378583952222765366236310468676686894141080735902314281727659864884458262991012343853225904160871297166268620474444853240187120943506617521488043186325271958144522855317916442413322173310241594962723448891888486929114617394306970711435809542231878033244337804514940007776007400248294823380139035643942727410934987729819815830402107603703839142407769789322339779213338508460922251268319458715027091874167487839404132577469208146030493011 : ℚ) / 800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 32767 0 32767 0 15 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g0_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0]
  norm_num

private lemma orbitW_1_r :
    baseTermW true (consZero8 (orbWRep 1)) = (1267342350758046918576910877274262201277185597246201401111773305358401963622791670373580549267544535501253217328226292012442938989336120265542974616295575496158119612555634589327836325853204752007637683 : ℚ) / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 1)) =
      (1 / (2 : ℚ) ^ 5) *
      (([0] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 5871) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 1)) 5871 5
      []
      [((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 5871) (maskToEdges 0) = (1267342350758046918576910877274262201277185597246201401111773305358401963622791670373580549267544535501253217328226292012442938989336120265542974616295575496158119612555634589327836325853204752007637683 : ℚ) / 156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 5871 0 5871 0 10 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g1_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0]
  norm_num

private lemma orbitW_1_b :
    baseTermW false (consZero8 (orbWRep 1)) = (204644588148371003741570459126429027456009532059594624340288931432355884674373473896249360409918575709450439669133704436063862204847774458281822385547418212703548955937381929279143534314743299966298254238818755039964280303379686404181432685481322779644459637750478859877873598141082904882392690542560441 : ℚ) / 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 1)) =
      (1 / (2 : ℚ) ^ 5) *
      (([0] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 5871) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 1)) 5871 5
      []
      [((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 5871) (maskToEdges 0) = (204644588148371003741570459126429027456009532059594624340288931432355884674373473896249360409918575709450439669133704436063862204847774458281822385547418212703548955937381929279143534314743299966298254238818755039964280303379686404181432685481322779644459637750478859877873598141082904882392690542560441 : ℚ) / 6250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 5871 0 5871 0 10 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g1_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0]
  norm_num

private lemma orbitW_2_r :
    baseTermW true (consZero8 (orbWRep 2)) = (10683547595094443889874438500365051008237880745907036203335319916075205890868375011120741647802633606503759651984678876037328816968008360796628923848886726488474358837666903767983508977559614256022913049 : ℚ) / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 2)) =
      (1 / (2 : ℚ) ^ 8) *
      (([0, 408, 3096, 3456, 12312, 12672, 15360, 15768] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 16999) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 2)) 16999 8
      [(3 : Fin 15), (7 : Fin 15), (10 : Fin 15)]
      [((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 408, 3096, 3456, 12312, 12672, 15360, 15768]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 16999) (maskToEdges 0) = (16469227183786131055823901667091552001200828738678796462980758612209974521675655289844902276593824318002805915134472556853497313898919511423512709270621986896008352187607717837764958779743584681662766160238319351157221375471099125128960981021631813263941 : ℚ) / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 16999 0 6451 0 7 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (5 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g2_r]; norm_num
  have ht1 : baseGraphVSum true (maskToEdges 16999) (maskToEdges 408) = (-3442561298897085481537757160813940383284496587426277994736914938513949652594933949670989000707691548863747212572102184447128524040266762721368991190480510466616744191684027749479040817963459976551709492412773117052407125157033041709653660340543937754647 : ℚ) / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 16999 408 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (5 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_r]; norm_num
  have ht2 : baseGraphVSum true (maskToEdges 16999) (maskToEdges 3096) = (-3442561298897085481537757160813940383284496587426277994736914938513949652594933949670989000707691548863747212572102184447128524040266762721368991190480510466616744191684027749479040817963459976551709492412773117052407125157033041709653660340543937754647 : ℚ) / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 16999 3096 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (5 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_r]; norm_num
  have ht3 : baseGraphVSum true (maskToEdges 16999) (maskToEdges 3456) = (-3442561298897085481537757160813940383284496587426277994736914938513949652594933949670989000707691548863747212572102184447128524040266762721368991190480510466616744191684027749479040817963459976551709492412773117052407125157033041709653660340543937754647 : ℚ) / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 16999 3456 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (5 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_r]; norm_num
  have ht4 : baseGraphVSum true (maskToEdges 16999) (maskToEdges 12312) = (-3442561298897085481537757160813940383284496587426277994736914938513949652594933949670989000707691548863747212572102184447128524040266762721368991190480510466616744191684027749479040817963459976551709492412773117052407125157033041709653660340543937754647 : ℚ) / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 16999 12312 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (5 : Fin 6) | 3 => (1 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (1 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_r]; norm_num
  have ht5 : baseGraphVSum true (maskToEdges 16999) (maskToEdges 12672) = (-3442561298897085481537757160813940383284496587426277994736914938513949652594933949670989000707691548863747212572102184447128524040266762721368991190480510466616744191684027749479040817963459976551709492412773117052407125157033041709653660340543937754647 : ℚ) / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 16999 12672 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (5 : Fin 6) | 3 => (1 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (3 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_r]; norm_num
  have ht6 : baseGraphVSum true (maskToEdges 16999) (maskToEdges 15360) = (-3442561298897085481537757160813940383284496587426277994736914938513949652594933949670989000707691548863747212572102184447128524040266762721368991190480510466616744191684027749479040817963459976551709492412773117052407125157033041709653660340543937754647 : ℚ) / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 16999 15360 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (5 : Fin 6) | 2 => (0 : Fin 6) | 3 => (1 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (3 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_r]; norm_num
  have ht7 : baseGraphVSum true (maskToEdges 16999) (maskToEdges 15768) = (8459559647634159389352416697938110701801303084241685986774858985303805750241298412629328386773378417781181221092012100244205357129884409223352807411815766499081856497563210166302689719061020880056656013838319351157221375471099125128960981021631813263941 : ℚ) / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 16999 15768 16999 15768 7 8 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g4_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  norm_num

private lemma orbitW_2_b :
    baseTermW false (consZero8 (orbWRep 2)) = (10081679997790778742790546441902771737584916669814777160399511886858887239923076588027463044736874921855227698050693631942277492141615795328984246290232159973522429480542101029795739085059765553601227227287226882947592874842966958290346339659456062245353 : ℚ) / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 2)) =
      (1 / (2 : ℚ) ^ 8) *
      (([0, 408, 3096, 3456, 12312, 12672, 15360, 15768] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 16999) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 2)) 16999 8
      [(3 : Fin 15), (7 : Fin 15), (10 : Fin 15)]
      [((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 408, 3096, 3456, 12312, 12672, 15360, 15768]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 16999) (maskToEdges 0) = (8510086944055693521448935706439325914360609314050793606521146701112455961556041001861443774367668924826329456103213658991427579751827236859469848472575972225443369674264283735131820922133163177597408385787226882947592874842966958290346339659456062245353 : ℚ) / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 16999 0 6451 0 7 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (5 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g2_b]; norm_num
  have ht1 : baseGraphVSum false (maskToEdges 16999) (maskToEdges 408) = (16243356797888486176744905615772085811476283156209099005647845669893722140516614544172546897148778864195122073116296764975869948611684092330591444061632209491035612429296480708431618093657477754684487927 : ℚ) / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 16999 408 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (5 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_b]; norm_num
  have ht2 : baseGraphVSum false (maskToEdges 16999) (maskToEdges 3096) = (16243356797888486176744905615772085811476283156209099005647845669893722140516614544172546897148778864195122073116296764975869948611684092330591444061632209491035612429296480708431618093657477754684487927 : ℚ) / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 16999 3096 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (5 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_b]; norm_num
  have ht3 : baseGraphVSum false (maskToEdges 16999) (maskToEdges 3456) = (16243356797888486176744905615772085811476283156209099005647845669893722140516614544172546897148778864195122073116296764975869948611684092330591444061632209491035612429296480708431618093657477754684487927 : ℚ) / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 16999 3456 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (5 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_b]; norm_num
  have ht4 : baseGraphVSum false (maskToEdges 16999) (maskToEdges 12312) = (16243356797888486176744905615772085811476283156209099005647845669893722140516614544172546897148778864195122073116296764975869948611684092330591444061632209491035612429296480708431618093657477754684487927 : ℚ) / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 16999 12312 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (5 : Fin 6) | 3 => (1 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (1 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_b]; norm_num
  have ht5 : baseGraphVSum false (maskToEdges 16999) (maskToEdges 12672) = (16243356797888486176744905615772085811476283156209099005647845669893722140516614544172546897148778864195122073116296764975869948611684092330591444061632209491035612429296480708431618093657477754684487927 : ℚ) / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 16999 12672 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (5 : Fin 6) | 3 => (1 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (3 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_b]; norm_num
  have ht6 : baseGraphVSum false (maskToEdges 16999) (maskToEdges 15360) = (16243356797888486176744905615772085811476283156209099005647845669893722140516614544172546897148778864195122073116296764975869948611684092330591444061632209491035612429296480708431618093657477754684487927 : ℚ) / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 16999 15360 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (5 : Fin 6) | 2 => (0 : Fin 6) | 3 => (1 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (3 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_b]; norm_num
  have ht7 : baseGraphVSum false (maskToEdges 16999) (maskToEdges 15768) = (1907258972792772258085213807902966073923454131853301310889169670669085233980143447689954176816813600367052696128395545907605435364393898400143777670909022026980121829242029899400686391791881276794353312587226882947592874842966958290346339659456062245353 : ℚ) / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 16999 15768 16999 15768 7 8 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g4_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  norm_num

private lemma orbitW_3_r :
    baseTermW true (consZero8 (orbWRep 3)) = (37145978513665517015572312364879872525882382108314526054390256524806696559322120147509773149157334512572500052584276952701787502226562380755713997734785926488474358837666903767983508977559614256022913049 : ℚ) / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 3)) =
      (1 / (2 : ℚ) ^ 9) *
      (([0] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 615) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 3)) 615 9
      []
      [((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (1 : Fin 8) | 2 => (1 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 615) (maskToEdges 0) = (37145978513665517015572312364879872525882382108314526054390256524806696559322120147509773149157334512572500052584276952701787502226562380755713997734785926488474358837666903767983508977559614256022913049 : ℚ) / 97656250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 615 0 615 0 6 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g5_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0]
  norm_num

private lemma orbitW_3_b :
    baseTermW false (consZero8 (orbWRep 3)) = (23862176213515862079494359930065260796215557944572811446286649491478923525652781729364357494685895325855426283595160907569470482150300106959486258692362775496158119612555634589327836325853204752007637683 : ℚ) / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 3)) =
      (1 / (2 : ℚ) ^ 9) *
      (([0] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 615) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 3)) 615 9
      []
      [((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (1 : Fin 8) | 2 => (1 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 615) (maskToEdges 0) = (23862176213515862079494359930065260796215557944572811446286649491478923525652781729364357494685895325855426283595160907569470482150300106959486258692362775496158119612555634589327836325853204752007637683 : ℚ) / 97656250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 615 0 615 0 6 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g5_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0]
  norm_num

private lemma orbitW_4_r :
    baseTermW true (consZero8 (orbWRep 4)) = (0 : ℚ) / 1 := by
  have hsum : baseTermW true (consZero8 (orbWRep 4)) =
      (1 / (2 : ℚ) ^ 9) *
      (([0, 204, 340, 408, 1548, 1728, 1880, 1940, 2580, 2776, 2880, 2956, 3096, 3284, 3404, 3456] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 28707) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 4)) 28707 9
      [(2 : Fin 15), (3 : Fin 15), (6 : Fin 15), (7 : Fin 15)]
      [((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((9 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 204, 340, 408, 1548, 1728, 1880, 1940, 2580, 2776, 2880, 2956, 3096, 3284, 3404, 3456]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 28707) (maskToEdges 0) = (180609477810325715866376626675114594858736201610777283732598580310171580631613851369936911133602374968453836867862109884335959352712075247169660314639980538396269229539002133911851580798036528304206217441 : ℚ) / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 28707 0 5905 0 6 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g6_r]; norm_num
  have ht1 : baseGraphVSum true (maskToEdges 28707) (maskToEdges 204) = (-37937089159735044992793935361887559344968320345737837130291379922563783480226039055931756767470442027388772521297584044087100572925352841858800822314069028473106837287889442125294854280972433264053463781 : ℚ) / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 28707 204 5905 102 6 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g7_r]; norm_num
  have ht2 : baseGraphVSum true (maskToEdges 28707) (maskToEdges 340) = (-37937089159735044992793935361887559344968320345737837130291379922563783480226039055931756767470442027388772521297584044087100572925352841858800822314069028473106837287889442125294854280972433264053463781 : ℚ) / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 28707 340 5905 102 6 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (3 : Fin 6) | 3 => (5 : Fin 6) | 4 => (4 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g7_r]; norm_num
  have ht3 : baseGraphVSum true (maskToEdges 28707) (maskToEdges 408) = (-37937089159735044992793935361887559344968320345737837130291379922563783480226039055931756767470442027388772521297584044087100572925352841858800822314069028473106837287889442125294854280972433264053463781 : ℚ) / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 28707 408 5905 102 6 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (4 : Fin 6) | 4 => (2 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (4 : Fin 6) | 3 => (5 : Fin 6) | 4 => (3 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g7_r]; norm_num
  have ht4 : baseGraphVSum true (maskToEdges 28707) (maskToEdges 1548) = (-37937089159735044992793935361887559344968320345737837130291379922563783480226039055931756767470442027388772521297584044087100572925352841858800822314069028473106837287889442125294854280972433264053463781 : ℚ) / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 28707 1548 5905 102 6 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (5 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g7_r]; norm_num
  have ht5 : baseGraphVSum true (maskToEdges 28707) (maskToEdges 1728) = (-37937089159735044992793935361887559344968320345737837130291379922563783480226039055931756767470442027388772521297584044087100572925352841858800822314069028473106837287889442125294854280972433264053463781 : ℚ) / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 28707 1728 5905 102 6 4 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g7_r]; norm_num
  have ht6 : baseGraphVSum true (maskToEdges 28707) (maskToEdges 1880) = (13402027052274140755730732631822786603831556791738604203335319916075205890868375011120741647802633606503759651984678876037328816968008360796628923848886726488474358837666903767983508977559614256022913049 : ℚ) / 195312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 28707 1880 5905 10412 6 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g8_r]; norm_num
  have ht7 : baseGraphVSum true (maskToEdges 28707) (maskToEdges 1940) = (13402027052274140755730732631822786603831556791738604203335319916075205890868375011120741647802633606503759651984678876037328816968008360796628923848886726488474358837666903767983508977559614256022913049 : ℚ) / 195312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 28707 1940 5905 10412 6 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (3 : Fin 6) | 4 => (2 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (4 : Fin 6) | 3 => (3 : Fin 6) | 4 => (5 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g8_r]; norm_num
  have ht8 : baseGraphVSum true (maskToEdges 28707) (maskToEdges 2580) = (-37937089159735044992793935361887559344968320345737837130291379922563783480226039055931756767470442027388772521297584044087100572925352841858800822314069028473106837287889442125294854280972433264053463781 : ℚ) / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 28707 2580 5905 102 6 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (5 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (5 : Fin 6) | 4 => (4 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g7_r]; norm_num
  have ht9 : baseGraphVSum true (maskToEdges 28707) (maskToEdges 2776) = (13402027052274140755730732631822786603831556791738604203335319916075205890868375011120741647802633606503759651984678876037328816968008360796628923848886726488474358837666903767983508977559614256022913049 : ℚ) / 195312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 28707 2776 5905 10412 6 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (3 : Fin 6) | 3 => (5 : Fin 6) | 4 => (4 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g8_r]; norm_num
  have ht10 : baseGraphVSum true (maskToEdges 28707) (maskToEdges 2880) = (-37937089159735044992793935361887559344968320345737837130291379922563783480226039055931756767470442027388772521297584044087100572925352841858800822314069028473106837287889442125294854280972433264053463781 : ℚ) / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 28707 2880 5905 102 6 4 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (5 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (5 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (0 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g7_r]; norm_num
  have ht11 : baseGraphVSum true (maskToEdges 28707) (maskToEdges 2956) = (13402027052274140755730732631822786603831556791738604203335319916075205890868375011120741647802633606503759651984678876037328816968008360796628923848886726488474358837666903767983508977559614256022913049 : ℚ) / 195312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 28707 2956 5905 10412 6 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g8_r]; norm_num
  have ht12 : baseGraphVSum true (maskToEdges 28707) (maskToEdges 3096) = (-37937089159735044992793935361887559344968320345737837130291379922563783480226039055931756767470442027388772521297584044087100572925352841858800822314069028473106837287889442125294854280972433264053463781 : ℚ) / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 28707 3096 5905 102 6 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (5 : Fin 6) | 2 => (1 : Fin 6) | 3 => (4 : Fin 6) | 4 => (2 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (4 : Fin 6) | 3 => (5 : Fin 6) | 4 => (3 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g7_r]; norm_num
  have ht13 : baseGraphVSum true (maskToEdges 28707) (maskToEdges 3284) = (13402027052274140755730732631822786603831556791738604203335319916075205890868375011120741647802633606503759651984678876037328816968008360796628923848886726488474358837666903767983508977559614256022913049 : ℚ) / 195312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 28707 3284 5905 10412 6 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (4 : Fin 6) | 4 => (2 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (4 : Fin 6) | 3 => (5 : Fin 6) | 4 => (3 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g8_r]; norm_num
  have ht14 : baseGraphVSum true (maskToEdges 28707) (maskToEdges 3404) = (13402027052274140755730732631822786603831556791738604203335319916075205890868375011120741647802633606503759651984678876037328816968008360796628923848886726488474358837666903767983508977559614256022913049 : ℚ) / 195312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 28707 3404 5905 10412 6 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (4 : Fin 6) | 4 => (3 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (4 : Fin 6) | 4 => (3 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g8_r]; norm_num
  have ht15 : baseGraphVSum true (maskToEdges 28707) (maskToEdges 3456) = (-37937089159735044992793935361887559344968320345737837130291379922563783480226039055931756767470442027388772521297584044087100572925352841858800822314069028473106837287889442125294854280972433264053463781 : ℚ) / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 28707 3456 5905 102 6 4 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (5 : Fin 6) | 4 => (0 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (5 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (0 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g7_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13, ht14, ht15]
  norm_num

private lemma orbitW_4_b :
    baseTermW false (consZero8 (orbWRep 4)) = (43627605353291395956122411312247131789644449167795684990588099461000182369419482258045777160448069896760649051085281761040640789080177330858001313020037926488474358837666903767983508977559614256022913049 : ℚ) / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 4)) =
      (1 / (2 : ℚ) ^ 9) *
      (([0, 204, 340, 408, 1548, 1728, 1880, 1940, 2580, 2776, 2880, 2956, 3096, 3284, 3404, 3456] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 28707) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 4)) 28707 9
      [(2 : Fin 15), (3 : Fin 15), (6 : Fin 15), (7 : Fin 15)]
      [((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((9 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 204, 340, 408, 1548, 1728, 1880, 1940, 2580, 2776, 2880, 2956, 3096, 3284, 3404, 3456]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 28707) (maskToEdges 0) = (56446419473375505411711133856356672625068626778019280116586395613397673980537340823312466211794691047577538450185884646043952761192346300919373702191189126488474358837666903767983508977559614256022913049 : ℚ) / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 28707 0 5905 0 6 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g6_b]; norm_num
  have ht1 : baseGraphVSum false (maskToEdges 28707) (maskToEdges 204) = (13914033753576472112198569724362993375947202325946917580850554790526489100108704108844856162391029721615426283595160907569470482150300106959486258692362775496158119612555634589327836325853204752007637683 : ℚ) / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 28707 204 5905 102 6 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g7_b]; norm_num
  have ht2 : baseGraphVSum false (maskToEdges 28707) (maskToEdges 340) = (13914033753576472112198569724362993375947202325946917580850554790526489100108704108844856162391029721615426283595160907569470482150300106959486258692362775496158119612555634589327836325853204752007637683 : ℚ) / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 28707 340 5905 102 6 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (3 : Fin 6) | 3 => (5 : Fin 6) | 4 => (4 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g7_b]; norm_num
  have ht3 : baseGraphVSum false (maskToEdges 28707) (maskToEdges 408) = (13914033753576472112198569724362993375947202325946917580850554790526489100108704108844856162391029721615426283595160907569470482150300106959486258692362775496158119612555634589327836325853204752007637683 : ℚ) / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 28707 408 5905 102 6 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (4 : Fin 6) | 4 => (2 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (4 : Fin 6) | 3 => (5 : Fin 6) | 4 => (3 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g7_b]; norm_num
  have ht4 : baseGraphVSum false (maskToEdges 28707) (maskToEdges 1548) = (13914033753576472112198569724362993375947202325946917580850554790526489100108704108844856162391029721615426283595160907569470482150300106959486258692362775496158119612555634589327836325853204752007637683 : ℚ) / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 28707 1548 5905 102 6 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (5 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g7_b]; norm_num
  have ht5 : baseGraphVSum false (maskToEdges 28707) (maskToEdges 1728) = (13914033753576472112198569724362993375947202325946917580850554790526489100108704108844856162391029721615426283595160907569470482150300106959486258692362775496158119612555634589327836325853204752007637683 : ℚ) / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 28707 1728 5905 102 6 4 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g7_b]; norm_num
  have ht6 : baseGraphVSum false (maskToEdges 28707) (maskToEdges 1880) = (-1492146217166285541043461693048976218753260633408082996226873100861530500799530993902721464900349782307037249625251202084713321713403737525571828821313 : ℚ) / 488281250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 28707 1880 5905 10412 6 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g8_b]; norm_num
  have ht7 : baseGraphVSum false (maskToEdges 28707) (maskToEdges 1940) = (-1492146217166285541043461693048976218753260633408082996226873100861530500799530993902721464900349782307037249625251202084713321713403737525571828821313 : ℚ) / 488281250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 28707 1940 5905 10412 6 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (3 : Fin 6) | 4 => (2 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (4 : Fin 6) | 3 => (3 : Fin 6) | 4 => (5 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g8_b]; norm_num
  have ht8 : baseGraphVSum false (maskToEdges 28707) (maskToEdges 2580) = (13914033753576472112198569724362993375947202325946917580850554790526489100108704108844856162391029721615426283595160907569470482150300106959486258692362775496158119612555634589327836325853204752007637683 : ℚ) / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 28707 2580 5905 102 6 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (5 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (5 : Fin 6) | 4 => (4 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g7_b]; norm_num
  have ht9 : baseGraphVSum false (maskToEdges 28707) (maskToEdges 2776) = (-1492146217166285541043461693048976218753260633408082996226873100861530500799530993902721464900349782307037249625251202084713321713403737525571828821313 : ℚ) / 488281250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 28707 2776 5905 10412 6 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (3 : Fin 6) | 3 => (5 : Fin 6) | 4 => (4 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g8_b]; norm_num
  have ht10 : baseGraphVSum false (maskToEdges 28707) (maskToEdges 2880) = (13914033753576472112198569724362993375947202325946917580850554790526489100108704108844856162391029721615426283595160907569470482150300106959486258692362775496158119612555634589327836325853204752007637683 : ℚ) / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 28707 2880 5905 102 6 4 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (5 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (5 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (0 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g7_b]; norm_num
  have ht11 : baseGraphVSum false (maskToEdges 28707) (maskToEdges 2956) = (-1492146217166285541043461693048976218753260633408082996226873100861530500799530993902721464900349782307037249625251202084713321713403737525571828821313 : ℚ) / 488281250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 28707 2956 5905 10412 6 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g8_b]; norm_num
  have ht12 : baseGraphVSum false (maskToEdges 28707) (maskToEdges 3096) = (13914033753576472112198569724362993375947202325946917580850554790526489100108704108844856162391029721615426283595160907569470482150300106959486258692362775496158119612555634589327836325853204752007637683 : ℚ) / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 28707 3096 5905 102 6 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (5 : Fin 6) | 2 => (1 : Fin 6) | 3 => (4 : Fin 6) | 4 => (2 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (4 : Fin 6) | 3 => (5 : Fin 6) | 4 => (3 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g7_b]; norm_num
  have ht13 : baseGraphVSum false (maskToEdges 28707) (maskToEdges 3284) = (-1492146217166285541043461693048976218753260633408082996226873100861530500799530993902721464900349782307037249625251202084713321713403737525571828821313 : ℚ) / 488281250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 28707 3284 5905 10412 6 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (4 : Fin 6) | 4 => (2 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (4 : Fin 6) | 3 => (5 : Fin 6) | 4 => (3 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g8_b]; norm_num
  have ht14 : baseGraphVSum false (maskToEdges 28707) (maskToEdges 3404) = (-1492146217166285541043461693048976218753260633408082996226873100861530500799530993902721464900349782307037249625251202084713321713403737525571828821313 : ℚ) / 488281250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 28707 3404 5905 10412 6 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (4 : Fin 6) | 4 => (3 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (5 : Fin 6) | 3 => (4 : Fin 6) | 4 => (3 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g8_b]; norm_num
  have ht15 : baseGraphVSum false (maskToEdges 28707) (maskToEdges 3456) = (13914033753576472112198569724362993375947202325946917580850554790526489100108704108844856162391029721615426283595160907569470482150300106959486258692362775496158119612555634589327836325853204752007637683 : ℚ) / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 28707 3456 5905 102 6 4 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (5 : Fin 6) | 4 => (0 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (5 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (0 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g7_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13, ht14, ht15]
  norm_num

private lemma orbitW_5_r :
    baseTermW true (consZero8 (orbWRep 5)) = (357019751778546013905259382106701433910683495698231312297043127219780682528746825562187992298705567729 : ℚ) / 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 5)) =
      (1 / (2 : ℚ) ^ 11) *
      (([0, 204, 1548, 1728] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 4131) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 5)) 4131 11
      [(2 : Fin 15), (6 : Fin 15)]
      [((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((9 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (1 : Fin 8) | 2 => (1 : Fin 8) | 3 => (3 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 204, 1548, 1728]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 4131) (maskToEdges 0) = (188422033166621876823421511960136805266034536292628167159840944307305749761974819799385831754651734517578888251124246393745860034859788787423284513536061 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 4131 0 4131 0 4 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g9_r]; norm_num
  have ht1 : baseGraphVSum true (maskToEdges 4131) (maskToEdges 204) = (-39006027603637558014123211846265506161299279050993968233477439621116537752075151562316077764970206990592962750374748797915286678286596262474428171178687 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 4131 204 4131 204 4 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g10_r]; norm_num
  have ht2 : baseGraphVSum true (maskToEdges 4131) (maskToEdges 1548) = (-39006027603637558014123211846265506161299279050993968233477439621116537752075151562316077764970206990592962750374748797915286678286596262474428171178687 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 4131 1548 4131 204 4 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g10_r]; norm_num
  have ht3 : baseGraphVSum true (maskToEdges 4131) (maskToEdges 1728) = (-39006027603637558014123211846265506161299279050993968233477439621116537752075151562316077764970206990592962750374748797915286678286596262474428171178687 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 4131 1728 4131 204 4 4 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g10_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3]
  norm_num

private lemma orbitW_5_b :
    baseTermW false (consZero8 (orbWRep 5)) = (116489419335219281784175499551497775892371857909138647915044123988773803512298261218777918384382576873907037249625251202084713321713403737525571828821313 : ℚ) / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 5)) =
      (1 / (2 : ℚ) ^ 11) *
      (([0, 204, 1548, 1728] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 4131) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 5)) 4131 11
      [(2 : Fin 15), (6 : Fin 15)]
      [((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((9 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (1 : Fin 8) | 2 => (1 : Fin 8) | 3 => (3 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 204, 1548, 1728]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 4131) (maskToEdges 0) = (84730964109052849603171804381104270454385964451846790838476019748114447428006700366704985307759057949607037249625251202084713321713403737525571828821313 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 4131 0 4131 0 4 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g9_b]; norm_num
  have ht1 : baseGraphVSum false (maskToEdges 4131) (maskToEdges 204) = (105861517420554773936678983901311684793286311524306190255227014135531186947638536173576443588745063081 : ℚ) / 1220703125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 4131 204 4131 204 4 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g10_b]; norm_num
  have ht2 : baseGraphVSum false (maskToEdges 4131) (maskToEdges 1548) = (105861517420554773936678983901311684793286311524306190255227014135531186947638536173576443588745063081 : ℚ) / 1220703125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 4131 1548 4131 204 4 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g10_b]; norm_num
  have ht3 : baseGraphVSum false (maskToEdges 4131) (maskToEdges 1728) = (105861517420554773936678983901311684793286311524306190255227014135531186947638536173576443588745063081 : ℚ) / 1220703125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 4131 1728 4131 204 4 4 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g10_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3]
  norm_num

private lemma orbitW_6_r :
    baseTermW true (consZero8 (orbWRep 6)) = (424981738208038435551666735393144823800525396844020512297043127219780682528746825562187992298705567729 : ℚ) / 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 6)) =
      (1 / (2 : ℚ) ^ 12) *
      (([0, 476, 3612, 4032, 28700, 29120, 32256, 32732] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 35) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 6)) 35 12
      [(2 : Fin 15), (6 : Fin 15), (9 : Fin 15)]
      [((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (3 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 476, 3612, 4032, 28700, 29120, 32256, 32732]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 35) (maskToEdges 0) = (424981738208038435551666735393144823800525396844020512297043127219780682528746825562187992298705567729 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 35 0 35 0 3 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g11_r]; norm_num
  have ht1 : baseGraphVSum true (maskToEdges 35) (maskToEdges 476) = (0 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 35 476 35 476 3 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g12_r]; norm_num
  have ht2 : baseGraphVSum true (maskToEdges 35) (maskToEdges 3612) = (0 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 35 3612 35 476 3 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g12_r]; norm_num
  have ht3 : baseGraphVSum true (maskToEdges 35) (maskToEdges 4032) = (0 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 35 4032 35 476 3 6 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g12_r]; norm_num
  have ht4 : baseGraphVSum true (maskToEdges 35) (maskToEdges 28700) = (-424981738208038435551666735393144823800525396844020512297043127219780682528746825562187992298705567729 : ℚ) / 610351562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 35 28700 137 10774 3 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (4 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g13_r]; norm_num
  have ht5 : baseGraphVSum true (maskToEdges 35) (maskToEdges 29120) = (-424981738208038435551666735393144823800525396844020512297043127219780682528746825562187992298705567729 : ℚ) / 610351562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 35 29120 137 10774 3 6 { toFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (0 : Fin 6) | 2 => (4 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (0 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g13_r]; norm_num
  have ht6 : baseGraphVSum true (maskToEdges 35) (maskToEdges 32256) = (-424981738208038435551666735393144823800525396844020512297043127219780682528746825562187992298705567729 : ℚ) / 610351562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 35 32256 137 10774 3 6 { toFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (4 : Fin 6) | 2 => (0 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g13_r]; norm_num
  have ht7 : baseGraphVSum true (maskToEdges 35) (maskToEdges 32732) = (424981738208038435551666735393144823800525396844020512297043127219780682528746825562187992298705567729 : ℚ) / 610351562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 35 32732 35 32732 3 12 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g14_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  norm_num

private lemma orbitW_6_b :
    baseTermW false (consZero8 (orbWRep 6)) = (223603559046918110986833275060713359434937984000023970765681042406593560842915608520729330766235189243 : ℚ) / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 6)) =
      (1 / (2 : ℚ) ^ 12) *
      (([0, 476, 3612, 4032, 28700, 29120, 32256, 32732] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 35) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 6)) 35 12
      [(2 : Fin 15), (6 : Fin 15), (9 : Fin 15)]
      [((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (3 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 476, 3612, 4032, 28700, 29120, 32256, 32732]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 35) (maskToEdges 0) = (237584552261664321810036951703935054379858934572918570765681042406593560842915608520729330766235189243 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 35 0 35 0 3 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g11_b]; norm_num
  have ht1 : baseGraphVSum false (maskToEdges 35) (maskToEdges 476) = (63207521944057300054543199472497221496672344475709790255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 35 476 35 476 3 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g12_b]; norm_num
  have ht2 : baseGraphVSum false (maskToEdges 35) (maskToEdges 3612) = (63207521944057300054543199472497221496672344475709790255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 35 3612 35 476 3 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g12_b]; norm_num
  have ht3 : baseGraphVSum false (maskToEdges 35) (maskToEdges 4032) = (63207521944057300054543199472497221496672344475709790255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 35 4032 35 476 3 6 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g12_b]; norm_num
  have ht4 : baseGraphVSum false (maskToEdges 35) (maskToEdges 28700) = (-237584552261664321810036951703935054379858934572918570765681042406593560842915608520729330766235189243 : ℚ) / 610351562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 35 28700 137 10774 3 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (4 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g13_b]; norm_num
  have ht5 : baseGraphVSum false (maskToEdges 35) (maskToEdges 29120) = (-237584552261664321810036951703935054379858934572918570765681042406593560842915608520729330766235189243 : ℚ) / 610351562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 35 29120 137 10774 3 6 { toFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (0 : Fin 6) | 2 => (4 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (0 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g13_b]; norm_num
  have ht6 : baseGraphVSum false (maskToEdges 35) (maskToEdges 32256) = (-237584552261664321810036951703935054379858934572918570765681042406593560842915608520729330766235189243 : ℚ) / 610351562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 35 32256 137 10774 3 6 { toFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (4 : Fin 6) | 2 => (0 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g13_b]; norm_num
  have ht7 : baseGraphVSum false (maskToEdges 35) (maskToEdges 32732) = (-101660579402679478517222245131048274600175132281340170765681042406593560842915608520729330766235189243 : ℚ) / 610351562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 35 32732 35 32732 3 12 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g14_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  norm_num

private lemma orbitW_7_r :
    baseTermW true (consZero8 (orbWRep 7)) = (424981738208038435551666735393144823800525396844020512297043127219780682528746825562187992298705567729 : ℚ) / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 7)) =
      (1 / (2 : ℚ) ^ 12) *
      (([0] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 35) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 7)) 35 12
      []
      [((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (4 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((6 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (4 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((9 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (4 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (1 : Fin 8) | 2 => (1 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (2 : Fin 8) | 2 => (2 : Fin 8) | 3 => (2 : Fin 8) | 4 => (2 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 35) (maskToEdges 0) = (424981738208038435551666735393144823800525396844020512297043127219780682528746825562187992298705567729 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 35 0 35 0 3 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g11_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0]
  norm_num

private lemma orbitW_7_b :
    baseTermW false (consZero8 (orbWRep 7)) = (237584552261664321810036951703935054379858934572918570765681042406593560842915608520729330766235189243 : ℚ) / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 7)) =
      (1 / (2 : ℚ) ^ 12) *
      (([0] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 35) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 7)) 35 12
      []
      [((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (4 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((6 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (4 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((9 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (4 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (1 : Fin 8) | 2 => (1 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (2 : Fin 8) | 2 => (2 : Fin 8) | 3 => (2 : Fin 8) | 4 => (2 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 35) (maskToEdges 0) = (237584552261664321810036951703935054379858934572918570765681042406593560842915608520729330766235189243 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 35 0 35 0 3 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g11_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0]
  norm_num

private lemma orbitW_8_r :
    baseTermW true (consZero8 (orbWRep 8)) = (10683547595094443889874438500365051008237880745907036203335319916075205890868375011120741647802633606503759651984678876037328816968008360796628923848886726488474358837666903767983508977559614256022913049 : ℚ) / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 8)) =
      (1 / (2 : ℚ) ^ 8) *
      (([0, 102, 170, 204, 306, 340, 408, 510] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 32257) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 8)) 32257 8
      [(1 : Fin 15), (2 : Fin 15), (3 : Fin 15)]
      [((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((5 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((6 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (1 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 102, 170, 204, 306, 340, 408, 510]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 32257) (maskToEdges 0) = (16469227183786131055823901667091552001200828738678796462980758612209974521675655289844902276593824318002805915134472556853497313898919511423512709270621986896008352187607717837764958779743584681662766160238319351157221375471099125128960981021631813263941 : ℚ) / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 32257 0 6451 0 7 0 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (0 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g2_r]; norm_num
  have ht1 : baseGraphVSum true (maskToEdges 32257) (maskToEdges 102) = (-3442561298897085481537757160813940383284496587426277994736914938513949652594933949670989000707691548863747212572102184447128524040266762721368991190480510466616744191684027749479040817963459976551709492412773117052407125157033041709653660340543937754647 : ℚ) / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 32257 102 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (0 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_r]; norm_num
  have ht2 : baseGraphVSum true (maskToEdges 32257) (maskToEdges 170) = (-3442561298897085481537757160813940383284496587426277994736914938513949652594933949670989000707691548863747212572102184447128524040266762721368991190480510466616744191684027749479040817963459976551709492412773117052407125157033041709653660340543937754647 : ℚ) / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 32257 170 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (0 : Fin 6) | 3 => (2 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (4 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_r]; norm_num
  have ht3 : baseGraphVSum true (maskToEdges 32257) (maskToEdges 204) = (-3442561298897085481537757160813940383284496587426277994736914938513949652594933949670989000707691548863747212572102184447128524040266762721368991190480510466616744191684027749479040817963459976551709492412773117052407125157033041709653660340543937754647 : ℚ) / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 32257 204 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (2 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (2 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_r]; norm_num
  have ht4 : baseGraphVSum true (maskToEdges 32257) (maskToEdges 306) = (-3442561298897085481537757160813940383284496587426277994736914938513949652594933949670989000707691548863747212572102184447128524040266762721368991190480510466616744191684027749479040817963459976551709492412773117052407125157033041709653660340543937754647 : ℚ) / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 32257 306 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (0 : Fin 6) | 3 => (2 : Fin 6) | 4 => (5 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (5 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_r]; norm_num
  have ht5 : baseGraphVSum true (maskToEdges 32257) (maskToEdges 340) = (-3442561298897085481537757160813940383284496587426277994736914938513949652594933949670989000707691548863747212572102184447128524040266762721368991190480510466616744191684027749479040817963459976551709492412773117052407125157033041709653660340543937754647 : ℚ) / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 32257 340 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (2 : Fin 6) | 3 => (0 : Fin 6) | 4 => (5 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (5 : Fin 6) | 2 => (2 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_r]; norm_num
  have ht6 : baseGraphVSum true (maskToEdges 32257) (maskToEdges 408) = (-3442561298897085481537757160813940383284496587426277994736914938513949652594933949670989000707691548863747212572102184447128524040266762721368991190480510466616744191684027749479040817963459976551709492412773117052407125157033041709653660340543937754647 : ℚ) / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 32257 408 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (2 : Fin 6) | 3 => (5 : Fin 6) | 4 => (0 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (5 : Fin 6) | 2 => (2 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_r]; norm_num
  have ht7 : baseGraphVSum true (maskToEdges 32257) (maskToEdges 510) = (8459559647634159389352416697938110701801303084241685986774858985303805750241298412629328386773378417781181221092012100244205357129884409223352807411815766499081856497563210166302689719061020880056656013838319351157221375471099125128960981021631813263941 : ℚ) / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 32257 510 16999 15768 7 8 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (5 : Fin 6) | 2 => (0 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (5 : Fin 6) | 4 => (0 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g4_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  norm_num

private lemma orbitW_8_b :
    baseTermW false (consZero8 (orbWRep 8)) = (10081679997790778742790546441902771737584916669814777160399511886858887239923076588027463044736874921855227698050693631942277492141615795328984246290232159973522429480542101029795739085059765553601227227287226882947592874842966958290346339659456062245353 : ℚ) / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 8)) =
      (1 / (2 : ℚ) ^ 8) *
      (([0, 102, 170, 204, 306, 340, 408, 510] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 32257) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 8)) 32257 8
      [(1 : Fin 15), (2 : Fin 15), (3 : Fin 15)]
      [((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((5 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((6 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (1 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 102, 170, 204, 306, 340, 408, 510]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 32257) (maskToEdges 0) = (8510086944055693521448935706439325914360609314050793606521146701112455961556041001861443774367668924826329456103213658991427579751827236859469848472575972225443369674264283735131820922133163177597408385787226882947592874842966958290346339659456062245353 : ℚ) / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 32257 0 6451 0 7 0 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (0 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g2_b]; norm_num
  have ht1 : baseGraphVSum false (maskToEdges 32257) (maskToEdges 102) = (16243356797888486176744905615772085811476283156209099005647845669893722140516614544172546897148778864195122073116296764975869948611684092330591444061632209491035612429296480708431618093657477754684487927 : ℚ) / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 32257 102 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (0 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_b]; norm_num
  have ht2 : baseGraphVSum false (maskToEdges 32257) (maskToEdges 170) = (16243356797888486176744905615772085811476283156209099005647845669893722140516614544172546897148778864195122073116296764975869948611684092330591444061632209491035612429296480708431618093657477754684487927 : ℚ) / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 32257 170 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (0 : Fin 6) | 3 => (2 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (4 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_b]; norm_num
  have ht3 : baseGraphVSum false (maskToEdges 32257) (maskToEdges 204) = (16243356797888486176744905615772085811476283156209099005647845669893722140516614544172546897148778864195122073116296764975869948611684092330591444061632209491035612429296480708431618093657477754684487927 : ℚ) / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 32257 204 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (2 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (2 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_b]; norm_num
  have ht4 : baseGraphVSum false (maskToEdges 32257) (maskToEdges 306) = (16243356797888486176744905615772085811476283156209099005647845669893722140516614544172546897148778864195122073116296764975869948611684092330591444061632209491035612429296480708431618093657477754684487927 : ℚ) / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 32257 306 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (0 : Fin 6) | 3 => (2 : Fin 6) | 4 => (5 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (5 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_b]; norm_num
  have ht5 : baseGraphVSum false (maskToEdges 32257) (maskToEdges 340) = (16243356797888486176744905615772085811476283156209099005647845669893722140516614544172546897148778864195122073116296764975869948611684092330591444061632209491035612429296480708431618093657477754684487927 : ℚ) / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 32257 340 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (2 : Fin 6) | 3 => (0 : Fin 6) | 4 => (5 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (5 : Fin 6) | 2 => (2 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_b]; norm_num
  have ht6 : baseGraphVSum false (maskToEdges 32257) (maskToEdges 408) = (16243356797888486176744905615772085811476283156209099005647845669893722140516614544172546897148778864195122073116296764975869948611684092330591444061632209491035612429296480708431618093657477754684487927 : ℚ) / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 32257 408 6451 204 7 4 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (2 : Fin 6) | 3 => (5 : Fin 6) | 4 => (0 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (5 : Fin 6) | 2 => (2 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g3_b]; norm_num
  have ht7 : baseGraphVSum false (maskToEdges 32257) (maskToEdges 510) = (1907258972792772258085213807902966073923454131853301310889169670669085233980143447689954176816813600367052696128395545907605435364393898400143777670909022026980121829242029899400686391791881276794353312587226882947592874842966958290346339659456062245353 : ℚ) / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 32257 510 16999 15768 7 8 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (5 : Fin 6) | 2 => (0 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (5 : Fin 6) | 4 => (0 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g4_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  norm_num

private lemma orbitW_9_r :
    baseTermW true (consZero8 (orbWRep 9)) = (357019751778546013905259382106701433910683495698231312297043127219780682528746825562187992298705567729 : ℚ) / 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 9)) =
      (1 / (2 : ℚ) ^ 11) *
      (([0, 102, 170, 204] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 5633) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 9)) 5633 11
      [(1 : Fin 15), (2 : Fin 15)]
      [((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((5 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((6 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (3 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (1 : Fin 8) | 2 => (3 : Fin 8) | 3 => (3 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 102, 170, 204]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 5633) (maskToEdges 0) = (188422033166621876823421511960136805266034536292628167159840944307305749761974819799385831754651734517578888251124246393745860034859788787423284513536061 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 5633 0 4131 0 4 0 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (0 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g9_r]; norm_num
  have ht1 : baseGraphVSum true (maskToEdges 5633) (maskToEdges 102) = (-39006027603637558014123211846265506161299279050993968233477439621116537752075151562316077764970206990592962750374748797915286678286596262474428171178687 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 5633 102 4131 204 4 4 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (0 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g10_r]; norm_num
  have ht2 : baseGraphVSum true (maskToEdges 5633) (maskToEdges 170) = (-39006027603637558014123211846265506161299279050993968233477439621116537752075151562316077764970206990592962750374748797915286678286596262474428171178687 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 5633 170 4131 204 4 4 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (0 : Fin 6) | 3 => (2 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (4 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g10_r]; norm_num
  have ht3 : baseGraphVSum true (maskToEdges 5633) (maskToEdges 204) = (-39006027603637558014123211846265506161299279050993968233477439621116537752075151562316077764970206990592962750374748797915286678286596262474428171178687 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 5633 204 4131 204 4 4 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (2 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (2 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g10_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3]
  norm_num

private lemma orbitW_9_b :
    baseTermW false (consZero8 (orbWRep 9)) = (116489419335219281784175499551497775892371857909138647915044123988773803512298261218777918384382576873907037249625251202084713321713403737525571828821313 : ℚ) / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 9)) =
      (1 / (2 : ℚ) ^ 11) *
      (([0, 102, 170, 204] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 5633) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 9)) 5633 11
      [(1 : Fin 15), (2 : Fin 15)]
      [((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((5 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((6 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (3 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (1 : Fin 8) | 2 => (3 : Fin 8) | 3 => (3 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 102, 170, 204]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 5633) (maskToEdges 0) = (84730964109052849603171804381104270454385964451846790838476019748114447428006700366704985307759057949607037249625251202084713321713403737525571828821313 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 5633 0 4131 0 4 0 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (0 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g9_b]; norm_num
  have ht1 : baseGraphVSum false (maskToEdges 5633) (maskToEdges 102) = (105861517420554773936678983901311684793286311524306190255227014135531186947638536173576443588745063081 : ℚ) / 1220703125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 5633 102 4131 204 4 4 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (0 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g10_b]; norm_num
  have ht2 : baseGraphVSum false (maskToEdges 5633) (maskToEdges 170) = (105861517420554773936678983901311684793286311524306190255227014135531186947638536173576443588745063081 : ℚ) / 1220703125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 5633 170 4131 204 4 4 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (0 : Fin 6) | 3 => (2 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (4 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g10_b]; norm_num
  have ht3 : baseGraphVSum false (maskToEdges 5633) (maskToEdges 204) = (105861517420554773936678983901311684793286311524306190255227014135531186947638536173576443588745063081 : ℚ) / 1220703125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 5633 204 4131 204 4 4 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (2 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (4 : Fin 6) | 2 => (2 : Fin 6) | 3 => (0 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g10_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3]
  norm_num

private lemma orbitW_10_r :
    baseTermW true (consZero8 (orbWRep 10)) = (139554408267216497337211470203749507360246430966020659511711737237441863728343895349185313355856676234564320916791582932638428892762198754158142723726229 : ℚ) / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 10)) =
      (1 / (2 : ℚ) ^ 12) *
      (([0, 102, 408, 510, 15360, 15462, 15768, 15870] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 16897) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 10)) 16897 12
      [(1 : Fin 15), (3 : Fin 15), (10 : Fin 15)]
      [((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((5 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((6 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (3 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (3 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (1 : Fin 8) | 2 => (3 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 102, 408, 510, 15360, 15462, 15768, 15870]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 16897) (maskToEdges 0) = (87153383428624585405525348160918279221932033867552798282007424515463795475469212792966514125986119461664320916791582932638428892762198754158142723726229 : ℚ) / 30517578125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 16897 0 4144 0 3 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (5 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g15_r]; norm_num
  have ht1 : baseGraphVSum true (maskToEdges 16897) (maskToEdges 102) = (-35714615173249863490202185959836217532619340111797874128871216034145083306886091088820647972739081613064320916791582932638428892762198754158142723726229 : ℚ) / 61035156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 16897 102 4144 1728 3 4 { toFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g16_r]; norm_num
  have ht2 : baseGraphVSum true (maskToEdges 16897) (maskToEdges 408) = (-35714615173249863490202185959836217532619340111797874128871216034145083306886091088820647972739081613064320916791582932638428892762198754158142723726229 : ℚ) / 61035156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 16897 408 4144 1728 3 4 { toFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (5 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g16_r]; norm_num
  have ht3 : baseGraphVSum true (maskToEdges 16897) (maskToEdges 510) = (14946656554456536720800329111053559567093921940953317052303111793485727222594530236747714896115562688764320916791582932638428892762198754158142723726229 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 16897 510 4144 4035 3 8 { toFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (5 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g17_r]; norm_num
  have ht4 : baseGraphVSum true (maskToEdges 16897) (maskToEdges 15360) = (-35714615173249863490202185959836217532619340111797874128871216034145083306886091088820647972739081613064320916791582932638428892762198754158142723726229 : ℚ) / 61035156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 16897 15360 4144 1728 3 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (5 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g16_r]; norm_num
  have ht5 : baseGraphVSum true (maskToEdges 16897) (maskToEdges 15462) = (14946656554456536720800329111053559567093921940953317052303111793485727222594530236747714896115562688764320916791582932638428892762198754158142723726229 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 16897 15462 4144 4035 3 8 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (5 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g17_r]; norm_num
  have ht6 : baseGraphVSum true (maskToEdges 16897) (maskToEdges 15768) = (14946656554456536720800329111053559567093921940953317052303111793485727222594530236747714896115562688764320916791582932638428892762198754158142723726229 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 16897 15768 4144 4035 3 8 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (5 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (1 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (4 : Fin 6) | 2 => (5 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g17_r]; norm_num
  have ht7 : baseGraphVSum true (maskToEdges 16897) (maskToEdges 15870) = (99943004196064223831133676189682524327199001309757419511711737237441863728343895349185313355856676234564320916791582932638428892762198754158142723726229 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 16897 15870 16420 16347 3 12 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g18_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  norm_num

private lemma orbitW_10_b :
    baseTermW false (consZero8 (orbWRep 10)) = (147841697064258542924595887264237155823780822517386333713377930613107833620321078283981615870119626554235679083208417067361571107237801245841857276273771 : ℚ) / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 10)) =
      (1 / (2 : ℚ) ^ 12) *
      (([0, 102, 408, 510, 15360, 15462, 15768, 15870] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 16897) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 10)) 16897 12
      [(1 : Fin 15), (3 : Fin 15), (10 : Fin 15)]
      [((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((5 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((6 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (3 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (3 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (1 : Fin 8) | 2 => (3 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 102, 408, 510, 15360, 15462, 15768, 15870]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 16897) (maskToEdges 0) = (45359874665315966066815389258497696414144832415835018330537409409811053198863274023616950487002031932735679083208417067361571107237801245841857276273771 : ℚ) / 30517578125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 16897 0 4144 0 3 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (5 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g15_b]; norm_num
  have ht1 : baseGraphVSum false (maskToEdges 16897) (maskToEdges 102) = (-197406905498502671296589189347096368104568420173558075310395274279866251224737850040506898256968851735679083208417067361571107237801245841857276273771 : ℚ) / 61035156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 16897 102 4144 1728 3 4 { toFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g16_b]; norm_num
  have ht2 : baseGraphVSum false (maskToEdges 16897) (maskToEdges 408) = (-197406905498502671296589189347096368104568420173558075310395274279866251224737850040506898256968851735679083208417067361571107237801245841857276273771 : ℚ) / 61035156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 16897 408 4144 1728 3 4 { toFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (5 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g16_b]; norm_num
  have ht3 : baseGraphVSum false (maskToEdges 16897) (maskToEdges 510) = (35619361000789303322834230466944217630243953639614515151878499514939222335516298702113439974880487776035679083208417067361571107237801245841857276273771 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 16897 510 4144 4035 3 8 { toFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (5 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g17_b]; norm_num
  have ht4 : baseGraphVSum false (maskToEdges 16897) (maskToEdges 15360) = (-197406905498502671296589189347096368104568420173558075310395274279866251224737850040506898256968851735679083208417067361571107237801245841857276273771 : ℚ) / 61035156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 16897 15360 4144 1728 3 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (5 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g16_b]; norm_num
  have ht5 : baseGraphVSum false (maskToEdges 16897) (maskToEdges 15462) = (35619361000789303322834230466944217630243953639614515151878499514939222335516298702113439974880487776035679083208417067361571107237801245841857276273771 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 16897 15462 4144 4035 3 8 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (5 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g17_b]; norm_num
  have ht6 : baseGraphVSum false (maskToEdges 16897) (maskToEdges 15768) = (35619361000789303322834230466944217630243953639614515151878499514939222335516298702113439974880487776035679083208417067361571107237801245841857276273771 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 16897 15768 4144 4035 3 8 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (5 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (1 : Fin 6) | 5 => (2 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (4 : Fin 6) | 2 => (5 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g17_b]; norm_num
  have ht7 : baseGraphVSum false (maskToEdges 16897) (maskToEdges 15870) = (8570253897876327641207061229733451308877864973630397100833096687832984945988591467398151257131475159835679083208417067361571107237801245841857276273771 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 16897 15870 16420 16347 3 12 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g18_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  norm_num

private lemma orbitW_11_r :
    baseTermW true (consZero8 (orbWRep 11)) = (80553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 11)) =
      (1 / (2 : ℚ) ^ 13) *
      (([0, 102, 442, 476, 15366, 15456, 15804, 15834, 19482, 19580, 19872, 19910, 28700, 28794, 29094, 29120] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 513) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 11)) 513 13
      [(1 : Fin 15), (2 : Fin 15), (5 : Fin 15), (6 : Fin 15)]
      [((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (3 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 102, 442, 476, 15366, 15456, 15804, 15834, 19482, 19580, 19872, 19910, 28700, 28794, 29094, 29120]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 513) (maskToEdges 0) = (196572533252813615349203738400461063255137426854218790255227014135531186947638536173576443588745063081 : ℚ) / 38146972656250000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 513 0 36 0 2 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g19_r]; norm_num
  have ht1 : baseGraphVSum true (maskToEdges 513) (maskToEdges 102) = (-80553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 76293945312500000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 513 102 36 579 2 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g20_r]; norm_num
  have ht2 : baseGraphVSum true (maskToEdges 513) (maskToEdges 442) = (0 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 513 442 36 3459 2 6 { toFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g21_r]; norm_num
  have ht3 : baseGraphVSum true (maskToEdges 513) (maskToEdges 476) = (0 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 513 476 36 3459 2 6 { toFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g21_r]; norm_num
  have ht4 : baseGraphVSum true (maskToEdges 513) (maskToEdges 15366) = (0 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 513 15366 36 3459 2 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g21_r]; norm_num
  have ht5 : baseGraphVSum true (maskToEdges 513) (maskToEdges 15456) = (0 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 513 15456 36 3459 2 6 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g21_r]; norm_num
  have ht6 : baseGraphVSum true (maskToEdges 513) (maskToEdges 15804) = (80553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 513 15804 36 15834 2 10 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g22_r]; norm_num
  have ht7 : baseGraphVSum true (maskToEdges 513) (maskToEdges 15834) = (80553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 513 15834 36 15834 2 10 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (2 : Fin 6) | 3 => (1 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (2 : Fin 6) | 3 => (1 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g22_r]; norm_num
  have ht8 : baseGraphVSum true (maskToEdges 513) (maskToEdges 19482) = (-196572533252813615349203738400461063255137426854218790255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 513 19482 40 8533 2 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (4 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g23_r]; norm_num
  have ht9 : baseGraphVSum true (maskToEdges 513) (maskToEdges 19580) = (80553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 305175781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 513 19580 40 9686 2 8 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (4 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g24_r]; norm_num
  have ht10 : baseGraphVSum true (maskToEdges 513) (maskToEdges 19872) = (-196572533252813615349203738400461063255137426854218790255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 513 19872 40 8533 2 6 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g23_r]; norm_num
  have ht11 : baseGraphVSum true (maskToEdges 513) (maskToEdges 19910) = (80553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 305175781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 513 19910 40 9686 2 8 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g24_r]; norm_num
  have ht12 : baseGraphVSum true (maskToEdges 513) (maskToEdges 28700) = (-196572533252813615349203738400461063255137426854218790255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 513 28700 40 8533 2 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (4 : Fin 6) | 2 => (2 : Fin 6) | 3 => (1 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (2 : Fin 6) | 3 => (4 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g23_r]; norm_num
  have ht13 : baseGraphVSum true (maskToEdges 513) (maskToEdges 28794) = (80553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 305175781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 513 28794 40 9686 2 8 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (4 : Fin 6) | 2 => (2 : Fin 6) | 3 => (1 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (2 : Fin 6) | 3 => (4 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g24_r]; norm_num
  have ht14 : baseGraphVSum true (maskToEdges 513) (maskToEdges 29094) = (80553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 305175781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 513 29094 40 9686 2 8 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (4 : Fin 6) | 3 => (0 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g24_r]; norm_num
  have ht15 : baseGraphVSum true (maskToEdges 513) (maskToEdges 29120) = (-196572533252813615349203738400461063255137426854218790255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 513 29120 40 8533 2 6 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (4 : Fin 6) | 3 => (0 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g23_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13, ht14, ht15]
  norm_num

private lemma orbitW_11_b :
    baseTermW false (consZero8 (orbWRep 11)) = (205861517420554773936678983901311684793286311524306190255227014135531186947638536173576443588745063081 : ℚ) / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 11)) =
      (1 / (2 : ℚ) ^ 13) *
      (([0, 102, 442, 476, 15366, 15456, 15804, 15834, 19482, 19580, 19872, 19910, 28700, 28794, 29094, 29120] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 513) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 11)) 513 13
      [(1 : Fin 15), (2 : Fin 15), (5 : Fin 15), (6 : Fin 15)]
      [((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (3 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 102, 442, 476, 15366, 15456, 15804, 15834, 19482, 19580, 19872, 19910, 28700, 28794, 29094, 29120]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 513) (maskToEdges 0) = (127188515158803510877746876115718916441593295048604390255227014135531186947638536173576443588745063081 : ℚ) / 38146972656250000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 513 0 36 0 2 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g19_b]; norm_num
  have ht1 : baseGraphVSum false (maskToEdges 513) (maskToEdges 102) = (-553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 76293945312500000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 513 102 36 579 2 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g20_b]; norm_num
  have ht2 : baseGraphVSum false (maskToEdges 513) (maskToEdges 442) = (356634988691243684705339461072036158241534917621491 : ℚ) / 762939453125000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 513 442 36 3459 2 6 { toFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g21_b]; norm_num
  have ht3 : baseGraphVSum false (maskToEdges 513) (maskToEdges 476) = (356634988691243684705339461072036158241534917621491 : ℚ) / 762939453125000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 513 476 36 3459 2 6 { toFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g21_b]; norm_num
  have ht4 : baseGraphVSum false (maskToEdges 513) (maskToEdges 15366) = (356634988691243684705339461072036158241534917621491 : ℚ) / 762939453125000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 513 15366 36 3459 2 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g21_b]; norm_num
  have ht5 : baseGraphVSum false (maskToEdges 513) (maskToEdges 15456) = (356634988691243684705339461072036158241534917621491 : ℚ) / 762939453125000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 513 15456 36 3459 2 6 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g21_b]; norm_num
  have ht6 : baseGraphVSum false (maskToEdges 513) (maskToEdges 15804) = (63207521944057300054543199472497221496672344475709790255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 513 15804 36 15834 2 10 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g22_b]; norm_num
  have ht7 : baseGraphVSum false (maskToEdges 513) (maskToEdges 15834) = (63207521944057300054543199472497221496672344475709790255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 513 15834 36 15834 2 10 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (2 : Fin 6) | 3 => (1 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (2 : Fin 6) | 3 => (1 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g22_b]; norm_num
  have ht8 : baseGraphVSum false (maskToEdges 513) (maskToEdges 19482) = (-127188515158803510877746876115718916441593295048604390255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 513 19482 40 8533 2 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (4 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g23_b]; norm_num
  have ht9 : baseGraphVSum false (maskToEdges 513) (maskToEdges 19580) = (553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 305175781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 513 19580 40 9686 2 8 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (4 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g24_b]; norm_num
  have ht10 : baseGraphVSum false (maskToEdges 513) (maskToEdges 19872) = (-127188515158803510877746876115718916441593295048604390255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 513 19872 40 8533 2 6 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g23_b]; norm_num
  have ht11 : baseGraphVSum false (maskToEdges 513) (maskToEdges 19910) = (553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 305175781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 513 19910 40 9686 2 8 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g24_b]; norm_num
  have ht12 : baseGraphVSum false (maskToEdges 513) (maskToEdges 28700) = (-127188515158803510877746876115718916441593295048604390255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 513 28700 40 8533 2 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (4 : Fin 6) | 2 => (2 : Fin 6) | 3 => (1 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (2 : Fin 6) | 3 => (4 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g23_b]; norm_num
  have ht13 : baseGraphVSum false (maskToEdges 513) (maskToEdges 28794) = (553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 305175781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 513 28794 40 9686 2 8 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (4 : Fin 6) | 2 => (2 : Fin 6) | 3 => (1 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (2 : Fin 6) | 3 => (4 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g24_b]; norm_num
  have ht14 : baseGraphVSum false (maskToEdges 513) (maskToEdges 29094) = (553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 305175781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 513 29094 40 9686 2 8 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (4 : Fin 6) | 3 => (0 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g24_b]; norm_num
  have ht15 : baseGraphVSum false (maskToEdges 513) (maskToEdges 29120) = (-127188515158803510877746876115718916441593295048604390255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 513 29120 40 8533 2 6 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (4 : Fin 6) | 3 => (0 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g23_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13, ht14, ht15]
  norm_num

private lemma orbitW_12_r :
    baseTermW true (consZero8 (orbWRep 12)) = (312591540038067404526000061757239368310216476281324190255227014135531186947638536173576443588745063081 : ℚ) / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 12)) =
      (1 / (2 : ℚ) ^ 13) *
      (([0, 102] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 513) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 12)) 513 13
      [(1 : Fin 15)]
      [((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (4 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((5 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((6 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (4 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (4 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (1 : Fin 8) | 2 => (7 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (2 : Fin 8) | 2 => (2 : Fin 8) | 3 => (2 : Fin 8) | 4 => (2 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 102]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 513) (maskToEdges 0) = (196572533252813615349203738400461063255137426854218790255227014135531186947638536173576443588745063081 : ℚ) / 38146972656250000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 513 0 36 0 2 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g19_r]; norm_num
  have ht1 : baseGraphVSum true (maskToEdges 513) (maskToEdges 102) = (-80553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 76293945312500000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 513 102 36 579 2 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g20_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1]
  norm_num

private lemma orbitW_12_b :
    baseTermW false (consZero8 (orbWRep 12)) = (253823503850047195583086337187755074683128212670095390255227014135531186947638536173576443588745063081 : ℚ) / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 12)) =
      (1 / (2 : ℚ) ^ 13) *
      (([0, 102] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 513) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 12)) 513 13
      [(1 : Fin 15)]
      [((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (4 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((5 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((6 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (4 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (4 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (1 : Fin 8) | 2 => (7 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (2 : Fin 8) | 2 => (2 : Fin 8) | 3 => (2 : Fin 8) | 4 => (2 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 102]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 513) (maskToEdges 0) = (127188515158803510877746876115718916441593295048604390255227014135531186947638536173576443588745063081 : ℚ) / 38146972656250000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 513 0 36 0 2 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g19_b]; norm_num
  have ht1 : baseGraphVSum false (maskToEdges 513) (maskToEdges 102) = (-553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 76293945312500000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 513 102 36 579 2 4 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (3 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g20_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1]
  norm_num

private lemma orbitW_13_r :
    baseTermW true (consZero8 (orbWRep 13)) = (443365011308756315294660538927963841758465082378509 : ℚ) / 1562500000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 13)) =
      (1 / (2 : ℚ) ^ 14) *
      (([0, 238, 5646, 5856] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 1) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 13)) 1 14
      [(1 : Fin 15), (5 : Fin 15)]
      [((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (4 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((6 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (3 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (4 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((9 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (5 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (4 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (5 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (3 : Fin 8) | 2 => (5 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (1 : Fin 8) | 2 => (5 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 238, 5646, 5856]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 1) (maskToEdges 0) = (443365011308756315294660538927963841758465082378509 : ℚ) / 47683715820312500000000000000000000000000000 := by
    refine evalBaseGraphTerm true 1 0 1 0 1 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g25_r]; norm_num
  have ht1 : baseGraphVSum true (maskToEdges 1) (maskToEdges 238) = (0 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 1 238 1 238 1 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g26_r]; norm_num
  have ht2 : baseGraphVSum true (maskToEdges 1) (maskToEdges 5646) = (-443365011308756315294660538927963841758465082378509 : ℚ) / 190734863281250000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 1 5646 1 5646 1 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g27_r]; norm_num
  have ht3 : baseGraphVSum true (maskToEdges 1) (maskToEdges 5856) = (-443365011308756315294660538927963841758465082378509 : ℚ) / 190734863281250000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 1 5856 1 5646 1 6 { toFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (0 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (0 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g27_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3]
  norm_num

private lemma orbitW_13_b :
    baseTermW false (consZero8 (orbWRep 13)) = (456634988691243684705339461072036158241534917621491 : ℚ) / 1562500000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 13)) =
      (1 / (2 : ℚ) ^ 14) *
      (([0, 238, 5646, 5856] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 1) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 13)) 1 14
      [(1 : Fin 15), (5 : Fin 15)]
      [((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (4 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((6 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (3 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (4 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((9 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (5 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (4 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (5 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (3 : Fin 8) | 2 => (5 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (1 : Fin 8) | 2 => (5 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 238, 5646, 5856]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 1) (maskToEdges 0) = (356634988691243684705339461072036158241534917621491 : ℚ) / 47683715820312500000000000000000000000000000 := by
    refine evalBaseGraphTerm false 1 0 1 0 1 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g25_b]; norm_num
  have ht1 : baseGraphVSum false (maskToEdges 1) (maskToEdges 238) = (1048576 : ℚ) / 1 := by
    refine evalBaseGraphTerm false 1 238 1 238 1 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g26_b]; norm_num
  have ht2 : baseGraphVSum false (maskToEdges 1) (maskToEdges 5646) = (-356634988691243684705339461072036158241534917621491 : ℚ) / 190734863281250000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 1 5646 1 5646 1 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g27_b]; norm_num
  have ht3 : baseGraphVSum false (maskToEdges 1) (maskToEdges 5856) = (-356634988691243684705339461072036158241534917621491 : ℚ) / 190734863281250000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 1 5856 1 5646 1 6 { toFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (0 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (0 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g27_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3]
  norm_num

private lemma orbitW_14_r :
    baseTermW true (consZero8 (orbWRep 14)) = (443365011308756315294660538927963841758465082378509 : ℚ) / 781250000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 14)) =
      (1 / (2 : ℚ) ^ 14) *
      (([0, 510, 32256, 32766] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 1) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 14)) 1 14
      [(1 : Fin 15), (9 : Fin 15)]
      [((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (5 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((5 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((6 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (3 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (5 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (6 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (3 : Fin 8) | 2 => (7 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (6 : Fin 8) | 3 => (0 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 510, 32256, 32766]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 1) (maskToEdges 0) = (443365011308756315294660538927963841758465082378509 : ℚ) / 47683715820312500000000000000000000000000000 := by
    refine evalBaseGraphTerm true 1 0 1 0 1 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g25_r]; norm_num
  have ht1 : baseGraphVSum true (maskToEdges 1) (maskToEdges 510) = (0 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 1 510 1 510 1 8 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g28_r]; norm_num
  have ht2 : baseGraphVSum true (maskToEdges 1) (maskToEdges 32256) = (-443365011308756315294660538927963841758465082378509 : ℚ) / 190734863281250000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 1 32256 8 11104 1 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (4 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g29_r]; norm_num
  have ht3 : baseGraphVSum true (maskToEdges 1) (maskToEdges 32766) = (443365011308756315294660538927963841758465082378509 : ℚ) / 190734863281250000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 1 32766 1 32766 1 14 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g30_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3]
  norm_num

private lemma orbitW_14_b :
    baseTermW false (consZero8 (orbWRep 14)) = (256634988691243684705339461072036158241534917621491 : ℚ) / 781250000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 14)) =
      (1 / (2 : ℚ) ^ 14) *
      (([0, 510, 32256, 32766] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 1) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 14)) 1 14
      [(1 : Fin 15), (9 : Fin 15)]
      [((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (5 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((5 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((6 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (3 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (5 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (6 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (3 : Fin 8) | 2 => (7 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (6 : Fin 8) | 3 => (0 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 510, 32256, 32766]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 1) (maskToEdges 0) = (356634988691243684705339461072036158241534917621491 : ℚ) / 47683715820312500000000000000000000000000000 := by
    refine evalBaseGraphTerm false 1 0 1 0 1 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g25_b]; norm_num
  have ht1 : baseGraphVSum false (maskToEdges 1) (maskToEdges 510) = (1048576 : ℚ) / 1 := by
    refine evalBaseGraphTerm false 1 510 1 510 1 8 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g28_b]; norm_num
  have ht2 : baseGraphVSum false (maskToEdges 1) (maskToEdges 32256) = (-356634988691243684705339461072036158241534917621491 : ℚ) / 190734863281250000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 1 32256 8 11104 1 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (4 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g29_b]; norm_num
  have ht3 : baseGraphVSum false (maskToEdges 1) (maskToEdges 32766) = (-243365011308756315294660538927963841758465082378509 : ℚ) / 190734863281250000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 1 32766 1 32766 1 14 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g30_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3]
  norm_num

private lemma orbitW_15_r :
    baseTermW true (consZero8 (orbWRep 15)) = (1267342350758046918576910877274262201277185597246201401111773305358401963622791670373580549267544535501253217328226292012442938989336120265542974616295575496158119612555634589327836325853204752007637683 : ℚ) / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 15)) =
      (1 / (2 : ℚ) ^ 5) *
      (([0] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 32736) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 15)) 32736 5
      []
      [((0 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((1 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (1 : Fin 8) | 2 => (1 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 32736) (maskToEdges 0) = (1267342350758046918576910877274262201277185597246201401111773305358401963622791670373580549267544535501253217328226292012442938989336120265542974616295575496158119612555634589327836325853204752007637683 : ℚ) / 156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 32736 0 5871 0 10 0 { toFun := fun i => match i.val with | 0 => (5 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (0 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g1_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0]
  norm_num

private lemma orbitW_15_b :
    baseTermW false (consZero8 (orbWRep 15)) = (204644588148371003741570459126429027456009532059594624340288931432355884674373473896249360409918575709450439669133704436063862204847774458281822385547418212703548955937381929279143534314743299966298254238818755039964280303379686404181432685481322779644459637750478859877873598141082904882392690542560441 : ℚ) / 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 15)) =
      (1 / (2 : ℚ) ^ 5) *
      (([0] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 32736) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 15)) 32736 5
      []
      [((0 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((1 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (1 : Fin 8) | 2 => (1 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 32736) (maskToEdges 0) = (204644588148371003741570459126429027456009532059594624340288931432355884674373473896249360409918575709450439669133704436063862204847774458281822385547418212703548955937381929279143534314743299966298254238818755039964280303379686404181432685481322779644459637750478859877873598141082904882392690542560441 : ℚ) / 6250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 32736 0 5871 0 10 0 { toFun := fun i => match i.val with | 0 => (5 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (0 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g1_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0]
  norm_num

private lemma orbitW_16_r :
    baseTermW true (consZero8 (orbWRep 16)) = (37145978513665517015572312364879872525882382108314526054390256524806696559322120147509773149157334512572500052584276952701787502226562380755713997734785926488474358837666903767983508977559614256022913049 : ℚ) / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 16)) =
      (1 / (2 : ℚ) ^ 9) *
      (([0] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 5856) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 16)) 5856 9
      []
      [((0 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (3 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((1 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (3 : Fin 8) | 2 => (3 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (3 : Fin 8) | 2 => (3 : Fin 8) | 3 => (3 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 5856) (maskToEdges 0) = (37145978513665517015572312364879872525882382108314526054390256524806696559322120147509773149157334512572500052584276952701787502226562380755713997734785926488474358837666903767983508977559614256022913049 : ℚ) / 97656250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 5856 0 615 0 6 0 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g5_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0]
  norm_num

private lemma orbitW_16_b :
    baseTermW false (consZero8 (orbWRep 16)) = (23862176213515862079494359930065260796215557944572811446286649491478923525652781729364357494685895325855426283595160907569470482150300106959486258692362775496158119612555634589327836325853204752007637683 : ℚ) / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 16)) =
      (1 / (2 : ℚ) ^ 9) *
      (([0] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 5856) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 16)) 5856 9
      []
      [((0 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (3 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((1 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (3 : Fin 8) | 2 => (3 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (3 : Fin 8) | 2 => (3 : Fin 8) | 3 => (3 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 5856) (maskToEdges 0) = (23862176213515862079494359930065260796215557944572811446286649491478923525652781729364357494685895325855426283595160907569470482150300106959486258692362775496158119612555634589327836325853204752007637683 : ℚ) / 97656250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 5856 0 615 0 6 0 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g5_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0]
  norm_num

private lemma orbitW_17_r :
    baseTermW true (consZero8 (orbWRep 17)) = (357019751778546013905259382106701433910683495698231312297043127219780682528746825562187992298705567729 : ℚ) / 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 17)) =
      (1 / (2 : ℚ) ^ 11) *
      (([0, 3456, 12672, 15360] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 16992) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 17)) 16992 11
      [(7 : Fin 15), (10 : Fin 15)]
      [((0 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (3 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((1 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (3 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (3 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (3 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (3 : Fin 8) | 2 => (3 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 3456, 12672, 15360]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 16992) (maskToEdges 0) = (188422033166621876823421511960136805266034536292628167159840944307305749761974819799385831754651734517578888251124246393745860034859788787423284513536061 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 16992 0 4131 0 4 0 { toFun := fun i => match i.val with | 0 => (5 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (0 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g9_r]; norm_num
  have ht1 : baseGraphVSum true (maskToEdges 16992) (maskToEdges 3456) = (-39006027603637558014123211846265506161299279050993968233477439621116537752075151562316077764970206990592962750374748797915286678286596262474428171178687 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 16992 3456 4131 204 4 4 { toFun := fun i => match i.val with | 0 => (5 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (0 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g10_r]; norm_num
  have ht2 : baseGraphVSum true (maskToEdges 16992) (maskToEdges 12672) = (-39006027603637558014123211846265506161299279050993968233477439621116537752075151562316077764970206990592962750374748797915286678286596262474428171178687 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 16992 12672 4131 204 4 4 { toFun := fun i => match i.val with | 0 => (5 : Fin 6) | 1 => (0 : Fin 6) | 2 => (2 : Fin 6) | 3 => (1 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (3 : Fin 6) | 2 => (2 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (0 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g10_r]; norm_num
  have ht3 : baseGraphVSum true (maskToEdges 16992) (maskToEdges 15360) = (-39006027603637558014123211846265506161299279050993968233477439621116537752075151562316077764970206990592962750374748797915286678286596262474428171178687 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 16992 15360 4131 204 4 4 { toFun := fun i => match i.val with | 0 => (5 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (1 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (3 : Fin 6) | 2 => (1 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (0 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g10_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3]
  norm_num

private lemma orbitW_17_b :
    baseTermW false (consZero8 (orbWRep 17)) = (116489419335219281784175499551497775892371857909138647915044123988773803512298261218777918384382576873907037249625251202084713321713403737525571828821313 : ℚ) / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 17)) =
      (1 / (2 : ℚ) ^ 11) *
      (([0, 3456, 12672, 15360] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 16992) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 17)) 16992 11
      [(7 : Fin 15), (10 : Fin 15)]
      [((0 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (3 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((1 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (3 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (3 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (3 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (3 : Fin 8) | 2 => (3 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 3456, 12672, 15360]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 16992) (maskToEdges 0) = (84730964109052849603171804381104270454385964451846790838476019748114447428006700366704985307759057949607037249625251202084713321713403737525571828821313 : ℚ) / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 16992 0 4131 0 4 0 { toFun := fun i => match i.val with | 0 => (5 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (0 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g9_b]; norm_num
  have ht1 : baseGraphVSum false (maskToEdges 16992) (maskToEdges 3456) = (105861517420554773936678983901311684793286311524306190255227014135531186947638536173576443588745063081 : ℚ) / 1220703125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 16992 3456 4131 204 4 4 { toFun := fun i => match i.val with | 0 => (5 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (0 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g10_b]; norm_num
  have ht2 : baseGraphVSum false (maskToEdges 16992) (maskToEdges 12672) = (105861517420554773936678983901311684793286311524306190255227014135531186947638536173576443588745063081 : ℚ) / 1220703125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 16992 12672 4131 204 4 4 { toFun := fun i => match i.val with | 0 => (5 : Fin 6) | 1 => (0 : Fin 6) | 2 => (2 : Fin 6) | 3 => (1 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (3 : Fin 6) | 2 => (2 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (0 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g10_b]; norm_num
  have ht3 : baseGraphVSum false (maskToEdges 16992) (maskToEdges 15360) = (105861517420554773936678983901311684793286311524306190255227014135531186947638536173576443588745063081 : ℚ) / 1220703125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 16992 15360 4131 204 4 4 { toFun := fun i => match i.val with | 0 => (5 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (1 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (3 : Fin 6) | 2 => (1 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (0 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g10_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3]
  norm_num

private lemma orbitW_18_r :
    baseTermW true (consZero8 (orbWRep 18)) = (424981738208038435551666735393144823800525396844020512297043127219780682528746825562187992298705567729 : ℚ) / 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 18)) =
      (1 / (2 : ℚ) ^ 12) *
      (([0, 3459, 12677, 15366, 16793, 19482, 28700, 32159] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 608) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 18)) 608 12
      [(0 : Fin 15), (1 : Fin 15), (2 : Fin 15)]
      [((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (3 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (1 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 3459, 12677, 15366, 16793, 19482, 28700, 32159]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 608) (maskToEdges 0) = (424981738208038435551666735393144823800525396844020512297043127219780682528746825562187992298705567729 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 608 0 35 0 3 0 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g11_r]; norm_num
  have ht1 : baseGraphVSum true (maskToEdges 608) (maskToEdges 3459) = (0 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 608 3459 35 476 3 6 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g12_r]; norm_num
  have ht2 : baseGraphVSum true (maskToEdges 608) (maskToEdges 12677) = (0 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 608 12677 35 476 3 6 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (0 : Fin 6) | 2 => (2 : Fin 6) | 3 => (1 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (3 : Fin 6) | 2 => (2 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g12_r]; norm_num
  have ht3 : baseGraphVSum true (maskToEdges 608) (maskToEdges 15366) = (0 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 608 15366 35 476 3 6 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (1 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (3 : Fin 6) | 2 => (1 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g12_r]; norm_num
  have ht4 : baseGraphVSum true (maskToEdges 608) (maskToEdges 16793) = (-424981738208038435551666735393144823800525396844020512297043127219780682528746825562187992298705567729 : ℚ) / 610351562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 608 16793 137 10774 3 6 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (4 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g13_r]; norm_num
  have ht5 : baseGraphVSum true (maskToEdges 608) (maskToEdges 19482) = (-424981738208038435551666735393144823800525396844020512297043127219780682528746825562187992298705567729 : ℚ) / 610351562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 608 19482 137 10774 3 6 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g13_r]; norm_num
  have ht6 : baseGraphVSum true (maskToEdges 608) (maskToEdges 28700) = (-424981738208038435551666735393144823800525396844020512297043127219780682528746825562187992298705567729 : ℚ) / 610351562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 608 28700 137 10774 3 6 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (4 : Fin 6) | 3 => (0 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g13_r]; norm_num
  have ht7 : baseGraphVSum true (maskToEdges 608) (maskToEdges 32159) = (424981738208038435551666735393144823800525396844020512297043127219780682528746825562187992298705567729 : ℚ) / 610351562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 608 32159 35 32732 3 12 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g14_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  norm_num

private lemma orbitW_18_b :
    baseTermW false (consZero8 (orbWRep 18)) = (223603559046918110986833275060713359434937984000023970765681042406593560842915608520729330766235189243 : ℚ) / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 18)) =
      (1 / (2 : ℚ) ^ 12) *
      (([0, 3459, 12677, 15366, 16793, 19482, 28700, 32159] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 608) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 18)) 608 12
      [(0 : Fin 15), (1 : Fin 15), (2 : Fin 15)]
      [((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (3 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (1 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 3459, 12677, 15366, 16793, 19482, 28700, 32159]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 608) (maskToEdges 0) = (237584552261664321810036951703935054379858934572918570765681042406593560842915608520729330766235189243 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 608 0 35 0 3 0 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g11_b]; norm_num
  have ht1 : baseGraphVSum false (maskToEdges 608) (maskToEdges 3459) = (63207521944057300054543199472497221496672344475709790255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 608 3459 35 476 3 6 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g12_b]; norm_num
  have ht2 : baseGraphVSum false (maskToEdges 608) (maskToEdges 12677) = (63207521944057300054543199472497221496672344475709790255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 608 12677 35 476 3 6 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (0 : Fin 6) | 2 => (2 : Fin 6) | 3 => (1 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (3 : Fin 6) | 2 => (2 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g12_b]; norm_num
  have ht3 : baseGraphVSum false (maskToEdges 608) (maskToEdges 15366) = (63207521944057300054543199472497221496672344475709790255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 608 15366 35 476 3 6 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (1 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (3 : Fin 6) | 2 => (1 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g12_b]; norm_num
  have ht4 : baseGraphVSum false (maskToEdges 608) (maskToEdges 16793) = (-237584552261664321810036951703935054379858934572918570765681042406593560842915608520729330766235189243 : ℚ) / 610351562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 608 16793 137 10774 3 6 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (4 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g13_b]; norm_num
  have ht5 : baseGraphVSum false (maskToEdges 608) (maskToEdges 19482) = (-237584552261664321810036951703935054379858934572918570765681042406593560842915608520729330766235189243 : ℚ) / 610351562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 608 19482 137 10774 3 6 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g13_b]; norm_num
  have ht6 : baseGraphVSum false (maskToEdges 608) (maskToEdges 28700) = (-237584552261664321810036951703935054379858934572918570765681042406593560842915608520729330766235189243 : ℚ) / 610351562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 608 28700 137 10774 3 6 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (4 : Fin 6) | 3 => (0 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g13_b]; norm_num
  have ht7 : baseGraphVSum false (maskToEdges 608) (maskToEdges 32159) = (-101660579402679478517222245131048274600175132281340170765681042406593560842915608520729330766235189243 : ℚ) / 610351562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 608 32159 35 32732 3 12 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g14_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  norm_num

private lemma orbitW_19_r :
    baseTermW true (consZero8 (orbWRep 19)) = (424981738208038435551666735393144823800525396844020512297043127219780682528746825562187992298705567729 : ℚ) / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 19)) =
      (1 / (2 : ℚ) ^ 12) *
      (([0] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 608) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 19)) 608 12
      []
      [((0 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (7 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((1 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (7 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (4 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (4 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (4 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (7 : Fin 8) | 2 => (7 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (2 : Fin 8) | 2 => (2 : Fin 8) | 3 => (2 : Fin 8) | 4 => (2 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 608) (maskToEdges 0) = (424981738208038435551666735393144823800525396844020512297043127219780682528746825562187992298705567729 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 608 0 35 0 3 0 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g11_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0]
  norm_num

private lemma orbitW_19_b :
    baseTermW false (consZero8 (orbWRep 19)) = (237584552261664321810036951703935054379858934572918570765681042406593560842915608520729330766235189243 : ℚ) / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 19)) =
      (1 / (2 : ℚ) ^ 12) *
      (([0] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 608) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 19)) 608 12
      []
      [((0 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (7 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((1 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (7 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (4 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (4 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (4 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (7 : Fin 8) | 2 => (7 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (2 : Fin 8) | 2 => (2 : Fin 8) | 3 => (2 : Fin 8) | 4 => (2 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 608) (maskToEdges 0) = (237584552261664321810036951703935054379858934572918570765681042406593560842915608520729330766235189243 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 608 0 35 0 3 0 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g11_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0]
  norm_num

private lemma orbitW_20_r :
    baseTermW true (consZero8 (orbWRep 20)) = (80553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 20)) =
      (1 / (2 : ℚ) ^ 13) *
      (([0, 1728, 2883, 3459, 8533, 10133, 10774, 11478, 16793, 18265, 19162, 19482, 24780, 26124, 27535, 27983] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 4128) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 20)) 4128 13
      [(0 : Fin 15), (1 : Fin 15), (2 : Fin 15), (6 : Fin 15)]
      [((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (3 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((9 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (1 : Fin 8) | 3 => (2 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 1728, 2883, 3459, 8533, 10133, 10774, 11478, 16793, 18265, 19162, 19482, 24780, 26124, 27535, 27983]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 4128) (maskToEdges 0) = (196572533252813615349203738400461063255137426854218790255227014135531186947638536173576443588745063081 : ℚ) / 38146972656250000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 4128 0 36 0 2 0 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (0 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (2 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g19_r]; norm_num
  have ht1 : baseGraphVSum true (maskToEdges 4128) (maskToEdges 1728) = (-80553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 76293945312500000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 4128 1728 36 579 2 4 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (0 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (2 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g20_r]; norm_num
  have ht2 : baseGraphVSum true (maskToEdges 4128) (maskToEdges 2883) = (0 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 4128 2883 36 3459 2 6 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (0 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (4 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g21_r]; norm_num
  have ht3 : baseGraphVSum true (maskToEdges 4128) (maskToEdges 3459) = (0 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 4128 3459 36 3459 2 6 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g21_r]; norm_num
  have ht4 : baseGraphVSum true (maskToEdges 4128) (maskToEdges 8533) = (-196572533252813615349203738400461063255137426854218790255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 4128 8533 40 8533 2 6 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (0 : Fin 6) | 2 => (4 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (0 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g23_r]; norm_num
  have ht5 : baseGraphVSum true (maskToEdges 4128) (maskToEdges 10133) = (80553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 305175781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 4128 10133 40 9686 2 8 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (0 : Fin 6) | 2 => (4 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (0 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g24_r]; norm_num
  have ht6 : baseGraphVSum true (maskToEdges 4128) (maskToEdges 10774) = (-196572533252813615349203738400461063255137426854218790255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 4128 10774 40 8533 2 6 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g23_r]; norm_num
  have ht7 : baseGraphVSum true (maskToEdges 4128) (maskToEdges 11478) = (80553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 305175781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 4128 11478 40 9686 2 8 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g24_r]; norm_num
  have ht8 : baseGraphVSum true (maskToEdges 4128) (maskToEdges 16793) = (-196572533252813615349203738400461063255137426854218790255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 4128 16793 40 8533 2 6 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (0 : Fin 6) | 2 => (4 : Fin 6) | 3 => (2 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (4 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g23_r]; norm_num
  have ht9 : baseGraphVSum true (maskToEdges 4128) (maskToEdges 18265) = (80553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 305175781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 4128 18265 40 9686 2 8 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (0 : Fin 6) | 2 => (4 : Fin 6) | 3 => (2 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (4 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g24_r]; norm_num
  have ht10 : baseGraphVSum true (maskToEdges 4128) (maskToEdges 19162) = (80553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 305175781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 4128 19162 40 9686 2 8 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (4 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (0 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g24_r]; norm_num
  have ht11 : baseGraphVSum true (maskToEdges 4128) (maskToEdges 19482) = (-196572533252813615349203738400461063255137426854218790255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 4128 19482 40 8533 2 6 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (4 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (0 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g23_r]; norm_num
  have ht12 : baseGraphVSum true (maskToEdges 4128) (maskToEdges 24780) = (0 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 4128 24780 36 3459 2 6 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (0 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (2 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g21_r]; norm_num
  have ht13 : baseGraphVSum true (maskToEdges 4128) (maskToEdges 26124) = (0 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 4128 26124 36 3459 2 6 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (3 : Fin 6) | 2 => (0 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (1 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g21_r]; norm_num
  have ht14 : baseGraphVSum true (maskToEdges 4128) (maskToEdges 27535) = (80553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 4128 27535 36 15834 2 10 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (0 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (2 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g22_r]; norm_num
  have ht15 : baseGraphVSum true (maskToEdges 4128) (maskToEdges 27983) = (80553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 4128 27983 36 15834 2 10 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (0 : Fin 6) | 2 => (3 : Fin 6) | 3 => (2 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (4 : Fin 6) | 2 => (3 : Fin 6) | 3 => (2 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g22_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13, ht14, ht15]
  norm_num

private lemma orbitW_20_b :
    baseTermW false (consZero8 (orbWRep 20)) = (205861517420554773936678983901311684793286311524306190255227014135531186947638536173576443588745063081 : ℚ) / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 20)) =
      (1 / (2 : ℚ) ^ 13) *
      (([0, 1728, 2883, 3459, 8533, 10133, 10774, 11478, 16793, 18265, 19162, 19482, 24780, 26124, 27535, 27983] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 4128) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 20)) 4128 13
      [(0 : Fin 15), (1 : Fin 15), (2 : Fin 15), (6 : Fin 15)]
      [((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (3 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((9 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (1 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (1 : Fin 8) | 3 => (2 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 1728, 2883, 3459, 8533, 10133, 10774, 11478, 16793, 18265, 19162, 19482, 24780, 26124, 27535, 27983]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 4128) (maskToEdges 0) = (127188515158803510877746876115718916441593295048604390255227014135531186947638536173576443588745063081 : ℚ) / 38146972656250000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 4128 0 36 0 2 0 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (0 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (2 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g19_b]; norm_num
  have ht1 : baseGraphVSum false (maskToEdges 4128) (maskToEdges 1728) = (-553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 76293945312500000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 4128 1728 36 579 2 4 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (0 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (2 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g20_b]; norm_num
  have ht2 : baseGraphVSum false (maskToEdges 4128) (maskToEdges 2883) = (356634988691243684705339461072036158241534917621491 : ℚ) / 762939453125000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 4128 2883 36 3459 2 6 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (0 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (4 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g21_b]; norm_num
  have ht3 : baseGraphVSum false (maskToEdges 4128) (maskToEdges 3459) = (356634988691243684705339461072036158241534917621491 : ℚ) / 762939453125000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 4128 3459 36 3459 2 6 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g21_b]; norm_num
  have ht4 : baseGraphVSum false (maskToEdges 4128) (maskToEdges 8533) = (-127188515158803510877746876115718916441593295048604390255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 4128 8533 40 8533 2 6 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (0 : Fin 6) | 2 => (4 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (0 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g23_b]; norm_num
  have ht5 : baseGraphVSum false (maskToEdges 4128) (maskToEdges 10133) = (553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 305175781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 4128 10133 40 9686 2 8 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (0 : Fin 6) | 2 => (4 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (0 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g24_b]; norm_num
  have ht6 : baseGraphVSum false (maskToEdges 4128) (maskToEdges 10774) = (-127188515158803510877746876115718916441593295048604390255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 4128 10774 40 8533 2 6 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g23_b]; norm_num
  have ht7 : baseGraphVSum false (maskToEdges 4128) (maskToEdges 11478) = (553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 305175781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 4128 11478 40 9686 2 8 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (0 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g24_b]; norm_num
  have ht8 : baseGraphVSum false (maskToEdges 4128) (maskToEdges 16793) = (-127188515158803510877746876115718916441593295048604390255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 4128 16793 40 8533 2 6 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (0 : Fin 6) | 2 => (4 : Fin 6) | 3 => (2 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (4 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g23_b]; norm_num
  have ht9 : baseGraphVSum false (maskToEdges 4128) (maskToEdges 18265) = (553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 305175781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 4128 18265 40 9686 2 8 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (0 : Fin 6) | 2 => (4 : Fin 6) | 3 => (2 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (4 : Fin 6) | 2 => (3 : Fin 6) | 3 => (0 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g24_b]; norm_num
  have ht10 : baseGraphVSum false (maskToEdges 4128) (maskToEdges 19162) = (553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 305175781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 4128 19162 40 9686 2 8 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (4 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (0 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g24_b]; norm_num
  have ht11 : baseGraphVSum false (maskToEdges 4128) (maskToEdges 19482) = (-127188515158803510877746876115718916441593295048604390255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 4128 19482 40 8533 2 6 { toFun := fun i => match i.val with | 0 => (3 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (4 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (2 : Fin 6) | 2 => (1 : Fin 6) | 3 => (0 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g23_b]; norm_num
  have ht12 : baseGraphVSum false (maskToEdges 4128) (maskToEdges 24780) = (356634988691243684705339461072036158241534917621491 : ℚ) / 762939453125000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 4128 24780 36 3459 2 6 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (0 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (2 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g21_b]; norm_num
  have ht13 : baseGraphVSum false (maskToEdges 4128) (maskToEdges 26124) = (356634988691243684705339461072036158241534917621491 : ℚ) / 762939453125000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 4128 26124 36 3459 2 6 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (3 : Fin 6) | 2 => (0 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (1 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g21_b]; norm_num
  have ht14 : baseGraphVSum false (maskToEdges 4128) (maskToEdges 27535) = (63207521944057300054543199472497221496672344475709790255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 4128 27535 36 15834 2 10 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (0 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (2 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g22_b]; norm_num
  have ht15 : baseGraphVSum false (maskToEdges 4128) (maskToEdges 27983) = (63207521944057300054543199472497221496672344475709790255227014135531186947638536173576443588745063081 : ℚ) / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 4128 27983 36 15834 2 10 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (0 : Fin 6) | 2 => (3 : Fin 6) | 3 => (2 : Fin 6) | 4 => (1 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (4 : Fin 6) | 2 => (3 : Fin 6) | 3 => (2 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g22_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13, ht14, ht15]
  norm_num

private lemma orbitW_21_r :
    baseTermW true (consZero8 (orbWRep 21)) = (312591540038067404526000061757239368310216476281324190255227014135531186947638536173576443588745063081 : ℚ) / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 21)) =
      (1 / (2 : ℚ) ^ 13) *
      (([0, 1728] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 4128) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 21)) 4128 13
      [(6 : Fin 15)]
      [((0 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (7 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((1 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (7 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (7 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (7 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (4 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (4 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((9 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (7 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (4 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (2 : Fin 8) | 2 => (2 : Fin 8) | 3 => (6 : Fin 8) | 4 => (2 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 1728]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 4128) (maskToEdges 0) = (196572533252813615349203738400461063255137426854218790255227014135531186947638536173576443588745063081 : ℚ) / 38146972656250000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 4128 0 36 0 2 0 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (0 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (2 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g19_r]; norm_num
  have ht1 : baseGraphVSum true (maskToEdges 4128) (maskToEdges 1728) = (-80553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 76293945312500000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 4128 1728 36 579 2 4 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (0 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (2 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g20_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1]
  norm_num

private lemma orbitW_21_b :
    baseTermW false (consZero8 (orbWRep 21)) = (253823503850047195583086337187755074683128212670095390255227014135531186947638536173576443588745063081 : ℚ) / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 21)) =
      (1 / (2 : ℚ) ^ 13) *
      (([0, 1728] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 4128) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 21)) 4128 13
      [(6 : Fin 15)]
      [((0 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (7 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((1 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (7 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (7 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (7 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (4 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (4 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((9 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (7 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (4 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (2 : Fin 8) | 2 => (2 : Fin 8) | 3 => (6 : Fin 8) | 4 => (2 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 1728]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 4128) (maskToEdges 0) = (127188515158803510877746876115718916441593295048604390255227014135531186947638536173576443588745063081 : ℚ) / 38146972656250000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 4128 0 36 0 2 0 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (0 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (2 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g19_b]; norm_num
  have ht1 : baseGraphVSum false (maskToEdges 4128) (maskToEdges 1728) = (-553526467559826172407415043682758200058377427113390255227014135531186947638536173576443588745063081 : ℚ) / 76293945312500000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 4128 1728 36 579 2 4 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (0 : Fin 6) | 2 => (3 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (2 : Fin 6) | 4 => (0 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g20_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1]
  norm_num

private lemma orbitW_22_r :
    baseTermW true (consZero8 (orbWRep 22)) = (443365011308756315294660538927963841758465082378509 : ℚ) / 1562500000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 22)) =
      (1 / (2 : ℚ) ^ 14) *
      (([0, 1731, 4301, 5646] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 32) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 22)) 32 14
      [(0 : Fin 15), (1 : Fin 15)]
      [((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (4 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((6 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (5 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (7 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (4 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((9 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (5 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (4 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (5 : Fin 8) | 2 => (5 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (5 : Fin 8) | 2 => (5 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (5 : Fin 8) | 2 => (5 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 1731, 4301, 5646]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 32) (maskToEdges 0) = (443365011308756315294660538927963841758465082378509 : ℚ) / 47683715820312500000000000000000000000000000 := by
    refine evalBaseGraphTerm true 32 0 1 0 1 0 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g25_r]; norm_num
  have ht1 : baseGraphVSum true (maskToEdges 32) (maskToEdges 1731) = (0 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 32 1731 1 238 1 6 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g26_r]; norm_num
  have ht2 : baseGraphVSum true (maskToEdges 32) (maskToEdges 4301) = (-443365011308756315294660538927963841758465082378509 : ℚ) / 190734863281250000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 32 4301 1 5646 1 6 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g27_r]; norm_num
  have ht3 : baseGraphVSum true (maskToEdges 32) (maskToEdges 5646) = (-443365011308756315294660538927963841758465082378509 : ℚ) / 190734863281250000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 32 5646 1 5646 1 6 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g27_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3]
  norm_num

private lemma orbitW_22_b :
    baseTermW false (consZero8 (orbWRep 22)) = (456634988691243684705339461072036158241534917621491 : ℚ) / 1562500000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 22)) =
      (1 / (2 : ℚ) ^ 14) *
      (([0, 1731, 4301, 5646] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 32) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 22)) 32 14
      [(0 : Fin 15), (1 : Fin 15)]
      [((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (4 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((6 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (5 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (7 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (4 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((9 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (5 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (4 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (5 : Fin 8) | 2 => (5 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (5 : Fin 8) | 2 => (5 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (5 : Fin 8) | 2 => (5 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 1731, 4301, 5646]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 32) (maskToEdges 0) = (356634988691243684705339461072036158241534917621491 : ℚ) / 47683715820312500000000000000000000000000000 := by
    refine evalBaseGraphTerm false 32 0 1 0 1 0 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g25_b]; norm_num
  have ht1 : baseGraphVSum false (maskToEdges 32) (maskToEdges 1731) = (1048576 : ℚ) / 1 := by
    refine evalBaseGraphTerm false 32 1731 1 238 1 6 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g26_b]; norm_num
  have ht2 : baseGraphVSum false (maskToEdges 32) (maskToEdges 4301) = (-356634988691243684705339461072036158241534917621491 : ℚ) / 190734863281250000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 32 4301 1 5646 1 6 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g27_b]; norm_num
  have ht3 : baseGraphVSum false (maskToEdges 32) (maskToEdges 5646) = (-356634988691243684705339461072036158241534917621491 : ℚ) / 190734863281250000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 32 5646 1 5646 1 6 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g27_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3]
  norm_num

private lemma orbitW_23_r :
    baseTermW true (consZero8 (orbWRep 23)) = (443365011308756315294660538927963841758465082378509 : ℚ) / 781250000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 23)) =
      (1 / (2 : ℚ) ^ 14) *
      (([0, 4035, 28700, 32735] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 32) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 23)) 32 14
      [(0 : Fin 15), (2 : Fin 15)]
      [((1 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (6 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((6 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (5 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (3 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (7 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((9 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (5 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (5 : Fin 8) | 2 => (5 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (5 : Fin 8) | 2 => (5 : Fin 8) | 3 => (6 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (5 : Fin 8) | 2 => (5 : Fin 8) | 3 => (2 : Fin 8) | 4 => (2 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 4035, 28700, 32735]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 32) (maskToEdges 0) = (443365011308756315294660538927963841758465082378509 : ℚ) / 47683715820312500000000000000000000000000000 := by
    refine evalBaseGraphTerm true 32 0 1 0 1 0 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g25_r]; norm_num
  have ht1 : baseGraphVSum true (maskToEdges 32) (maskToEdges 4035) = (0 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 32 4035 1 510 1 8 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g28_r]; norm_num
  have ht2 : baseGraphVSum true (maskToEdges 32) (maskToEdges 28700) = (-443365011308756315294660538927963841758465082378509 : ℚ) / 190734863281250000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 32 28700 8 11104 1 6 { toFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (0 : Fin 6) | 2 => (4 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (0 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g29_r]; norm_num
  have ht3 : baseGraphVSum true (maskToEdges 32) (maskToEdges 32735) = (443365011308756315294660538927963841758465082378509 : ℚ) / 190734863281250000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 32 32735 1 32766 1 14 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g30_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3]
  norm_num

private lemma orbitW_23_b :
    baseTermW false (consZero8 (orbWRep 23)) = (256634988691243684705339461072036158241534917621491 : ℚ) / 781250000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 23)) =
      (1 / (2 : ℚ) ^ 14) *
      (([0, 4035, 28700, 32735] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 32) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 23)) 32 14
      [(0 : Fin 15), (2 : Fin 15)]
      [((1 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (6 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((6 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (5 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (3 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (7 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((9 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (5 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (0 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (5 : Fin 8) | 2 => (5 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (5 : Fin 8) | 2 => (5 : Fin 8) | 3 => (6 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (5 : Fin 8) | 2 => (5 : Fin 8) | 3 => (2 : Fin 8) | 4 => (2 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 4035, 28700, 32735]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 32) (maskToEdges 0) = (356634988691243684705339461072036158241534917621491 : ℚ) / 47683715820312500000000000000000000000000000 := by
    refine evalBaseGraphTerm false 32 0 1 0 1 0 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g25_b]; norm_num
  have ht1 : baseGraphVSum false (maskToEdges 32) (maskToEdges 4035) = (1048576 : ℚ) / 1 := by
    refine evalBaseGraphTerm false 32 4035 1 510 1 8 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g28_b]; norm_num
  have ht2 : baseGraphVSum false (maskToEdges 32) (maskToEdges 28700) = (-356634988691243684705339461072036158241534917621491 : ℚ) / 190734863281250000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 32 28700 8 11104 1 6 { toFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (0 : Fin 6) | 2 => (4 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (0 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (2 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g29_b]; norm_num
  have ht3 : baseGraphVSum false (maskToEdges 32) (maskToEdges 32735) = (-243365011308756315294660538927963841758465082378509 : ℚ) / 190734863281250000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 32 32735 1 32766 1 14 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g30_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3]
  norm_num

private lemma orbitW_24_r :
    baseTermW true (consZero8 (orbWRep 24)) = (443365011308756315294660538927963841758465082378509 : ℚ) / 1562500000000000000000000000000000000000000000000 := by
  have hsum : baseTermW true (consZero8 (orbWRep 24)) =
      (1 / (2 : ℚ) ^ 14) *
      (([0, 4032, 29120, 32256] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 32) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 24)) 32 14
      [(6 : Fin 15), (9 : Fin 15)]
      [((0 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (7 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((1 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (7 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (5 : Fin 8) | 1 => (7 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (7 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (6 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (6 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (7 : Fin 8) | 2 => (7 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (6 : Fin 8) | 2 => (6 : Fin 8) | 3 => (0 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 4032, 29120, 32256]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 32) (maskToEdges 0) = (443365011308756315294660538927963841758465082378509 : ℚ) / 47683715820312500000000000000000000000000000 := by
    refine evalBaseGraphTerm true 32 0 1 0 1 0 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g25_r]; norm_num
  have ht1 : baseGraphVSum true (maskToEdges 32) (maskToEdges 4032) = (0 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 32 4032 1 238 1 6 { toFun := fun i => match i.val with | 0 => (5 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (0 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g26_r]; norm_num
  have ht2 : baseGraphVSum true (maskToEdges 32) (maskToEdges 29120) = (-443365011308756315294660538927963841758465082378509 : ℚ) / 190734863281250000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 32 29120 1 5646 1 6 { toFun := fun i => match i.val with | 0 => (5 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (0 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g27_r]; norm_num
  have ht3 : baseGraphVSum true (maskToEdges 32) (maskToEdges 32256) = (-443365011308756315294660538927963841758465082378509 : ℚ) / 190734863281250000000000000000000000000000000 := by
    refine evalBaseGraphTerm true 32 32256 1 5646 1 6 { toFun := fun i => match i.val with | 0 => (5 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (0 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g27_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3]
  norm_num

private lemma orbitW_24_b :
    baseTermW false (consZero8 (orbWRep 24)) = (456634988691243684705339461072036158241534917621491 : ℚ) / 1562500000000000000000000000000000000000000000000 := by
  have hsum : baseTermW false (consZero8 (orbWRep 24)) =
      (1 / (2 : ℚ) ^ 14) *
      (([0, 4032, 29120, 32256] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 32) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 24)) 32 14
      [(6 : Fin 15), (9 : Fin 15)]
      [((0 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (7 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((1 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (7 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (5 : Fin 8) | 1 => (7 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (1 : Fin 8) | 1 => (7 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (6 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (6 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (2 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (7 : Fin 8) | 2 => (7 : Fin 8) | 3 => (2 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (6 : Fin 8) | 2 => (6 : Fin 8) | 3 => (0 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 4032, 29120, 32256]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 32) (maskToEdges 0) = (356634988691243684705339461072036158241534917621491 : ℚ) / 47683715820312500000000000000000000000000000 := by
    refine evalBaseGraphTerm false 32 0 1 0 1 0 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (0 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g25_b]; norm_num
  have ht1 : baseGraphVSum false (maskToEdges 32) (maskToEdges 4032) = (1048576 : ℚ) / 1 := by
    refine evalBaseGraphTerm false 32 4032 1 238 1 6 { toFun := fun i => match i.val with | 0 => (5 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (0 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g26_b]; norm_num
  have ht2 : baseGraphVSum false (maskToEdges 32) (maskToEdges 29120) = (-356634988691243684705339461072036158241534917621491 : ℚ) / 190734863281250000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 32 29120 1 5646 1 6 { toFun := fun i => match i.val with | 0 => (5 : Fin 6) | 1 => (0 : Fin 6) | 2 => (1 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (1 : Fin 6) | 1 => (2 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (0 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g27_b]; norm_num
  have ht3 : baseGraphVSum false (maskToEdges 32) (maskToEdges 32256) = (-356634988691243684705339461072036158241534917621491 : ℚ) / 190734863281250000000000000000000000000000000 := by
    refine evalBaseGraphTerm false 32 32256 1 5646 1 6 { toFun := fun i => match i.val with | 0 => (5 : Fin 6) | 1 => (1 : Fin 6) | 2 => (0 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (1 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (0 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g27_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3]
  norm_num

private lemma orbitW_25_r :
    baseTermW true (consZero8 (orbWRep 25)) = (256 : ℚ) / 1 := by
  have hsum : baseTermW true (consZero8 (orbWRep 25)) =
      (1 / (2 : ℚ) ^ 15) *
      (([0, 615, 15870, 16281, 16793, 17406, 31847, 32256] : List Nat).map fun sM => baseGraphVSum true (maskToEdges 0) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum true (consZero8 (orbWRep 25)) 0 15
      [(0 : Fin 15), (1 : Fin 15), (9 : Fin 15)]
      [((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (7 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((5 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (6 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((6 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (6 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (6 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (5 : Fin 8) | 2 => (6 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (6 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (1 : Fin 8) | 2 => (6 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 615, 15870, 16281, 16793, 17406, 31847, 32256]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum true (maskToEdges 0) (maskToEdges 0) = (16777216 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 0 0 0 0 0 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g31_r]; norm_num
  have ht1 : baseGraphVSum true (maskToEdges 0) (maskToEdges 615) = (-4194304 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 0 615 0 615 0 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g32_r]; norm_num
  have ht2 : baseGraphVSum true (maskToEdges 0) (maskToEdges 15870) = (1048576 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 0 15870 0 15870 0 12 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g33_r]; norm_num
  have ht3 : baseGraphVSum true (maskToEdges 0) (maskToEdges 16281) = (1048576 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 0 16281 0 6654 0 10 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (5 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (0 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (5 : Fin 6) | 2 => (0 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g34_r]; norm_num
  have ht4 : baseGraphVSum true (maskToEdges 0) (maskToEdges 16793) = (-4194304 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 0 16793 0 615 0 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (4 : Fin 6) | 3 => (5 : Fin 6) | 4 => (2 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (4 : Fin 6) | 3 => (5 : Fin 6) | 4 => (2 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g32_r]; norm_num
  have ht5 : baseGraphVSum true (maskToEdges 0) (maskToEdges 17406) = (1048576 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 0 17406 0 6654 0 10 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (5 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g34_r]; norm_num
  have ht6 : baseGraphVSum true (maskToEdges 0) (maskToEdges 31847) = (1048576 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 0 31847 0 6654 0 10 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (5 : Fin 6) | 2 => (0 : Fin 6) | 3 => (1 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (3 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g34_r]; norm_num
  have ht7 : baseGraphVSum true (maskToEdges 0) (maskToEdges 32256) = (-4194304 : ℚ) / 1 := by
    refine evalBaseGraphTerm true 0 32256 0 615 0 6 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (5 : Fin 6) | 2 => (0 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (5 : Fin 6) | 4 => (0 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g32_r]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  norm_num

private lemma orbitW_25_b :
    baseTermW false (consZero8 (orbWRep 25)) = (256 : ℚ) / 1 := by
  have hsum : baseTermW false (consZero8 (orbWRep 25)) =
      (1 / (2 : ℚ) ^ 15) *
      (([0, 615, 15870, 16281, 16793, 17406, 31847, 32256] : List Nat).map fun sM => baseGraphVSum false (maskToEdges 0) (maskToEdges sM)).sum := by
    refine baseTermW_eq_list_sum false (consZero8 (orbWRep 25)) 0 15
      [(0 : Fin 15), (1 : Fin 15), (9 : Fin 15)]
      [((2 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((3 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (7 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((4 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (3 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((5 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (6 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((6 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (6 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((7 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (1 : Fin 8) | 2 => (6 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((8 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (5 : Fin 8) | 2 => (6 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((10 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (3 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((11 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (0 : Fin 8) | 2 => (7 : Fin 8) | 3 => (0 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((12 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (0 : Fin 8) | 2 => (0 : Fin 8) | 3 => (1 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((13 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (0 : Fin 8) | 1 => (2 : Fin 8) | 2 => (6 : Fin 8) | 3 => (3 : Fin 8) | 4 => (0 : Fin 8) | 5 => (0 : Fin 8) | _ => 0)), ((14 : Fin 15), (fun i : Fin 6 => match i.val with | 0 => (2 : Fin 8) | 1 => (1 : Fin 8) | 2 => (6 : Fin 8) | 3 => (1 : Fin 8) | 4 => (1 : Fin 8) | 5 => (0 : Fin 8) | _ => 0))]
      [0, 615, 15870, 16281, 16793, 17406, 31847, 32256]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hsum]
  have ht0 : baseGraphVSum false (maskToEdges 0) (maskToEdges 0) = (16777216 : ℚ) / 1 := by
    refine evalBaseGraphTerm false 0 0 0 0 0 0 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g31_b]; norm_num
  have ht1 : baseGraphVSum false (maskToEdges 0) (maskToEdges 615) = (-4194304 : ℚ) / 1 := by
    refine evalBaseGraphTerm false 0 615 0 615 0 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g32_b]; norm_num
  have ht2 : baseGraphVSum false (maskToEdges 0) (maskToEdges 15870) = (1048576 : ℚ) / 1 := by
    refine evalBaseGraphTerm false 0 15870 0 15870 0 12 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (3 : Fin 6) | 4 => (4 : Fin 6) | 5 => (5 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g33_b]; norm_num
  have ht3 : baseGraphVSum false (maskToEdges 0) (maskToEdges 16281) = (1048576 : ℚ) / 1 := by
    refine evalBaseGraphTerm false 0 16281 0 6654 0 10 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (5 : Fin 6) | 2 => (3 : Fin 6) | 3 => (4 : Fin 6) | 4 => (0 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (5 : Fin 6) | 2 => (0 : Fin 6) | 3 => (2 : Fin 6) | 4 => (3 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g34_b]; norm_num
  have ht4 : baseGraphVSum false (maskToEdges 0) (maskToEdges 16793) = (-4194304 : ℚ) / 1 := by
    refine evalBaseGraphTerm false 0 16793 0 615 0 6 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (4 : Fin 6) | 3 => (5 : Fin 6) | 4 => (2 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (4 : Fin 6) | 3 => (5 : Fin 6) | 4 => (2 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g32_b]; norm_num
  have ht5 : baseGraphVSum false (maskToEdges 0) (maskToEdges 17406) = (1048576 : ℚ) / 1 := by
    refine evalBaseGraphTerm false 0 17406 0 6654 0 10 { toFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (5 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (0 : Fin 6) | 1 => (1 : Fin 6) | 2 => (2 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g34_b]; norm_num
  have ht6 : baseGraphVSum false (maskToEdges 0) (maskToEdges 31847) = (1048576 : ℚ) / 1 := by
    refine evalBaseGraphTerm false 0 31847 0 6654 0 10 { toFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (5 : Fin 6) | 2 => (0 : Fin 6) | 3 => (1 : Fin 6) | 4 => (3 : Fin 6) | 5 => (4 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (3 : Fin 6) | 2 => (0 : Fin 6) | 3 => (4 : Fin 6) | 4 => (5 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g34_b]; norm_num
  have ht7 : baseGraphVSum false (maskToEdges 0) (maskToEdges 32256) = (-4194304 : ℚ) / 1 := by
    refine evalBaseGraphTerm false 0 32256 0 615 0 6 { toFun := fun i => match i.val with | 0 => (4 : Fin 6) | 1 => (5 : Fin 6) | 2 => (0 : Fin 6) | 3 => (1 : Fin 6) | 4 => (2 : Fin 6) | 5 => (3 : Fin 6) | _ => 0, invFun := fun i => match i.val with | 0 => (2 : Fin 6) | 1 => (3 : Fin 6) | 2 => (4 : Fin 6) | 3 => (5 : Fin 6) | 4 => (0 : Fin 6) | 5 => (1 : Fin 6) | _ => 0, left_inv := by decide, right_inv := by decide } (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rw [g32_b]; norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  norm_num

-- ============================================================================
-- 5. Exact Base Color Density Total (`refined base`)
-- ============================================================================

private lemma sum26_chunks (f : Fin 26 → ℚ) :
    (∑ r : Fin 26, f r) =
    (f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6) +
    (f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13) +
    (f 14 + f 15 + f 16 + f 17 + f 18 + f 19) +
    (f 20 + f 21 + f 22 + f 23 + f 24 + f 25) := by
  have hfr26 : List.finRange 26 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] := by
    decide
  simp only [Fin.sum_univ_def, hfr26, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [add_assoc]

private lemma baseChunk0_r :
    (orbWMult 0 : ℚ) * baseTermW true (consZero8 (orbWRep 0)) +
    (orbWMult 1 : ℚ) * baseTermW true (consZero8 (orbWRep 1)) +
    (orbWMult 2 : ℚ) * baseTermW true (consZero8 (orbWRep 2)) +
    (orbWMult 3 : ℚ) * baseTermW true (consZero8 (orbWRep 3)) +
    (orbWMult 4 : ℚ) * baseTermW true (consZero8 (orbWRep 4)) +
    (orbWMult 5 : ℚ) * baseTermW true (consZero8 (orbWRep 5)) +
    (orbWMult 6 : ℚ) * baseTermW true (consZero8 (orbWRep 6)) =
    (2096310891084760472921328735405183855542077097345608335691389947029438976023792023757117145635445979327497591189460152183085939838459221363305197241686780570150388884742562747628833105652641632432695029153 : ℚ) / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [orbitW_0_r, orbitW_1_r, orbitW_2_r, orbitW_3_r, orbitW_4_r, orbitW_5_r, orbitW_6_r]
  have hm0 : orbWMult 0 = 1 := by decide
  have hm1 : orbWMult 1 = 35 := by decide
  have hm2 : orbWMult 2 = 70 := by decide
  have hm3 : orbWMult 3 = 420 := by decide
  have hm4 : orbWMult 4 = 70 := by decide
  have hm5 : orbWMult 5 = 1260 := by decide
  have hm6 : orbWMult 6 = 420 := by decide
  rw [hm0, hm1, hm2, hm3, hm4, hm5, hm6]
  simp only [Nat.cast_ofNat, Nat.cast_one]
  norm_num

private lemma baseChunk1_r :
    (orbWMult 7 : ℚ) * baseTermW true (consZero8 (orbWRep 7)) +
    (orbWMult 8 : ℚ) * baseTermW true (consZero8 (orbWRep 8)) +
    (orbWMult 9 : ℚ) * baseTermW true (consZero8 (orbWRep 9)) +
    (orbWMult 10 : ℚ) * baseTermW true (consZero8 (orbWRep 10)) +
    (orbWMult 11 : ℚ) * baseTermW true (consZero8 (orbWRep 11)) +
    (orbWMult 12 : ℚ) * baseTermW true (consZero8 (orbWRep 12)) +
    (orbWMult 13 : ℚ) * baseTermW true (consZero8 (orbWRep 13)) =
    (53779699861922676601907753710253170961196857651548501848026015117242235984478202573063337143084216110615747204667040642034749709816383467130361599104843177885419320511863668326375884562842917299792160391343 : ℚ) / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [orbitW_7_r, orbitW_8_r, orbitW_9_r, orbitW_10_r, orbitW_11_r, orbitW_12_r, orbitW_13_r]
  have hm7 : orbWMult 7 = 1680 := by decide
  have hm8 : orbWMult 8 = 35 := by decide
  have hm9 : orbWMult 9 = 840 := by decide
  have hm10 : orbWMult 10 = 630 := by decide
  have hm11 : orbWMult 11 = 1260 := by decide
  have hm12 : orbWMult 12 = 5040 := by decide
  have hm13 : orbWMult 13 = 3360 := by decide
  rw [hm7, hm8, hm9, hm10, hm11, hm12, hm13]
  simp only [Nat.cast_ofNat]
  norm_num

private lemma baseChunk2_r :
    (orbWMult 14 : ℚ) * baseTermW true (consZero8 (orbWRep 14)) +
    (orbWMult 15 : ℚ) * baseTermW true (consZero8 (orbWRep 15)) +
    (orbWMult 16 : ℚ) * baseTermW true (consZero8 (orbWRep 16)) +
    (orbWMult 17 : ℚ) * baseTermW true (consZero8 (orbWRep 17)) +
    (orbWMult 18 : ℚ) * baseTermW true (consZero8 (orbWRep 18)) +
    (orbWMult 19 : ℚ) * baseTermW true (consZero8 (orbWRep 19)) =
    (1019798431073165458568318879416373891657987087937681159154030233745076490797407073423507857059543037435973127362556740005082463811968316283772879477474457348473106837287889442125294854280972433264053463781 : ℚ) / 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [orbitW_14_r, orbitW_15_r, orbitW_16_r, orbitW_17_r, orbitW_18_r, orbitW_19_r]
  have hm14 : orbWMult 14 = 840 := by decide
  have hm15 : orbWMult 15 = 7 := by decide
  have hm16 : orbWMult 16 = 210 := by decide
  have hm17 : orbWMult 17 = 420 := by decide
  have hm18 : orbWMult 18 = 420 := by decide
  have hm19 : orbWMult 19 = 1680 := by decide
  rw [hm14, hm15, hm16, hm17, hm18, hm19]
  simp only [Nat.cast_ofNat]
  norm_num

private lemma baseChunk3_r :
    (orbWMult 20 : ℚ) * baseTermW true (consZero8 (orbWRep 20)) +
    (orbWMult 21 : ℚ) * baseTermW true (consZero8 (orbWRep 21)) +
    (orbWMult 22 : ℚ) * baseTermW true (consZero8 (orbWRep 22)) +
    (orbWMult 23 : ℚ) * baseTermW true (consZero8 (orbWRep 23)) +
    (orbWMult 24 : ℚ) * baseTermW true (consZero8 (orbWRep 24)) +
    (orbWMult 25 : ℚ) * baseTermW true (consZero8 (orbWRep 25)) =
    (60586542563347960263244162401266271115558270203163333666079301890538464777701227778935315946090938974103 : ℚ) / 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [orbitW_20_r, orbitW_21_r, orbitW_22_r, orbitW_23_r, orbitW_24_r, orbitW_25_r]
  have hm20 : orbWMult 20 = 630 := by decide
  have hm21 : orbWMult 21 = 2520 := by decide
  have hm22 : orbWMult 22 = 5040 := by decide
  have hm23 : orbWMult 23 = 1680 := by decide
  have hm24 : orbWMult 24 = 1680 := by decide
  have hm25 : orbWMult 25 = 2520 := by decide
  rw [hm20, hm21, hm22, hm23, hm24, hm25]
  simp only [Nat.cast_ofNat]
  norm_num

private lemma baseChunk0_b :
    (orbWMult 0 : ℚ) * baseTermW false (consZero8 (orbWRep 0)) +
    (orbWMult 1 : ℚ) * baseTermW false (consZero8 (orbWRep 1)) +
    (orbWMult 2 : ℚ) * baseTermW false (consZero8 (orbWRep 2)) +
    (orbWMult 3 : ℚ) * baseTermW false (consZero8 (orbWRep 3)) +
    (orbWMult 4 : ℚ) * baseTermW false (consZero8 (orbWRep 4)) +
    (orbWMult 5 : ℚ) * baseTermW false (consZero8 (orbWRep 5)) +
    (orbWMult 6 : ℚ) * baseTermW false (consZero8 (orbWRep 6)) =
    (887443255575986392402201890568612225525789502051503061585611790002421151096583708828509569700655755072315928320387483975129886722114440930273768776948099608152984347803155304484505346700316969438098938084193337845064242790485659549940454695454646108435636958827298918416146641544266546691310984076206756563380139035643942727410934987729819815830402107603703839142407769789322339779213338508460922251268319458715027091874167487839404132577469208146030493011 : ℚ) / 800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [orbitW_0_b, orbitW_1_b, orbitW_2_b, orbitW_3_b, orbitW_4_b, orbitW_5_b, orbitW_6_b]
  have hm0 : orbWMult 0 = 1 := by decide
  have hm1 : orbWMult 1 = 35 := by decide
  have hm2 : orbWMult 2 = 70 := by decide
  have hm3 : orbWMult 3 = 420 := by decide
  have hm4 : orbWMult 4 = 70 := by decide
  have hm5 : orbWMult 5 = 1260 := by decide
  have hm6 : orbWMult 6 = 420 := by decide
  rw [hm0, hm1, hm2, hm3, hm4, hm5, hm6]
  simp only [Nat.cast_ofNat, Nat.cast_one]
  norm_num

private lemma baseChunk1_b :
    (orbWMult 7 : ℚ) * baseTermW false (consZero8 (orbWRep 7)) +
    (orbWMult 8 : ℚ) * baseTermW false (consZero8 (orbWRep 8)) +
    (orbWMult 9 : ℚ) * baseTermW false (consZero8 (orbWRep 9)) +
    (orbWMult 10 : ℚ) * baseTermW false (consZero8 (orbWRep 10)) +
    (orbWMult 11 : ℚ) * baseTermW false (consZero8 (orbWRep 11)) +
    (orbWMult 12 : ℚ) * baseTermW false (consZero8 (orbWRep 12)) +
    (orbWMult 13 : ℚ) * baseTermW false (consZero8 (orbWRep 13)) =
    (9763352231776318333237345169684310240799025875305562018408995755652791363684431286724389181789992807962317706783206965521107534347383901962517693086130654319814657006363794707208570173595418358875208590591010588180633150123900768708032424377616192435717471 : ℚ) / 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [orbitW_7_b, orbitW_8_b, orbitW_9_b, orbitW_10_b, orbitW_11_b, orbitW_12_b, orbitW_13_b]
  have hm7 : orbWMult 7 = 1680 := by decide
  have hm8 : orbWMult 8 = 35 := by decide
  have hm9 : orbWMult 9 = 840 := by decide
  have hm10 : orbWMult 10 = 630 := by decide
  have hm11 : orbWMult 11 = 1260 := by decide
  have hm12 : orbWMult 12 = 5040 := by decide
  have hm13 : orbWMult 13 = 3360 := by decide
  rw [hm7, hm8, hm9, hm10, hm11, hm12, hm13]
  simp only [Nat.cast_ofNat]
  norm_num

private lemma baseChunk2_b :
    (orbWMult 14 : ℚ) * baseTermW false (consZero8 (orbWRep 14)) +
    (orbWMult 15 : ℚ) * baseTermW false (consZero8 (orbWRep 15)) +
    (orbWMult 16 : ℚ) * baseTermW false (consZero8 (orbWRep 16)) +
    (orbWMult 17 : ℚ) * baseTermW false (consZero8 (orbWRep 17)) +
    (orbWMult 18 : ℚ) * baseTermW false (consZero8 (orbWRep 18)) +
    (orbWMult 19 : ℚ) * baseTermW false (consZero8 (orbWRep 19)) =
    (273581746632967175333191678517569091171777576616658579639255294250327657820840455665379296670468175104613475671777955497311265916535890166862533348484377826905697663166108406559989387253919895091450503433391731285279749962123657804829270028798369259457511217464253352019145115186987580334176748833797923087 : ℚ) / 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [orbitW_14_b, orbitW_15_b, orbitW_16_b, orbitW_17_b, orbitW_18_b, orbitW_19_b]
  have hm14 : orbWMult 14 = 840 := by decide
  have hm15 : orbWMult 15 = 7 := by decide
  have hm16 : orbWMult 16 = 210 := by decide
  have hm17 : orbWMult 17 = 420 := by decide
  have hm18 : orbWMult 18 = 420 := by decide
  have hm19 : orbWMult 19 = 1680 := by decide
  rw [hm14, hm15, hm16, hm17, hm18, hm19]
  simp only [Nat.cast_ofNat]
  norm_num

private lemma baseChunk3_b :
    (orbWMult 20 : ℚ) * baseTermW false (consZero8 (orbWRep 20)) +
    (orbWMult 21 : ℚ) * baseTermW false (consZero8 (orbWRep 21)) +
    (orbWMult 22 : ℚ) * baseTermW false (consZero8 (orbWRep 22)) +
    (orbWMult 23 : ℚ) * baseTermW false (consZero8 (orbWRep 23)) +
    (orbWMult 24 : ℚ) * baseTermW false (consZero8 (orbWRep 24)) +
    (orbWMult 25 : ℚ) * baseTermW false (consZero8 (orbWRep 25)) =
    (54897605201603259543628280732268378793022445200776099906079301890538464777701227778935315946090938974103 : ℚ) / 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [orbitW_20_b, orbitW_21_b, orbitW_22_b, orbitW_23_b, orbitW_24_b, orbitW_25_b]
  have hm20 : orbWMult 20 = 630 := by decide
  have hm21 : orbWMult 21 = 2520 := by decide
  have hm22 : orbWMult 22 = 5040 := by decide
  have hm23 : orbWMult 23 = 1680 := by decide
  have hm24 : orbWMult 24 = 1680 := by decide
  have hm25 : orbWMult 25 = 2520 := by decide
  rw [hm20, hm21, hm22, hm23, hm24, hm25]
  simp only [Nat.cast_ofNat]
  norm_num

private lemma baseColorDensity_true :
    baseColorDensity true = (5241205843936135835022191046448576044358860958488609012269424843707691741067299774388408624947584478237104004667040642034749709816383467130361599104843177885419320511863668326375884562842917299792160391343 : ℚ) / 219902325555200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  unfold baseColorDensity
  rw [sum_w_fix_w0 true, sum_w5_eq_sum_orbits26 true, sum26_chunks]
  rw [baseChunk0_r, baseChunk1_r, baseChunk2_r, baseChunk3_r]
  norm_num

private lemma baseColorDensity_false :
    baseColorDensity false = (9400557867720991037822116639377788929285946651490032581495306590259310073626596624031642649648345673018288913720782092172817964127211562382730979405337872643701637803013106813607890965154163893353984388054164498258436502688540598252470504561694600120552670228684312326492727102292216868028017979411398448911380139035643942727410934987729819815830402107603703839142407769789322339779213338508460922251268319458715027091874167487839404132577469208146030493011 : ℚ) / 439804651110400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  unfold baseColorDensity
  rw [sum_w_fix_w0 false, sum_w5_eq_sum_orbits26 false, sum26_chunks]
  rw [baseChunk0_b, baseChunk1_b, baseChunk2_b, baseChunk3_b]
  norm_num

theorem baseColorDensity_sum :
    baseColorDensity true + baseColorDensity false =
      (19882969555593262707866498732274941018003668568467250606034156277674693555761196172808459899543514629492496923054863376242317383759978496643454177615024228414540278826740443466359660090839998492938305170740164498258436502688540598252470504561694600120552670228684312326492727102292216868028017979411398448911380139035643942727410934987729819815830402107603703839142407769789322339779213338508460922251268319458715027091874167487839404132577469208146030493011 : ℚ) / 439804651110400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [baseColorDensity_true, baseColorDensity_false]
  norm_num

end QuenchCerts
