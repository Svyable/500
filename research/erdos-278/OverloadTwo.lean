/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import OverloadCore

open scoped BigOperators
open Finset
namespace Erdos278.Overload

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

def fiber (f : ι → ρ) (y : ρ) : Finset ι := univ.filter (fun i => f i = y)

def totalLoss (w : ι → ℚ) (f : ι → ρ) : ℚ :=
  ∑ y : ρ, loss w (fiber f y)

omit [DecidableEq ι] in
theorem sum_fiber_card (f : ι → ρ) :
    ∑ y : ρ, (fiber f y).card = Fintype.card ι := by
  classical
  exact (Finset.card_eq_sum_card_fiberwise (s := (univ : Finset ι))
    (t := (univ : Finset ρ)) (f := f) (fun _ _ => mem_univ _)).symm.trans card_univ

omit [DecidableEq ι] in
/-- Two excess items necessarily yield a triple fiber or two distinct pairs. -/
theorem two_excess_shape (f : ι → ρ)
    (hcount : Fintype.card ρ + 2 ≤ Fintype.card ι) :
    (∃ y, 3 ≤ (fiber f y).card) ∨
    (∃ y z, y ≠ z ∧ 2 ≤ (fiber f y).card ∧ 2 ≤ (fiber f z).card) := by
  classical
  by_cases h : ∃ y, 3 ≤ (fiber f y).card
  · exact Or.inl h
  · right
    have hc (y : ρ) : (fiber f y).card ≤ 2 := by
      exact Nat.le_of_lt_succ (lt_of_not_ge (fun hh => h ⟨y, hh⟩))
    by_contra hh
    have hl : ∃ y : ρ, 2 ≤ (fiber f y).card := by
      by_contra! h'
      have hsum : ∑ y : ρ, (fiber f y).card ≤ ∑ _y : ρ, 1 :=
        sum_le_sum (fun y _ => by have hh' := h' y; omega)
      rw [sum_fiber_card] at hsum
      simp at hsum
      omega
    obtain ⟨y,hy⟩ := hl
    have hothers (z : ρ) (hzy : z ≠ y) : (fiber f z).card ≤ 1 := by
      by_contra! hz
      exact hh ⟨y,z,hzy.symm,hy,by omega⟩
    have hsum : ∑ z : ρ, (fiber f z).card ≤ ∑ z : ρ, (1 + if z = y then 1 else 0) := by
      apply sum_le_sum
      intro z _
      by_cases hzy : z = y
      · simp [hzy, hc]
      · simp [hzy, hothers z hzy]
    rw [sum_fiber_card] at hsum
    simp [Finset.sum_add_distrib] at hsum
    omega

/-- Taking a subfamily of a fiber only decreases loss. -/
theorem fiber_lower (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (f : ι → ρ) (y : ρ) {s : Finset ι} (hs : s ⊆ fiber f y) :
    loss w s ≤ totalLoss w f :=
  (loss_mono w hw hs).trans
    (Finset.single_le_sum (fun z _ => loss_nonneg w hw (fiber f z)) (mem_univ y))

theorem two_fibers_lower (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (f : ι → ρ) (y z : ρ) (hyz : y ≠ z)
    {s t : Finset ι} (hs : s ⊆ fiber f y) (ht : t ⊆ fiber f z) :
    loss w s + loss w t ≤ totalLoss w f := by
  have h := add_le_add (loss_mono w hw hs) (loss_mono w hw ht)
  apply h.trans
  unfold totalLoss
  have hh := sum_le_sum_of_subset_of_nonneg
    (show ({y,z} : Finset ρ) ⊆ univ by exact subset_univ _)
    (fun a _ _ => loss_nonneg w hw (fiber f a))
  simpa [hyz] using hh

omit [Fintype ρ] [DecidableEq ι] in
theorem fiber_disjoint (f : ι → ρ) {y z : ρ} (hyz : y ≠ z) :
    Disjoint (fiber f y) (fiber f z) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  exact hyz (hi'.symm.trans hj')

variable {n : ℕ}

/-- First four weights, using only the lower bound on alphabet size. -/
def low (hn : 4 ≤ n) (w : Fin n → ℚ) (i : Fin 4) : ℚ :=
  w ⟨i.val, by omega⟩

theorem orderEmb_index_le {k : ℕ} (e : Fin k ↪o Fin n) (i : Fin k) :
    i.val ≤ (e i).val := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h := e.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      have hv : (e i.castSucc).val < (e i.succ).val := h
      simp only [Fin.val_castSucc,Fin.val_succ] at ih ⊢
      omega

theorem pair_perm_bound (x : Fin 4 → ℚ) (hx : Monotone x)
    (i j k l : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    x 0*x 3+x 1*x 2 ≤ x i*x j+x k*x l := by
  have h := outside_in (hx (show (0:Fin 4) ≤ 1 by decide))
    (hx (show (1:Fin 4) ≤ 2 by decide)) (hx (show (2:Fin 4) ≤ 3 by decide))
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    try contradiction
  all_goals
    first
    | exact h.1.trans_eq (by ac_rfl)
    | exact h.2.trans_eq (by ac_rfl)
    | exact le_of_eq (by ac_rfl)

theorem triple_lower (hn : 4 ≤ n) (w : Fin n → ℚ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hm : Monotone w) (s : Finset (Fin n)) (hs : s.card = 3) :
    triple (low hn w 0) (low hn w 1) (low hn w 2) ≤ loss w s := by
  classical
  let e := s.orderEmbOfFin hs
  have hset : s = {e 0,e 1,e 2} := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := (s.orderIsoOfFin hs).surjective ⟨x,hx⟩
      have hj' : e j = x := congrArg Subtype.val hj
      rw [← hj']
      fin_cases j <;> simp
    · intro hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> exact s.orderEmbOfFin_mem hs _
  have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
  have h02 : e 0 ≠ e 2 := e.injective.ne (by decide)
  have h12 : e 1 ≠ e 2 := e.injective.ne (by decide)
  have hb (i : Fin 3) :
      w ⟨i.val,by omega⟩ ≤ w (e i) := hm (orderEmb_index_le e i)
  rw [hset,loss_triple w h01 h02 h12]
  exact triple_mono (hw _).1 (hw _).1 (hw _).1 (hb 0) (hb 1) (hb 2)
    (hw _).2 (hw _).2

theorem pairs_lower (hn : 4 ≤ n) (w : Fin n → ℚ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hm : Monotone w) (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    low hn w 0 * low hn w 3 + low hn w 1 * low hn w 2 ≤
      w a*w b+w c*w d := by
  classical
  let s : Finset (Fin n) := {a,b,c,d}
  have hs : s.card = 4 := by simp [s,hab,hac,had,hbc,hbd,hcd]
  let e := s.orderEmbOfFin hs
  let e' := s.orderIsoOfFin hs
  let i := e'.symm ⟨a,by simp [s]⟩
  let j := e'.symm ⟨b,by simp [s]⟩
  let k := e'.symm ⟨c,by simp [s]⟩
  let l := e'.symm ⟨d,by simp [s]⟩
  have hi : e i = a := congrArg Subtype.val (e'.apply_symm_apply ⟨a,by simp [s]⟩)
  have hj : e j = b := congrArg Subtype.val (e'.apply_symm_apply ⟨b,by simp [s]⟩)
  have hk : e k = c := congrArg Subtype.val (e'.apply_symm_apply ⟨c,by simp [s]⟩)
  have hl : e l = d := congrArg Subtype.val (e'.apply_symm_apply ⟨d,by simp [s]⟩)
  have hij : i ≠ j := by intro h; apply hab; rw [← hi, ← hj,h]
  have hik : i ≠ k := by intro h; apply hac; rw [← hi, ← hk,h]
  have hil : i ≠ l := by intro h; apply had; rw [← hi, ← hl,h]
  have hjk : j ≠ k := by intro h; apply hbc; rw [← hj, ← hk,h]
  have hjl : j ≠ l := by intro h; apply hbd; rw [← hj, ← hl,h]
  have hkl : k ≠ l := by intro h; apply hcd; rw [← hk, ← hl,h]
  have he (i : Fin 4) : low hn w i ≤ w (e i) := hm (orderEmb_index_le e i)
  calc
    _ ≤ w (e 0)*w (e 3)+w (e 1)*w (e 2) :=
      add_le_add
        (mul_le_mul (he 0) (he 3) (hw _).1 (hw _).1)
        (mul_le_mul (he 1) (he 2) (hw _).1 (hw _).1)
    _ ≤ w a*w b+w c*w d := by
      simpa only [Function.comp_apply,hi,hj,hk,hl] using
        pair_perm_bound (w ∘ e) (hm.comp e.monotone) i j k l hij hik hil hjk hjl hkl

/-- Lower half of the two-excess exact formula; no surjectivity premise. -/
theorem two_excess_lower {p : ℕ} (hp : 2 ≤ p) (w : Fin (p+2) → ℚ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hm : Monotone w)
    (f : Fin (p+2) → Fin p) :
    min (triple (low (by omega) w 0) (low (by omega) w 1) (low (by omega) w 2))
      (low (by omega) w 0 * low (by omega) w 3 +
       low (by omega) w 1 * low (by omega) w 2) ≤ totalLoss w f := by
  classical
  rcases two_excess_shape f (by simp) with ⟨y,hy⟩ | ⟨y,z,hyz,hy,hz⟩
  · obtain ⟨s,hs,hs3⟩ := exists_subset_card_eq hy
    exact (min_le_left _ _).trans ((triple_lower (by omega) w hw hm s hs3).trans
      (fiber_lower w hw f y hs))
  · obtain ⟨a,b,ha,hb,hab⟩ := one_lt_card_iff.mp hy
    obtain ⟨c,d,hc,hd,hcd⟩ := one_lt_card_iff.mp hz
    have hdis := disjoint_left.mp (fiber_disjoint f hyz)
    have hac : a ≠ c := fun h => hdis ha (by simpa [h] using hc)
    have had : a ≠ d := fun h => hdis ha (by simpa [h] using hd)
    have hbc : b ≠ c := fun h => hdis hb (by simpa [h] using hc)
    have hbd : b ≠ d := fun h => hdis hb (by simpa [h] using hd)
    have hsub1 : ({a,b} : Finset (Fin (p+2))) ⊆ fiber f y := insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩
    have hsub2 : ({c,d} : Finset (Fin (p+2))) ⊆ fiber f z := insert_subset_iff.mpr ⟨hc,singleton_subset_iff.mpr hd⟩
    have hh := two_fibers_lower w hw f y z hyz hsub1 hsub2
    rw [loss_pair w hab,loss_pair w hcd] at hh
    exact (min_le_right _ _).trans
      ((pairs_lower (by omega) w hw hm a b c d hab hac had hbc hbd hcd).trans hh)

#print axioms two_excess_shape
#print axioms two_excess_lower
#print axioms pairs_lower
#print axioms triple_lower
end Erdos278.Overload
