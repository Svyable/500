module

public import Base
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# The forced annulus of a hypothetical 40-word trifferent code

The two external length-nine enumeration facts are explicit premises.
The ten-coordinate deductions, including shortening and all double
counts, concern actual finite sets of words.
-/
set_option autoImplicit false
namespace Annulus399
open Finset
open scoped Classical

abbrev W := Contact399.W

noncomputable def fiber {n : ℕ} (C : Finset (W n)) (i : Fin n) (a : Fin 3) :=
  C.filter (fun w => w i = a)

noncomputable def kept {n : ℕ} (C : Finset (W n)) (i : Fin n) (a : Fin 3) :=
  C.filter (fun w => w i ≠ a)

noncomputable def cell {n : ℕ} (C : Finset (W n)) (i : Fin n) (a : Fin 3) : ℤ :=
  (fiber C i a).card

noncomputable def joint {n : ℕ} (C : Finset (W n)) (i j : Fin n) (a b : Fin 3) : ℤ :=
  cell (fiber C i a) j b

def trim (i : Fin 10) (w : W 10) : W 9 := fun j => w (i.succAbove j)

noncomputable def shortened (C : Finset (W 10)) (i : Fin 10) (a : Fin 3) :=
  (kept C i a).image (trim i)

theorem trim_trifferent {C : Finset (W 10)} (h : Contact399.Trifferent C)
    (i : Fin 10) (a : Fin 3) : Contact399.Trifferent (shortened C i a) := by
  intro x hx y hy z hz xy xz yz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  have hu' := mem_filter.mp hu
  have hv' := mem_filter.mp hv
  have hw' := mem_filter.mp hw
  obtain ⟨j,hj⟩ := h u hu'.1 v hv'.1 w hw'.1
    (fun e => xy (congrArg (trim i) e))
    (fun e => xz (congrArg (trim i) e))
    (fun e => yz (congrArg (trim i) e))
  have hji : j ≠ i := by
    intro e
    subst j
    exact Contact399.three _ _ _ a hu'.2 hv'.2 hw'.2 hj
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hji
  exact ⟨k,by simpa only [trim,hk] using hj⟩

/-- At size at least three, a two-symbol shortening cannot merge words. -/
theorem trim_injective {C : Finset (W 10)} (h : Contact399.Trifferent C)
    (i : Fin 10) (a : Fin 3) (hs : 3 ≤ (kept C i a).card) :
    Set.InjOn (trim i) (↑(kept C i a) : Set (W 10)) := by
  intro u hu v hv huv
  by_contra hne
  have hu0 : u ∈ kept C i a := hu
  have hv0 : v ∈ kept C i a := hv
  have hv1 : v ∈ (kept C i a).erase u := mem_erase.mpr ⟨hne.symm,hv0⟩
  have hpos : 0 < (((kept C i a).erase u).erase v).card := by
    rw [card_erase_of_mem hv1,card_erase_of_mem hu0]
    omega
  obtain ⟨w,hw⟩ := card_pos.mp hpos
  obtain ⟨hwv,hwu,hwm⟩ := by
    have h' := mem_erase.mp hw
    exact ⟨h'.1,(mem_erase.mp h'.2).1,(mem_erase.mp h'.2).2⟩
  have hu' := mem_filter.mp hu0
  have hv' := mem_filter.mp hv0
  have hw' := mem_filter.mp hwm
  obtain ⟨j,hj⟩ := h u hu'.1 v hv'.1 w hw'.1 hne hwu.symm hwv.symm
  have hji : j ≠ i := by
    intro e
    subst j
    exact Contact399.three _ _ _ a hu'.2 hv'.2 hw'.2 hj
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hji
  exact hj.1 (by simpa only [trim,hk] using congrFun huv k)

theorem shortened_card {C : Finset (W 10)} (h : Contact399.Trifferent C)
    (i : Fin 10) (a : Fin 3) (hs : 3 ≤ (kept C i a).card) :
    (shortened C i a).card = (kept C i a).card :=
  card_image_of_injOn (trim_injective h i a hs)

theorem shortened_cell {C : Finset (W 10)} (h : Contact399.Trifferent C)
    (i : Fin 10) (a : Fin 3) (hs : 3 ≤ (kept C i a).card)
    (j : Fin 9) (b : Fin 3) :
    cell (shortened C i a) j b = cell (kept C i a) (i.succAbove j) b := by
  have he : fiber (shortened C i a) j b =
      (fiber (kept C i a) (i.succAbove j) b).image (trim i) := by
    ext v
    constructor
    · intro hv
      obtain ⟨hv1,hv2⟩ := mem_filter.mp hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv1
      exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,hv2⟩,rfl⟩
    · intro hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      obtain ⟨hw1,hw2⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨mem_image.mpr ⟨w,hw1,rfl⟩,hw2⟩
  unfold cell
  rw [he,card_image_of_injOn]
  intro u hu v hv e
  exact trim_injective h i a hs (mem_filter.mp hu).1 (mem_filter.mp hv).1 e

/-- Kurz's two finite facts, separated from the new structural argument. -/
structure NineFacts : Prop where
  bound : ∀ D : Finset (W 9), Contact399.Trifferent D → D.card ≤ 27
  balanced : ∀ D : Finset (W 9), Contact399.Trifferent D → D.card = 27 →
    ∀ j : Fin 9, ∀ b : Fin 3, cell D j b = 9

structure ShortData (C : Finset (W 10)) : Prop where
  bound : ∀ i a, (kept C i a).card ≤ 27
  balanced : ∀ i a, (kept C i a).card = 27 →
    ∀ j : Fin 10, j ≠ i → ∀ b : Fin 3, cell (kept C i a) j b = 9

theorem short_data {C : Finset (W 10)} (facts : NineFacts)
    (h : Contact399.Trifferent C) : ShortData C := by
  constructor
  · intro i a
    by_cases hs : 3 ≤ (kept C i a).card
    · rw [← shortened_card h i a hs]
      exact facts.bound _ (trim_trifferent h i a)
    · omega
  · intro i a hs j hj b
    have hs3 : 3 ≤ (kept C i a).card := by omega
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
    rw [← shortened_cell h i a hs3 k b]
    exact facts.balanced _ (trim_trifferent h i a) (by rw [shortened_card h i a hs3,hs]) k b

theorem cell_total {n : ℕ} (C : Finset (W n)) (i : Fin n) :
    (∑ a : Fin 3, cell C i a) = C.card := by
  simpa only [cell,fiber,sum_const,nsmul_eq_mul,mul_one] using
    (sum_fiberwise C (fun w : W n => w i) (fun _ => (1:ℤ)))

theorem kept_split {n : ℕ} (C : Finset (W n)) (i : Fin n) (a : Fin 3) :
    cell C i a + ((kept C i a).card : ℤ) = C.card := by
  exact_mod_cast (Finset.card_filter_add_card_filter_not (s := C) (fun w => w i = a))

theorem joint_comm {n : ℕ} (C : Finset (W n)) (i j : Fin n) (a b : Fin 3) :
    joint C i j a b = joint C j i b a := by
  unfold joint cell fiber
  rw [filter_filter,filter_filter]
  congr 2
  funext w
  exact propext and_comm

theorem joint_total {n : ℕ} (C : Finset (W n)) (i j : Fin n) (b : Fin 3) :
    (∑ a : Fin 3, joint C i j a b) = cell C j b := by
  simp_rw [joint_comm C i j]
  exact cell_total (fiber C j b) i

theorem joint_split {n : ℕ} (C : Finset (W n)) (i j : Fin n) (a b : Fin 3) :
    joint C i j a b + cell (kept C i a) j b = cell C j b := by
  have he : (kept (fiber C j b) i a) = fiber (kept C i a) j b := by
    ext w
    simp only [kept,fiber,mem_filter]
    tauto
  rw [joint_comm C i j]
  have hs := kept_split (fiber C j b) i a
  rw [he] at hs
  exact hs

structure Profile (C : Finset (W 10)) (H : W 10) : Prop where
  card : C.card = 40
  heavy : ∀ i, cell C i (H i) = 14
  light : ∀ i a, a ≠ H i → cell C i a = 13
  hh : ∀ i j, i ≠ j → joint C i j (H i) (H j) = 4
  lh : ∀ i j, i ≠ j → ∀ a, a ≠ H i → joint C i j a (H j) = 5

theorem profile_from_short_data {C : Finset (W 10)} (hc : C.card = 40)
    (sd : ShortData C) : ∃ H : W 10, Profile C H := by
  classical
  have ge (i : Fin 10) (a : Fin 3) : 13 ≤ cell C i a := by
    have h := kept_split C i a
    have hb : ((kept C i a).card : ℤ) ≤ 27 := by exact_mod_cast sd.bound i a
    rw [hc] at h
    omega
  have select (i : Fin 10) : ∃ a : Fin 3, cell C i a = 14 ∧
      ∀ b : Fin 3, b ≠ a → cell C i b = 13 := by
    have h := cell_total C i
    rw [Fin.sum_univ_three,hc] at h
    have h0 := ge i 0
    have h1 := ge i 1
    have h2 := ge i 2
    by_cases e0 : cell C i 0 = 14
    · refine ⟨0,e0,?_⟩
      intro b hb
      fin_cases b <;> simp_all <;> omega
    by_cases e1 : cell C i 1 = 14
    · refine ⟨1,e1,?_⟩
      intro b hb
      fin_cases b <;> simp_all <;> omega
    · refine ⟨2,by omega,?_⟩
      intro b hb
      fin_cases b <;> simp_all <;> omega
  let H : W 10 := fun i => Classical.choose (select i)
  have hh (i : Fin 10) : cell C i (H i) = 14 := (Classical.choose_spec (select i)).1
  have hl (i : Fin 10) (a : Fin 3) (ha : a ≠ H i) : cell C i a = 13 :=
    (Classical.choose_spec (select i)).2 a ha
  have lh (i j : Fin 10) (hij : i ≠ j) (a : Fin 3) (ha : a ≠ H i) :
      joint C i j a (H j) = 5 := by
    have h := kept_split C i a
    rw [hl i a ha,hc] at h
    have hs : (kept C i a).card = 27 := by omega
    have h' := joint_split C i j a (H j)
    rw [sd.balanced i a hs j hij.symm (H j),hh j] at h'
    omega
  refine ⟨H,⟨hc,hh,hl,?_,lh⟩⟩
  intro i j hij
  have h := joint_total C i j (H j)
  rw [hh j] at h
  have e : (∑ a ∈ (univ : Finset (Fin 3)).erase (H i), joint C i j a (H j)) = 10 := by
    rw [sum_congr rfl (fun a ha => lh i j hij a (mem_erase.mp ha).1),
      sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    norm_num
  have hs := sum_erase_add (univ : Finset (Fin 3)) (fun a => joint C i j a (H j)) (mem_univ (H i))
  rw [e,h] at hs
  omega

/-- Agreement count restricted to any coordinate set. -/
def hits {n : ℕ} (J : Finset (Fin n)) (H w : W n) : ℤ :=
  ∑ j ∈ J, if w j = H j then 1 else 0

theorem sum_hits {n : ℕ} (C : Finset (W n)) (J : Finset (Fin n)) (H : W n) :
    (∑ w ∈ C, hits J H w) = ∑ j ∈ J, cell C j (H j) := by
  unfold hits
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_boole]
  rfl

theorem joint_indicator {n : ℕ} (C : Finset (W n)) (i j : Fin n) (a b : Fin 3) :
    (∑ w ∈ C, (if w i = a then (1:ℤ) else 0) * (if w j = b then 1 else 0)) =
      joint C i j a b := by
  calc
    _ = ∑ w ∈ C, if w i = a ∧ w j = b then (1:ℤ) else 0 := by
      apply sum_congr rfl
      intro w _
      by_cases hi : w i = a <;> by_cases hj : w j = b <;> simp [hi,hj]
    _ = _ := by rw [sum_boole]; simp only [joint,cell,fiber,filter_filter]

theorem sum_square_hits {n : ℕ} (C : Finset (W n)) (J : Finset (Fin n)) (H : W n) :
    (∑ w ∈ C, hits J H w ^ 2) =
      ∑ j ∈ J, ∑ k ∈ J, joint C j k (H j) (H k) := by
  unfold hits
  simp only [pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  exact joint_indicator C j k (H j) (H k)

theorem joint_diag {n : ℕ} (C : Finset (W n)) (i : Fin n) (a : Fin 3) :
    joint C i i a a = cell C i a := by
  simp [joint,cell,fiber,filter_filter]

theorem split_hit (H w : W 10) (i : Fin 10) :
    hits univ H w = hits (univ.erase i) H w + (if w i = H i then 1 else 0) := by
  unfold hits
  exact (sum_erase_add univ _ (mem_univ i)).symm

theorem full_hit_rigidity {C : Finset (W 10)} {H : W 10} (p : Profile C H) :
    ∀ w ∈ C, hits univ H w = 3 ∨ hits univ H w = 4 := by
  have h1 : (∑ w ∈ C, hits univ H w) = 140 := by
    rw [sum_hits]
    norm_num [p.heavy,sum_const,nsmul_eq_mul]
  have hrow (i : Fin 10) : (∑ j : Fin 10, joint C i j (H i) (H j)) = 50 := by
    have he : (∑ j ∈ (univ : Finset (Fin 10)).erase i, joint C i j (H i) (H j)) = 36 := by
      rw [sum_congr rfl (fun j hj => p.hh i j (mem_erase.mp hj).1.symm),
        sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      norm_num
    have hh := sum_erase_add (univ : Finset (Fin 10)) (fun j => joint C i j (H i) (H j)) (mem_univ i)
    rw [he,joint_diag,p.heavy] at hh
    omega
  have h2 : (∑ w ∈ C, hits univ H w ^ 2) = 500 := by
    rw [sum_square_hits]
    norm_num [hrow,sum_const,nsmul_eq_mul]
  let f : W 10 → ℤ := fun w => (hits univ H w-3)*(hits univ H w-4)
  have f0 (w : W 10) : 0 ≤ f w := by
    unfold f
    by_cases h : hits univ H w ≤ 3
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have fsum : (∑ w ∈ C, f w) = 0 := by
    have he (w : W 10) : f w = hits univ H w ^ 2 - 7*hits univ H w + 12 := by unfold f; ring
    rw [sum_congr rfl (fun w _ => he w),sum_add_distrib,sum_sub_distrib,← mul_sum,
      h1,h2,sum_const,nsmul_eq_mul,p.card]
    norm_num
  intro w hw
  have h := single_le_sum (fun v _ => f0 v) hw
  rw [fsum] at h
  have hf : f w = 0 := le_antisymm h (f0 w)
  unfold f at hf
  rcases mul_eq_zero.mp hf with h | h <;> omega

/-- Exact two-level count: the upper level is total mass minus lower
level times cardinality. The lower level follows by complementation. -/
theorem two_levels {α : Type*} (S : Finset α) (f : α → ℤ) (a : ℤ)
    (h : ∀ x ∈ S, f x = a ∨ f x = a+1) :
    (∑ x ∈ S, f x) = a*S.card + ((S.filter (fun x => f x = a+1)).card : ℤ) := by
  have he (x : α) (hx : x ∈ S) :
      f x = a + (if f x = a+1 then 1 else 0) := by
    rcases h x hx with he | he
    · rw [ite_eq_right (by omega)]
      omega
    · rw [ite_eq_left he]
      omega
  rw [sum_congr rfl he,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole]
  ring

theorem two_levels_lower {α : Type*} (S : Finset α) (f : α → ℤ) (a : ℤ)
    (h : ∀ x ∈ S, f x = a ∨ f x = a+1) :
    ((S.filter (fun x => f x = a)).card : ℤ) +
      ((S.filter (fun x => f x = a+1)).card : ℤ) = S.card := by
  have he : S.filter (fun x => f x ≠ a) = S.filter (fun x => f x = a+1) := by
    ext x
    simp only [mem_filter]
    exact ⟨fun ⟨hx,hn⟩ => ⟨hx,(h x hx).resolve_left hn⟩,
      fun ⟨hx,hv⟩ => ⟨hx,by omega⟩⟩
  exact_mod_cast (by simpa only [he] using
    (Finset.card_filter_add_card_filter_not (s := S) (fun x => f x = a)))

theorem other_symbol : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide

theorem exhaust_symbols : ∀ a b c : Fin 3, a ≠ b → c ≠ a → c ≠ b →
    ∀ x : Fin 3, x ≠ a ↔ x = b ∨ x = c := by decide

/-- The actual retained 27-word set has exact agreement histogram
6/15/6 at levels 2/3/4, and no other levels. -/
theorem annulus_histogram {C : Finset (W 10)} {H : W 10} (p : Profile C H)
    (i : Fin 10) (a : Fin 3) (ha : a ≠ H i) :
    let S := kept C i a
    let J := (univ : Finset (Fin 10)).erase i
    S.card = 27 ∧
    (∀ w ∈ S, hits J H w = 2 ∨ hits J H w = 3 ∨ hits J H w = 4) ∧
    (S.filter (fun w => hits J H w = 2)).card = 6 ∧
    (S.filter (fun w => hits J H w = 3)).card = 15 ∧
    (S.filter (fun w => hits J H w = 4)).card = 6 := by
  classical
  dsimp only
  obtain ⟨b,hba,hbH⟩ := other_symbol a (H i) ha
  let J := (univ : Finset (Fin 10)).erase i
  let E := fiber C i (H i)
  let L := fiber C i b
  let f := hits J H
  have hpart : kept C i a = E ∪ L := by
    ext w
    simp only [kept,E,L,fiber,mem_filter,mem_union]
    have he := exhaust_symbols a (H i) b ha hba hbH (w i)
    tauto
  have hdisj : Disjoint E L := by
    rw [disjoint_left]
    intro w hw hw'
    exact hbH ((mem_filter.mp hw').2.symm.trans (mem_filter.mp hw).2)
  have hcE : E.card = 14 := by exact_mod_cast p.heavy i
  have hcL : L.card = 13 := by exact_mod_cast p.light i b hbH
  have eLevels (w : W 10) (hw : w ∈ E) : f w = 2 ∨ f w = 3 := by
    have hh := split_hit H w i
    have e := (mem_filter.mp hw).2
    rw [ite_eq_left e] at hh
    have hr := full_hit_rigidity p w (mem_filter.mp hw).1
    dsimp [f,J]
    omega
  have lLevels (w : W 10) (hw : w ∈ L) : f w = 3 ∨ f w = 4 := by
    have hh := split_hit H w i
    have e : w i ≠ H i := by rw [(mem_filter.mp hw).2]; exact hbH
    rw [ite_eq_right e] at hh
    have hr := full_hit_rigidity p w (mem_filter.mp hw).1
    dsimp [f,J]
    omega
  have eSum : (∑ w ∈ E, f w) = 36 := by
    dsimp only [f]
    rw [sum_hits]
    have he (j : Fin 10) (hj : j ∈ J) : cell E j (H j) = 4 :=
      p.hh i j (mem_erase.mp hj).1.symm
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
    norm_num [J,card_erase_of_mem]
  have lSum : (∑ w ∈ L, f w) = 45 := by
    dsimp only [f]
    rw [sum_hits]
    have he (j : Fin 10) (hj : j ∈ J) : cell L j (H j) = 5 :=
      p.lh i j (mem_erase.mp hj).1.symm b hbH
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
    norm_num [J,card_erase_of_mem]
  have eUp := two_levels E f 2 eLevels
  have eLo := two_levels_lower E f 2 eLevels
  have lUp := two_levels L f 3 lLevels
  have lLo := two_levels_lower L f 3 lLevels
  rw [eSum,hcE] at eUp
  rw [hcE] at eLo
  rw [lSum,hcL] at lUp
  rw [hcL] at lLo
  have e4 : E.filter (fun w => f w = 4) = ∅ := by
    rw [filter_eq_empty_iff]
    intro w hw hv
    have := eLevels w hw
    omega
  have l2 : L.filter (fun w => f w = 2) = ∅ := by
    rw [filter_eq_empty_iff]
    intro w hw hv
    have := lLevels w hw
    omega
  have splitCard (k : ℤ) :
      ((kept C i a).filter (fun w => f w = k)).card =
        (E.filter (fun w => f w = k)).card + (L.filter (fun w => f w = k)).card := by
    rw [hpart,filter_union,card_union_of_disjoint]
    exact hdisj.mono (filter_subset _ _) (filter_subset _ _)
  have k2 := splitCard 2
  have k3 := splitCard 3
  have k4 := splitCard 4
  rw [l2,card_empty] at k2
  rw [e4,card_empty] at k4
  have cardS : (kept C i a).card = 27 := by rw [hpart,card_union_of_disjoint hdisj,hcE,hcL]
  refine ⟨cardS,?_,?_,?_,?_⟩
  · intro w hw
    rw [hpart,mem_union] at hw
    rcases hw with hw|hw
    · rcases eLevels w hw with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (lLevels w hw)
  · change ((kept C i a).filter (fun w => f w = 2)).card = 6
    omega
  · change ((kept C i a).filter (fun w => f w = 3)).card = 15
    omega
  · change ((kept C i a).filter (fun w => f w = 4)).card = 6
    omega

/-- Squared agreement deviation for any light shortening is exactly 12,
in contrast to 54 for a balanced strength-two array of the same size. -/
theorem annulus_variance {C : Finset (W 10)} {H : W 10} (p : Profile C H)
    (i : Fin 10) (a : Fin 3) (ha : a ≠ H i) :
    let S := kept C i a
    let J := (univ : Finset (Fin 10)).erase i
    (∑ w ∈ S, (hits J H w-3)^2) = 12 := by
  dsimp only
  obtain ⟨_,hvals,h2,_,h4⟩ := annulus_histogram p i a ha
  have he (w : W 10) (hw : w ∈ kept C i a) :
      (hits (univ.erase i) H w-3)^2 =
        (if hits (univ.erase i) H w = 2 then 1 else 0) +
        (if hits (univ.erase i) H w = 4 then 1 else 0) := by
    rcases hvals w hw with h|h|h <;> norm_num [h]
  rw [sum_congr rfl he,sum_add_distrib,sum_boole,sum_boole,h2,h4]
  norm_num

/-- Exact ordered heavy-pair deficit from a strength-two orthogonal array.
The 72 ordered off-diagonal cells have total 174, not 216. -/
theorem annulus_pair_debt {C : Finset (W 10)} {H : W 10}
    (p : Profile C H) (sd : ShortData C) (i : Fin 10) (a : Fin 3) (ha : a ≠ H i) :
    let S := kept C i a
    let J := (univ : Finset (Fin 10)).erase i
    (∑ j ∈ J, ∑ k ∈ J.erase j, (3-joint S j k (H j) (H k))) = 42 := by
  dsimp only
  let S := kept C i a
  let J := (univ : Finset (Fin 10)).erase i
  have hs : S.card = 27 := (annulus_histogram p i a ha).1
  have hJ : J.card = 9 := by simp [J,card_erase_of_mem]
  have ones (j : Fin 10) (hj : j ∈ J) : cell S j (H j) = 9 :=
    sd.balanced i a hs j (mem_erase.mp hj).1 (H j)
  have h1 : (∑ w ∈ S, hits J H w) = 81 := by
    rw [sum_hits,sum_congr rfl ones,sum_const,nsmul_eq_mul,hJ]
    norm_num
  have hv := annulus_variance p i a ha
  change (∑ w ∈ S, (hits J H w-3)^2) = 12 at hv
  have exp (w : W 10) : (hits J H w-3)^2 = hits J H w^2-6*hits J H w+9 := by ring
  rw [sum_congr rfl (fun w _ => exp w),sum_add_distrib,sum_sub_distrib,← mul_sum,
    h1,sum_const,nsmul_eq_mul,hs] at hv
  have h2 : (∑ w ∈ S, hits J H w ^ 2) = 255 := by omega
  rw [sum_square_hits] at h2
  have row (j : Fin 10) (hj : j ∈ J) :
      (∑ k ∈ J.erase j, joint S j k (H j) (H k)) + 9 =
        ∑ k ∈ J, joint S j k (H j) (H k) := by
    rw [← ones j hj,← joint_diag S j (H j)]
    exact sum_erase_add J _ hj
  have all := sum_congr rfl row
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,hJ,h2] at all
  have hc (j : Fin 10) (hj : j ∈ J) : (∑ _k ∈ J.erase j, (3:ℤ)) = 24 := by
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem hj,hJ]
    norm_num
  change (∑ j ∈ J, ∑ k ∈ J.erase j, (3-joint S j k (H j) (H k))) = 42
  simp_rw [sum_sub_distrib]
  rw [sum_sub_distrib,sum_congr rfl hc,sum_const,nsmul_eq_mul,hJ]
  omega

theorem at_least_fourteen_deficient_ordered_pairs {C : Finset (W 10)} {H : W 10}
    (p : Profile C H) (sd : ShortData C) (i : Fin 10) (a : Fin 3) (ha : a ≠ H i) :
    let S := kept C i a
    let J := (univ : Finset (Fin 10)).erase i
    14 ≤ ∑ j ∈ J, ((J.erase j).filter (fun k => joint S j k (H j) (H k) < 3)).card := by
  dsimp only
  let S := kept C i a
  let J := (univ : Finset (Fin 10)).erase i
  have h := annulus_pair_debt p sd i a ha
  change (∑ j ∈ J, ∑ k ∈ J.erase j, (3-joint S j k (H j) (H k))) = 42 at h
  have le (j k : Fin 10) :
      3-joint S j k (H j) (H k) ≤
        if joint S j k (H j) (H k) < 3 then (3:ℤ) else 0 := by
    have hn : 0 ≤ joint S j k (H j) (H k) := by unfold joint cell; positivity
    split_ifs <;> omega
  have Hle := sum_le_sum (s := J) fun j _ =>
    sum_le_sum (s := J.erase j) fun k _ => le j k
  rw [h] at Hle
  simp_rw [← sum_filter,sum_const,nsmul_eq_mul,← Nat.cast_sum,← sum_mul] at Hle
  change 14 ≤ ∑ j ∈ J, ((J.erase j).filter (fun k => joint S j k (H j) (H k) < 3)).card
  exact_mod_cast (show (14:ℤ) ≤ ↑(∑ j ∈ J, ((J.erase j).filter
    (fun k => joint S j k (H j) (H k) < 3)).card) by omega)

/-- Every 27-word shortening of a 40-word code has a nonuniform pair
table. The hypotheses are precisely the two known length-nine results,
not the desired length-ten bound or a new classification assumption. -/
theorem forty_forces_nonorthogonal (facts : NineFacts) {C : Finset (W 10)}
    (h : Contact399.Trifferent C) (hc : C.card = 40) :
    ∃ H : W 10, ∀ i : Fin 10, ∀ a : Fin 3, a ≠ H i →
      (kept C i a).card = 27 ∧
      ∃ j k : Fin 10, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
        joint (kept C i a) j k (H j) (H k) < 3 := by
  have sd := short_data facts h
  obtain ⟨H,p⟩ := profile_from_short_data hc sd
  refine ⟨H,?_⟩
  intro i a ha
  refine ⟨(annulus_histogram p i a ha).1,?_⟩
  by_contra! hn
  have hd := annulus_pair_debt p sd i a ha
  have hle : (∑ j ∈ (univ : Finset (Fin 10)).erase i,
      ∑ k ∈ ((univ : Finset (Fin 10)).erase i).erase j,
        (3-joint (kept C i a) j k (H j) (H k))) ≤ 0 := by
    apply sum_nonpos
    intro j hj
    apply sum_nonpos
    intro k hk
    exact sub_nonpos.mpr (hn j k (mem_erase.mp hj).1
      (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1.symm)
  omega

end Annulus399

#print axioms Annulus399.trim_trifferent
#print axioms Annulus399.trim_injective
#print axioms Annulus399.shortened_card
#print axioms Annulus399.shortened_cell
#print axioms Annulus399.short_data
#print axioms Annulus399.profile_from_short_data
#print axioms Annulus399.sum_hits
#print axioms Annulus399.sum_square_hits
#print axioms Annulus399.full_hit_rigidity
#print axioms Annulus399.annulus_histogram
#print axioms Annulus399.annulus_variance
#print axioms Annulus399.annulus_pair_debt
#print axioms Annulus399.at_least_fourteen_deficient_ordered_pairs
#print axioms Annulus399.forty_forces_nonorthogonal
