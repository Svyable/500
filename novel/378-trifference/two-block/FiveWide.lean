/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Rectangular
import Mathlib.Tactic.IntervalCases

/-! The five-color wide strip: a uniform exact family, with a two-wallet
certificate and a generic one-word-to-fan construction. -/
namespace Trifference.ThreeBlock
open Finset
open scoped Classical
set_option maxHeartbeats 2000000

variable {W A B : Type*} {s : Finset W} {a : W → A} {b : W → B}
variable {c : W → Fin 5}

private def trim (i j x : Fin 5) : Fin 3 :=
  ⟨(x.val - (if i.val < x.val then 1 else 0) -
      (if j.val < x.val then 1 else 0)) % 3, by omega⟩

private theorem trim_inj : ∀ i j x y : Fin 5, i ≠ j →
    i ≠ x → j ≠ x → i ≠ y → j ≠ y →
    trim i j x = trim i j y → x = y := by decide +kernel

/-- A double cell spends two globally private inks and leaves a ternary code. -/
theorem doubled_five [Fintype A] [Fintype B]
    (h : Separates s a b c) (f : Faithful s a b c)
    (ha : 2 ≤ Fintype.card A) (hb : 2 ≤ Fintype.card B)
    {i j : W} (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j)
    (ea : a i = a j) (eb : b i = b j) :
    s.card ≤ Fintype.card A + Fintype.card B + 2 := by
  let t := (s.erase i).erase j
  have size : t.card + 2 = s.card := by
    have u := card_erase_add_one hi
    have v := card_erase_add_one (mem_erase.mpr ⟨ne.symm,hj⟩ : j ∈ s.erase i)
    unfold t; omega
  have sub (x : W) (hx : x ∈ t) : x ∈ s :=
    (mem_erase.mp (mem_erase.mp hx).2).2
  have ij : c i ≠ c j := fun e => ne (f i hi j hj ea eb e)
  have avoid (x : W) (hx : x ∈ t) : c i ≠ c x ∧ c j ≠ c x := by
    obtain ⟨xj,hx'⟩ := mem_erase.mp hx
    rcases h i hi j hj x (sub x hx) ne (mem_erase.mp hx').1.symm xj.symm with p|p|p
    · exact False.elim (p.1 ea)
    · exact False.elim (p.1 eb)
    exact p.2
  let d := fun x => trim (c i) (c j) (c x)
  have inject (x : W) (hx : x ∈ t) (y : W) (hy : y ∈ t) (e : d x=d y) :
      c x=c y := trim_inj _ _ _ _ ij (avoid x hx).1 (avoid x hx).2
        (avoid y hy).1 (avoid y hy).2 e
  have sep : Separates t a b d := by
    intro x hx y hy z hz xy xz yz
    rcases h x (sub x hx) y (sub y hy) z (sub z hz) xy xz yz with p|p|p
    · exact .inl p
    · exact .inr (.inl p)
    · exact .inr (.inr ⟨fun e => p.1 (inject x hx y hy e),
        fun e => p.2.1 (inject x hx z hz e),fun e => p.2.2 (inject y hy z hz e)⟩)
  have faithful : Faithful t a b d := fun x hx y hy ea eb ec =>
    f x (sub x hx) y (sub y hy) ea eb (inject x hx y hy ec)
  by_cases small : t.card ≤ 3
  · omega
  have cap := ternary_cap sep faithful (by omega)
  omega

private theorem prices5 (r d : ℕ) (hr : 0<r) (hd : 0<d) (sum : r+d≤6) :
    12 + (if d=1 then 1 else 0) ≤ 24/r + 12/d := by
  have r5 : r≤5 := by omega
  have d5 : d≤5 := by omega
  interval_cases r <;> interval_cases d <;> first | decide | omega

private theorem tariff5 [Fintype A] [Fintype B] {t : Finset W}
    (sub : t ⊆ s) (keep : core s a b ⊆ t)
    (one : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → x ∈ core s a b ∨ y ∈ core s a b)
    (h : Separates s a b c) (f : Faithful s a b c)
    (simple : ∀ x ∈ s, ∀ y ∈ s, a x = a y → b x = b y → x = y) :
    12*s.card + (t.filter fun x => (fiber t b x).card=1).card ≤
      24*Fintype.card A + 12*Fintype.card B := by
  have r := tariff_cap sub keep one h f simple 12 24 12
    (fun d => 24/d) (fun d => 12/d) (by decide) (by decide)
    (fun d => by simpa [Nat.mul_comm] using Nat.div_mul_le_self 24 d)
    (fun d => by simpa [Nat.mul_comm] using Nat.div_mul_le_self 12 d)
    (by simpa using prices5)
  omega

/-- The universal asymmetric five-color bound. -/
theorem five_cap [Fintype A] [Fintype B] (h : Separates s a b c)
    (f : Faithful s a b c) (ha : 2 ≤ Fintype.card A) (hb : 2 ≤ Fintype.card B) :
    s.card ≤ 2*Fintype.card A+Fintype.card B := by
  by_cases simple : ∀ x ∈ s, ∀ y ∈ s, a x = a y → b x = b y → x=y
  · have cap := tariff5 (t := core s a b) (filter_subset _ _) (fun _ hx => hx)
      (fun _ hx _ _ _ => .inl hx) h f simple
    omega
  push Not at simple
  obtain ⟨i,hi,j,hj,ea,eb,ne⟩ := simple
  have cap := doubled_five h f ha hb hi hj ne ea eb
  omega

/-- Strictness beyond the 2:1 aspect ratio, even with repeated cells. -/
theorem five_wide_upper [Fintype A] [Fintype B] (h : Separates s a b c)
    (f : Faithful s a b c) (ha : 3 ≤ Fintype.card A)
    (wide : 2*Fintype.card A < Fintype.card B) :
    s.card < 2*Fintype.card A+Fintype.card B := by
  by_cases simple : ∀ x ∈ s, ∀ y ∈ s, a x = a y → b x = b y → x=y
  · by_cases has : (leaves s b).Nonempty
    · obtain ⟨x,hx⟩ := has
      have xs := (mem_filter.mp hx).1
      let t := insert x (core s a b)
      have sub : t ⊆ s := insert_subset xs (filter_subset _ _)
      have one : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → i ∈ core s a b ∨ j ∈ core s a b := by
        simp only [t,mem_insert]; grind
      have cap := tariff5 sub (subset_insert _ _) one h f simple
      have leaf : fiber t b x = {x} := by
        ext y
        simp only [fiber,mem_filter,mem_singleton]
        constructor
        · rintro ⟨hy,e⟩
          by_contra ne
          exact (mem_filter.mp hx).2 ⟨y,sub hy,Ne.symm ne,e.symm⟩
        · rintro rfl
          exact ⟨mem_insert_self _ _,rfl⟩
      have pos : 0 < (t.filter fun i => (fiber t b i).card=1).card :=
        card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_insert_self _ _,by rw [leaf,card_singleton]⟩⟩
      omega
    · have shared : ∀ x ∈ s, Shared s b x := by
        intro x hx
        by_contra no
        exact has ⟨x,mem_filter.mpr ⟨hx,no⟩⟩
      have cap := no_private_column_bound h f simple (by simp) shared
      simp at cap
      omega
  · push Not at simple
    obtain ⟨i,hi,j,hj,ea,eb,ne⟩ := simple
    have cap := doubled_five h f (by omega) (by omega) hi hj ne ea eb
    omega

namespace FiveWide

def vertex5 : Fin 20 → Fin 5
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 2
  | 4 => 0
  | 5 => 3
  | 6 => 0
  | 7 => 4
  | 8 => 1
  | 9 => 2
  | 10 => 1
  | 11 => 3
  | 12 => 1
  | 13 => 4
  | 14 => 2
  | 15 => 3
  | 16 => 2
  | 17 => 4
  | 18 => 3
  | 19 => 4
  | _ => 0

def edge5 : Fin 20 → Fin 10
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 3
  | 7 => 3
  | 8 => 4
  | 9 => 4
  | 10 => 5
  | 11 => 5
  | 12 => 6
  | 13 => 6
  | 14 => 7
  | 15 => 7
  | 16 => 8
  | 17 => 8
  | 18 => 9
  | 19 => 9
  | _ => 0

def opposite5 : Fin 20 → Fin 5
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | 3 => 0
  | 4 => 3
  | 5 => 0
  | 6 => 4
  | 7 => 0
  | 8 => 2
  | 9 => 1
  | 10 => 3
  | 11 => 1
  | 12 => 4
  | 13 => 1
  | 14 => 3
  | 15 => 2
  | 16 => 4
  | 17 => 2
  | 18 => 4
  | 19 => 3
  | _ => 0

private theorem cells : ∀ x y : Fin 20, vertex5 x = vertex5 y → edge5 x = edge5 y → x=y := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem separated : ∀ x y z : Fin 20, x≠y → x≠z → y≠z →
    Apart vertex5 x y z ∨ Apart edge5 x y z ∨ Apart opposite5 x y z := by
  unfold Apart
  decide +kernel

/-- Disjoint K5 incidence graphs, each with twenty words. -/
theorem copies (n : ℕ) :
    let a := fun x : Fin n × Fin 20 => (x.1,vertex5 x.2)
    let b := fun x : Fin n × Fin 20 => (x.1,edge5 x.2)
    let c := fun x : Fin n × Fin 20 => opposite5 x.2
    Separates univ a b c ∧ Faithful univ a b c := by
  dsimp only
  refine ⟨?_,?_⟩
  · rintro ⟨i,x⟩ _ ⟨j,y⟩ _ ⟨k,z⟩ _ u v w
    have xy := cells x y
    have xz := cells x z
    have yz := cells y z
    have sep := separated x y z
    unfold Apart at sep ⊢
    simp only at u v w ⊢
    grind
  · rintro ⟨i,x⟩ _ ⟨j,y⟩ _ u v _
    simp only [Prod.mk.injEq] at u v ⊢
    exact ⟨u.1,cells x y u.2 v.2⟩

section Clone
variable {X R S C : Type*} [Fintype X] [DecidableEq X]
variable (a : X → R) (b : X → S) (c : X → C) (e : X) (t : ℕ)

noncomputable def cloneSet : Finset (X ⊕ Fin t) := univ.erase (.inl e)
def cloneRow : X ⊕ Fin t → R := Sum.elim a (fun _ => a e)
def cloneCol : X ⊕ Fin t → S ⊕ Fin t := Sum.map b id
def cloneInk : X ⊕ Fin t → C := Sum.elim c (fun _ => c e)

/-- A single existing word can be replaced by an arbitrarily wide fan.
Trips with one clone reduce to the original trip; trips with two clones have
three distinct columns. -/
theorem clone_valid (h : Separates univ a b c) (f : Faithful univ a b c) :
    Separates (cloneSet e t) (cloneRow a e t) (cloneCol b t) (cloneInk c e t) ∧
    Faithful (cloneSet e t) (cloneRow a e t) (cloneCol b t) (cloneInk c e t) := by
  constructor
  · rintro (x|x) hx (y|y) hy (z|z) hz u v w
    · have q := h x (mem_univ _) y (mem_univ _) z (mem_univ _)
        (mt (congrArg Sum.inl) u) (mt (congrArg Sum.inl) v) (mt (congrArg Sum.inl) w)
      simpa [cloneRow,cloneCol,cloneInk,Apart] using q
    · have xe : x≠e := by simpa [cloneSet] using hx
      have ye : y≠e := by simpa [cloneSet] using hy
      have q := h x (mem_univ _) y (mem_univ _) e (mem_univ _) (mt (congrArg Sum.inl) u) xe ye
      simp [cloneRow,cloneCol,cloneInk,Apart] at q ⊢
      grind
    · have xe : x≠e := by simpa [cloneSet] using hx
      have ze : z≠e := by simpa [cloneSet] using hz
      have q := h x (mem_univ _) e (mem_univ _) z (mem_univ _) xe
        (mt (congrArg Sum.inl) v) ze.symm
      simp [cloneRow,cloneCol,cloneInk,Apart] at q ⊢
      grind
    · simp [cloneCol,Apart] at *; grind
    · have ye : y≠e := by simpa [cloneSet] using hy
      have ze : z≠e := by simpa [cloneSet] using hz
      have q := h e (mem_univ _) y (mem_univ _) z (mem_univ _) ye.symm ze.symm (mt (congrArg Sum.inl) w)
      simp [cloneRow,cloneCol,cloneInk,Apart] at q ⊢
      grind
    all_goals simp [cloneCol,Apart] at *; grind
  · rintro (x|x) _ (y|y) _ er ec ei
    · exact congrArg Sum.inl (f x (mem_univ _) y (mem_univ _) er (Sum.inl.inj ec) ei)
    all_goals simp [cloneCol] at *
    exact ec

omit [DecidableEq X] in
/-- Keeping the pivot while cloning is impossible if its old column
is shared. The failing triple is pivot, new clone, old column neighbor. -/
theorem clone_without_delete_fails (ht : 0<t) {y : X} (ne : e≠y)
    (ec : b e=b y) :
    ¬ Separates univ (cloneRow a e t) (cloneCol b t) (cloneInk c e t) := by
  intro h
  let z : Fin t := ⟨0,ht⟩
  have bad := h (.inl e) (mem_univ _) (.inr z) (mem_univ _) (.inl y) (mem_univ _)
    (by simp) (by simpa using ne) (by simp)
  rcases bad with u|v|w
  · exact u.1 rfl
  · exact v.2.1 (by simp [cloneCol,ec])
  · exact w.1 rfl

end Clone

/-- Exact maximum at the five-color K5 aspect ratio. -/
theorem exact_five_base (k : ℕ) :
    IsGreatest {N : ℕ | ∃
      (a : Fin N → Fin (k+1) × Fin 5)
      (b : Fin N → Fin (k+1) × Fin 10)
      (c : Fin N → Fin 5), Separates univ a b c ∧ Faithful univ a b c}
      (20*(k+1)) := by
  constructor
  · let e := (Fintype.equivFinOfCardEq (α := Fin (k+1) × Fin 20)
      (show Fintype.card (Fin (k+1) × Fin 20)=20*(k+1) by simp [Fintype.card_prod,Nat.mul_comm])).symm
    obtain ⟨hs,hf⟩ := copies (k+1)
    refine ⟨fun x => ((e x).1,vertex5 (e x).2),fun x => ((e x).1,edge5 (e x).2),
      fun x => opposite5 (e x).2,?_,?_⟩
    · intro x _ y _ z _ u v w
      exact hs _ (mem_univ _) _ (mem_univ _) _ (mem_univ _)
        (mt (fun he => e.injective he) u) (mt (fun he => e.injective he) v) (mt (fun he => e.injective he) w)
    · intro x _ y _ u v w
      exact e.injective (hf _ (mem_univ _) _ (mem_univ _) u v w)
  · rintro N ⟨a,b,c,h,f⟩
    have cap := five_cap h f (by simp [Fintype.card_prod]; omega)
      (by simp [Fintype.card_prod]; omega)
    simp only [card_univ,Fintype.card_prod,Fintype.card_fin] at cap
    omega

/-- Exact wide-strip maximum with five inks: the first extra column is
free, each subsequent one contributes one word. -/
theorem exact_five_wide (k t : ℕ) (ht : 0<t) :
    IsGreatest {N : ℕ | ∃
      (a : Fin N → Fin (k+1) × Fin 5)
      (b : Fin N → (Fin (k+1) × Fin 10) ⊕ Fin t)
      (c : Fin N → Fin 5), Separates univ a b c ∧ Faithful univ a b c}
      (20*(k+1)+t-1) := by
  constructor
  · let a := fun x : Fin (k+1) × Fin 20 => (x.1,vertex5 x.2)
    let b := fun x : Fin (k+1) × Fin 20 => (x.1,edge5 x.2)
    let c := fun x : Fin (k+1) × Fin 20 => opposite5 x.2
    let p : Fin (k+1) × Fin 20 := (0,0)
    have size : Fintype.card ↥(cloneSet p t)=20*(k+1)+t-1 := by
      rw [Fintype.card_coe,cloneSet,card_erase_of_mem (mem_univ _),card_univ]
      simp [Fintype.card_sum,Fintype.card_prod]
      omega
    let e := (Fintype.equivFinOfCardEq size).symm
    let g := fun i => (e i).val
    have inj : Function.Injective g := fun _ _ h => e.injective (Subtype.ext h)
    obtain ⟨h,f⟩ := copies (k+1)
    obtain ⟨hs,hf⟩ := clone_valid a b c p t h f
    refine ⟨cloneRow a p t ∘ g,cloneCol b t ∘ g,cloneInk c p t ∘ g,?_,?_⟩
    · intro x _ y _ z _ u v w
      exact hs _ (e x).property _ (e y).property _ (e z).property
        (mt (@inj x y) u) (mt (@inj x z) v) (mt (@inj y z) w)
    · intro x _ y _ u v w
      exact inj (hf _ (e x).property _ (e y).property u v w)
  · rintro N ⟨a,b,c,h,f⟩
    have cap := five_wide_upper h f (by simp [Fintype.card_prod]; omega)
      (by simp [Fintype.card_sum,Fintype.card_prod]; omega)
    simp only [card_univ,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at cap
    omega

end FiveWide
#print axioms doubled_five
#print axioms five_cap
#print axioms five_wide_upper
#print axioms FiveWide.clone_valid
#print axioms FiveWide.clone_without_delete_fails
#print axioms FiveWide.exact_five_base
#print axioms FiveWide.exact_five_wide
end Trifference.ThreeBlock
