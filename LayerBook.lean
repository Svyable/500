module
/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
public import Tilt
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section


/-! Boolean-layer words. A row and column partition all but the ink. -/
namespace Trifference.ThreeBlock.LayerBook
open Finset
open scoped Classical
set_option maxHeartbeats 2000000

variable {W C : Type*} {S : Finset W}
variable {a b : W → Finset C} {c : W → C}

/-- The complement decoder alone establishes trifference. -/
theorem partition_separates
    (f : Faithful S a b c)
    (cover : ∀ x ∈ S, ∀ k, k = c x ↔ k ∉ a x ∧ k ∉ b x)
    (apart : ∀ x ∈ S, Disjoint (a x) (b x)) :
    Separates S a b c := by
  have cm (x : W) (hx : x∈S) (k : C) :
      k∈b x ↔ k∉a x ∧ k ≠ c x := by
    constructor
    · intro h
      exact ⟨fun h' => Finset.disjoint_left.mp (apart x hx) h' h,
        fun e => ((cover x hx k).mp e).2 h⟩
    · rintro ⟨na,ni⟩
      by_contra nb
      exact ni ((cover x hx k).mpr ⟨na,nb⟩)
  have rm (x : W) (hx : x∈S) (k : C) :
      k∈a x ↔ k∉b x ∧ k ≠ c x := by
    constructor
    · intro h
      exact ⟨fun h' => Finset.disjoint_left.mp (apart x hx) h h',
        fun e => ((cover x hx k).mp e).1 h⟩
    · rintro ⟨nb,ni⟩
      by_contra na
      exact ni ((cover x hx k).mpr ⟨na,nb⟩)
  have rows (x : W) (hx : x∈S) (y : W) (hy : y∈S)
      (er : a x=a y) (ec : c x=c y) : x=y := by
    apply f x hx y hy er _ ec
    ext k
    rw [cm x hx,cm y hy,er,ec]
  have cols (x : W) (hx : x∈S) (y : W) (hy : y∈S)
      (eb : b x=b y) (ec : c x=c y) : x=y := by
    apply f x hx y hy _ eb ec
    ext k
    rw [rm x hx,rm y hy,eb,ec]
  have cross (x : W) (hx : x∈S) (y : W) (hy : y∈S)
      (z : W) (hz : z∈S)
      (ec : c x=c y) (er : a x=a z) (eb : b y=b z) : x=z := by
    have u := ((cover x hx (c x)).mp rfl).1
    have v := ((cover y hy (c y)).mp rfl).2
    have e : c x=c z := (cover z hz _).mpr ⟨by simpa only [←er] using u,
      by simpa only [←eb,ec] using v⟩
    exact rows x hx z hz er e
  have pair (x : W) (hx : x∈S) (y : W) (hy : y∈S)
      (z : W) (hz : z∈S) (xy : x≠y) (xz : x≠z) (yz : y≠z)
      (ec : c x=c y) : Apart a x y z ∨ Apart b x y z := by
    have na : a x≠a y := fun e => xy (rows x hx y hy e ec)
    have nb : b x≠b y := fun e => xy (cols x hx y hy e ec)
    have no (er : a x=a z) (eb : b y=b z) : False := xz (cross x hx y hy z hz ec er eb)
    have no' (er : a y=a z) (eb : b x=b z) : False := yz (cross y hy x hx z hz ec.symm er eb)
    have same (x : W) (hx : x ∈ S) (z : W) (hz : z∈S)
        (ea : a x=a z) (eb : b x=b z) : x=z := by
      apply rows x hx z hz ea
      apply (cover z hz _).mpr
      have h := (cover x hx (c x)).mp rfl
      simpa only [←ea,←eb] using h
    unfold Apart
    grind
  intro x hx y hy z hz xy xz yz
  by_cases p : Apart c x y z
  · exact .inr (.inr p)
  unfold Apart at p
  push Not at p
  have alt : c x=c y ∨ c x=c z ∨ c y=c z := by
    by_cases e : c x=c y
    · exact .inl e
    by_cases e' : c x=c z
    · exact .inr (.inl e')
    exact .inr (.inr (p e e'))
  rcases alt with p|p|p
  · rcases pair x hx y hy z hz xy xz yz p with k|k
    · exact .inl k
    · exact .inr (.inl k)
  · rcases pair x hx z hz y hy xz xy yz.symm p with k|k
    · exact .inl ⟨k.2.1,k.1,k.2.2.symm⟩
    · exact .inr (.inl ⟨k.2.1,k.1,k.2.2.symm⟩)
  · rcases pair y hy z hz x hx yz xy.symm xz.symm p with k|k
    · exact .inl ⟨k.2.1.symm,k.2.2.symm,k.1⟩
    · exact .inr (.inl ⟨k.2.1.symm,k.2.2.symm,k.1⟩)

abbrev Layer (C : Type*) (k : ℕ) := {s : Finset C // s.card = k}
abbrev Incidence (C : Type*) (k : ℕ) := Σ s : Layer C k, {i : C // i ∉ s.val}

noncomputable def row (x : Incidence C k) : Finset C := x.1.val
def ink (x : Incidence C k) : C := x.2.val
noncomputable def col [Fintype C] (x : Incidence C k) : Finset C :=
  univ \ insert (ink x) (row x)

theorem layer_card [Fintype C] (k : ℕ) :
    Fintype.card (Layer C k) = (Fintype.card C).choose k := by
  exact Fintype.card_finset_len k

theorem incidence_card [Fintype C] (k : ℕ) :
    Fintype.card (Incidence C k) =
      (Fintype.card C).choose k * (Fintype.card C-k) := by
  rw [Fintype.card_sigma]
  have hc (s : Layer C k) : Fintype.card {i : C // i ∉ s.val} = Fintype.card C-k := by
    rw [Fintype.card_subtype_compl]
    have eq : Fintype.card {i : C // i ∈ s.val} = k := by
      exact (Fintype.subtype_card s.val (fun _ => Iff.rfl)).trans s.property
    rw [eq]
  simp_rw [hc]
  simp

theorem incidence_valid [Fintype C] (k : ℕ) :
    Separates (univ : Finset (Incidence C k)) row col ink ∧
      Faithful (univ : Finset (Incidence C k)) row col ink := by
  have f : Faithful (univ : Finset (Incidence C k)) (row : Incidence C k → Finset C) col ink := by
    rintro ⟨s,i⟩ _ ⟨t,j⟩ _ eq _ ei
    have st : s=t := Subtype.ext eq
    subst t
    have ij : i=j := Subtype.ext ei
    subst j
    rfl
  refine ⟨partition_separates f ?_ ?_,f⟩
  · intro x _ y
    have h : ink x ∉ row x := x.2.property
    simp only [col,mem_sdiff,mem_univ,true_and,mem_insert]
    constructor
    · rintro rfl
      exact ⟨h,by simp⟩
    · grind
  · intro x _
    apply Finset.disjoint_left.mpr
    intro y hy hc
    exact (mem_sdiff.mp hc).2 (mem_insert_of_mem hy)

theorem col_card [Fintype C] (x : Incidence C k) :
    (col x).card = Fintype.card C-k-1 := by
  have ni : ink x ∉ row x := x.2.property
  have eq : (row x).card = k := x.1.property
  unfold col
  rw [card_sdiff_of_subset (subset_univ _),card_univ,card_insert_of_notMem ni,eq]
  omega

/-- Both alphabet sizes and both degrees are exact, without enumerating
any words. -/
theorem layer_realizes [Fintype C] (r d : ℕ) (hr : 0<r) (hd : 0<d)
    (hs : r+d=Fintype.card C+1) :
    ∃ (a : Incidence C (d-1) → Layer C (d-1))
      (b : Incidence C (d-1) → Layer C (r-1))
      (c : Incidence C (d-1) → C),
      Separates univ a b c ∧ Faithful univ a b c ∧
      (∀ x y, a x=a y → b x=b y → x=y) ∧
      Fintype.card (Incidence C (d-1)) = Fintype.card (Layer C (d-1))*r ∧
      Fintype.card (Incidence C (d-1)) = Fintype.card (Layer C (r-1))*d := by
  let a : Incidence C (d-1) → Layer C (d-1) := fun x => x.1
  let b : Incidence C (d-1) → Layer C (r-1) := fun x =>
    ⟨col x, by have h := col_card x; omega⟩
  obtain ⟨sep,f⟩ := incidence_valid (C := C) (d-1)
  refine ⟨a,b,ink,?_,?_,?_,?_,?_⟩
  · intro x hx y hy z hz xy xz yz
    rcases sep x hx y hy z hz xy xz yz with u|u|u
    · exact .inl ⟨fun e => u.1 (congrArg Subtype.val e),
        fun e => u.2.1 (congrArg Subtype.val e),fun e => u.2.2 (congrArg Subtype.val e)⟩
    · exact .inr (.inl ⟨fun e => u.1 (congrArg Subtype.val e),
        fun e => u.2.1 (congrArg Subtype.val e),fun e => u.2.2 (congrArg Subtype.val e)⟩)
    · exact .inr (.inr u)
  · intro x hx y hy u v w
    exact f x hx y hy (congrArg Subtype.val u) (congrArg Subtype.val v) w
  · intro x y er eb
    have u : row x = row y := congrArg Subtype.val er
    have v : col x = col y := congrArg Subtype.val eb
    have e : ink x=ink y := by
      by_contra ne
      have ni : ink x ∉ row x := x.2.property
      have h : ink x ∈ col y := by
        simp only [col,mem_sdiff,mem_univ,true_and,mem_insert,not_or]
        exact ⟨ne,by simpa only [←u] using ni⟩
      have h' : ink x ∉ col x := by simp [col]
      exact h' (v ▸ h)
    exact f x (mem_univ _) y (mem_univ _) u v e
  · rw [incidence_card,layer_card,show Fintype.card C-(d-1)=r by omega]
  · rw [incidence_card,layer_card,show Fintype.card C-(d-1)=r by omega]
    have e : Fintype.card C-1+1=Fintype.card C := by omega
    have z := Nat.choose_mul_succ_eq (Fintype.card C-1) (d-1)
    have w := Nat.choose_mul_succ_eq (Fintype.card C-1) (r-1)
    rw [e,show Fintype.card C-(d-1)=r by omega] at z
    rw [e,show Fintype.card C-(r-1)=d by omega] at w
    rw [←z,Nat.choose_symm_of_eq_add (show Fintype.card C-1=(d-1)+(r-1) by omega),w]

/-- Disjoint sums of simple projected codes preserve separation with one
common palette; no fresh ink is needed for a new component. -/
theorem sum_valid {X Y R R' D D' C : Type*} [Fintype X] [Fintype Y]
    (a : X → R) (b : X → D) (c : X → C)
    (a' : Y → R') (b' : Y → D') (c' : Y → C)
    (h : Separates univ a b c) (h' : Separates univ a' b' c')
    (s : ∀ x y, a x=a y → b x=b y → x=y)
    (s' : ∀ x y, a' x=a' y → b' x=b' y → x=y) :
    Separates univ (Sum.map a a') (Sum.map b b') (Sum.elim c c') ∧
      (∀ x y, Sum.map a a' x=Sum.map a a' y →
        Sum.map b b' x=Sum.map b b' y → x=y) := by
  refine ⟨?_,?_⟩
  · rintro (x|x) _ (y|y) _ (z|z) _ xy xz yz
    · have q := h x (mem_univ _) y (mem_univ _) z (mem_univ _)
        (mt (congrArg Sum.inl) xy) (mt (congrArg Sum.inl) xz) (mt (congrArg Sum.inl) yz)
      simpa [Apart] using q
    all_goals try (simp [Apart] at *; grind)
    have q := h' x (mem_univ _) y (mem_univ _) z (mem_univ _)
      (mt (congrArg Sum.inr) xy) (mt (congrArg Sum.inr) xz) (mt (congrArg Sum.inr) yz)
    simpa [Apart] using q
  · rintro (x|x) (y|y) p q <;> simp at * <;> grind

theorem copies_valid {X R D C : Type*} [Fintype X]
    (a : X → R) (b : X → D) (c : X → C) (k : ℕ)
    (h : Separates univ a b c)
    (s : ∀ x y, a x=a y → b x=b y → x=y) :
    let a₁ := fun x : Fin k × X => (x.1,a x.2)
    let b₁ := fun x : Fin k × X => (x.1,b x.2)
    let c₁ := fun x : Fin k × X => c x.2
    Separates univ a₁ b₁ c₁ ∧ (∀ x y, a₁ x=a₁ y → b₁ x=b₁ y → x=y) := by
  dsimp only
  refine ⟨?_,?_⟩
  · rintro ⟨i,x⟩ _ ⟨j,y⟩ _ ⟨l,z⟩ _ xy xz yz
    have sep := h x (mem_univ _) y (mem_univ _) z (mem_univ _)
    unfold Apart at sep ⊢
    by_cases ij : i=j <;> by_cases il : i=l <;> by_cases jl : j=l
    · have u : x≠y := by intro e; exact xy (Prod.ext ij e)
      have v : x≠z := by intro e; exact xz (Prod.ext il e)
      have w : y≠z := by intro e; exact yz (Prod.ext jl e)
      have q := sep u v w
      grind
    all_goals grind
  · rintro ⟨i,x⟩ ⟨j,y⟩ u v
    simp only [Prod.mk.injEq] at u v ⊢
    exact ⟨u.1,s x y u.2 v.2⟩

abbrev MixRows (C : Type*) (d u v : ℕ) :=
  (Fin u × Layer C (d-1)) ⊕ (Fin v × Layer C (d+1-1))
abbrev MixCols (C : Type*) (r u v : ℕ) :=
  (Fin u × Layer C (r-1)) ⊕ (Fin v × Layer C (r-1-1))
abbrev MixWords (C : Type*) (d u v : ℕ) :=
  (Fin u × Incidence C (d-1)) ⊕ (Fin v × Incidence C (d+1-1))

/-- Arbitrary mixtures of the two adjacent Boolean layers attain the
supporting line exactly. -/
theorem adjacent_layers [Fintype C] (r d u v : ℕ) (hr : 2≤r) (hd : 1≤d)
    (hs : r+d=Fintype.card C+1) :
    ∃ (a : MixWords C d u v → MixRows C d u v)
      (b : MixWords C d u v → MixCols C r u v)
      (c : MixWords C d u v → C),
      Separates univ a b c ∧ Faithful univ a b c ∧
      (∀ x y, a x=a y → b x=b y → x=y) ∧
      Fintype.card (MixWords C d u v)*(r+d) =
        Fintype.card (MixRows C d u v)*(r*(r-1))+
        Fintype.card (MixCols C r u v)*(d*(d+1)) := by
  obtain ⟨a,b,c,h,_,s,ra,cb⟩ := layer_realizes (C := C) r d (by omega) (by omega) hs
  obtain ⟨a',b',c',h',_,s',ra',cb'⟩ := layer_realizes (C := C) (r-1) (d+1)
    (by omega) (by omega) (by omega)
  let A := fun x : Fin u × Incidence C (d-1) => (x.1,a x.2)
  let B := fun x : Fin u × Incidence C (d-1) => (x.1,b x.2)
  let E := fun x : Fin u × Incidence C (d-1) => c x.2
  let A' := fun x : Fin v × Incidence C (d+1-1) => (x.1,a' x.2)
  let B' := fun x : Fin v × Incidence C (d+1-1) => (x.1,b' x.2)
  let E' := fun x : Fin v × Incidence C (d+1-1) => c' x.2
  obtain ⟨sh,ss⟩ := copies_valid a b c u h s
  obtain ⟨sh',ss'⟩ := copies_valid a' b' c' v h' s'
  obtain ⟨valid,simple⟩ := sum_valid A B E A' B' E' sh sh' ss ss'
  refine ⟨Sum.map A A',Sum.map B B',Sum.elim E E',valid,
    fun x _ y _ ea eb _ => simple x y ea eb,simple,?_⟩
  have e₁ : Fintype.card (Incidence C (d-1))*(r+d)=
      Fintype.card (Layer C (d-1))*(r*(r-1))+
      Fintype.card (Layer C (r-1))*(d*(d+1)) := by
    rw [←Nat.mul_assoc,←Nat.mul_assoc,←ra,←cb,←Nat.mul_add]
    congr 1
    omega
  have e₂ : Fintype.card (Incidence C (d+1-1))*(r+d)=
      Fintype.card (Layer C (d+1-1))*(r*(r-1))+
      Fintype.card (Layer C (r-1-1))*(d*(d+1)) := by
    rw [Nat.mul_comm r (r-1),Nat.mul_comm d (d+1),
      ←Nat.mul_assoc,←Nat.mul_assoc,←ra',←cb',←Nat.mul_add]
  have e₁' := congrArg (u * ·) e₁
  have e₂' := congrArg (v * ·) e₂
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  simp only [Nat.mul_add, Nat.add_mul, ←Nat.mul_assoc] at e₁' e₂' ⊢
  omega

/-- The full pincer on every adjacent layer mixture: exact simple-cell
maximum and additive one-palette error for arbitrary codes. -/
theorem adjacent_mix_pincer [Fintype C] (r d u v : ℕ) (hr : 2≤r) (hd : 2≤d)
    (hs : r+d=Fintype.card C+1)
    (wr : r+d≤r*(r-1)) (wd : r+d≤d*(d+1)) :
    IsGreatest {N : ℕ | ∃ (a : Fin N → MixRows C d u v)
      (b : Fin N → MixCols C r u v) (c : Fin N → C),
      Separates univ a b c ∧ Faithful univ a b c ∧
      (∀ x y, a x=a y → b x=b y → x=y)}
      (Fintype.card (MixWords C d u v)) ∧
    (∀ N (a : Fin N → MixRows C d u v)
      (b : Fin N → MixCols C r u v) (c : Fin N → C),
      Separates univ a b c → Faithful univ a b c →
      N≤Fintype.card (MixWords C d u v)+Fintype.card C) := by
  obtain ⟨a,b,c,h,f,s,eq⟩ := adjacent_layers (C := C) r d u v hr (by omega) hs
  let e := (Fintype.equivFin (MixWords C d u v)).symm
  refine ⟨⟨?_,?_⟩,?_⟩
  · refine ⟨a ∘ e,b ∘ e,c ∘ e,?_,?_,?_⟩
    · intro x _ y _ z _ xy xz yz
      exact h _ (mem_univ _) _ (mem_univ _) _ (mem_univ _)
        (mt (fun q => e.injective q) xy) (mt (fun q => e.injective q) xz) (mt (fun q => e.injective q) yz)
    · intro x _ y _ p q w
      exact e.injective (f _ (mem_univ _) _ (mem_univ _) p q w)
    · intro x y p q
      exact e.injective (s _ _ p q)
  · rintro N ⟨a',b',c',h',f',s'⟩
    have cap := adjacent_simple_cap h' f' (fun x _ y _ => s' x y) r d hr hd hs wr wd
    simp only [card_univ,Fintype.card_fin] at cap
    rw [←eq] at cap
    exact Nat.le_of_mul_le_mul_right cap (by omega)
  · intro N a' b' c' h' f'
    have cap := adjacent_cap h' f' r d hr hd hs wr wd
    simp only [card_univ,Fintype.card_fin] at cap
    rw [←eq,←Nat.add_mul] at cap
    exact Nat.le_of_mul_le_mul_right cap (by omega)

#print axioms partition_separates
#print axioms layer_card
#print axioms incidence_card
#print axioms incidence_valid
#print axioms col_card
#print axioms layer_realizes
#print axioms sum_valid
#print axioms copies_valid
#print axioms adjacent_layers
#print axioms adjacent_mix_pincer
end Trifference.ThreeBlock.LayerBook
