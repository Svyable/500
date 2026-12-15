import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Online and offline Rota over arbitrary commutative rings. -/
namespace PrimeRota.Rings
open Matrix Finset Function Equiv

variable {I : Type} [Fintype I] [DecidableEq I] {R : Type*} [CommRing R]

/-- The vectors placed in column j become the columns of this matrix. -/
def column (B : I → Matrix I I R) (σ : I → Perm I) (j : I) : Matrix I I R :=
  Matrix.of fun x i => B i (σ i j) x

/-- Input matrices list basis vectors as rows. Output bases use each occurrence once. -/
def Offline (I : Type) [Fintype I] [DecidableEq I] (R : Type*) [CommRing R] : Prop :=
  ∀ B : I → Matrix I I R, (∀ i, IsUnit (B i).det) →
    ∃ σ : I → Perm I, ∀ j, IsUnit (column B σ j).det

/-- Each new site and basis can depend on every previous placement. -/
def Game : ℕ → Finset I → (I → Matrix I I R) → (I → Perm I) → Prop
  | 0, S, B, σ => S = univ ∧ ∀ j, IsUnit (column B σ j).det
  | n+1, S, B, σ =>
      ∀ i ∉ S, ∀ A : Matrix I I R, IsUnit A.det →
        ∃ r : Perm I, Game n (insert i S) (update B i A) (update σ i r)

def Online (I : Type) [Fintype I] [DecidableEq I] (R : Type*) [CommRing R] : Prop :=
  Game (Fintype.card I) ∅ (fun _ => (1 : Matrix I I R)) (fun _ => 1)

lemma finish (C : I → Matrix I I R) (units : ∀ i, IsUnit (C i).det)
    (n : ℕ) (S : Finset I) (B : I → Matrix I I R) (σ : I → Perm I)
    (size : S.card + n = Fintype.card I) (agree : ∀ i ∈ S, B i = C i)
    (win : Game n S B σ) : ∃ τ : I → Perm I, ∀ j, IsUnit (column C τ j).det := by
  induction n generalizing S B σ with
  | zero =>
    rw [Game] at win
    have eq : B = C := funext fun i => agree i (by rw [win.1]; exact mem_univ _)
    subst B
    exact ⟨σ, win.2⟩
  | succ n ih =>
    obtain ⟨i,_,fresh⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < (univ : Finset I).card by rw [card_univ]; omega)
    rw [Game] at win
    obtain ⟨r,g⟩ := win i fresh (C i) (units i)
    refine ih (insert i S) (update B i (C i)) (update σ i r)
      (by rw [card_insert_of_notMem fresh]; omega) ?_ g
    intro k hk
    by_cases e : k = i
    · subst k; simp
    · rw [update_of_ne e]
      exact agree k ((mem_insert.mp hk).resolve_left e)

theorem Online.offline (h : Online I R) : Offline I R := by
  intro C u
  exact finish C u (Fintype.card I) ∅ (fun _ => 1) (fun _ => 1) (by simp) (by simp) h

/-- This determinant factorization also works with zero divisors. -/
lemma unit_entry (A : Matrix I I R) (i j : I) (h : IsUnit A.det)
    (z : ∀ k, k ≠ j → A i k = 0) : IsUnit (A i j) := by
  let v : I → R := fun k => if k = j then 1 else 0
  have e : A i j • v = A i := by
    funext k
    by_cases hk : k = j
    · subst k; simp [v]
    · simp [v,hk,z k hk]
  have eq := det_updateRow_smul A i (A i j) v
  rw [e,updateRow_eq_self] at eq
  rw [eq] at h
  exact (IsUnit.mul_iff.mp h).1

/-- With all but one input standard, every coordinate of the
remaining basis must contain a unit somewhere. -/
lemma forced_entry (h : Offline I R) (x : I) (A : Matrix I I R) (ha : IsUnit A.det) :
    ∃ r, IsUnit (A r x) := by
  let B : I → Matrix I I R := fun i => if i = x then A else 1
  have u : ∀ i, IsUnit (B i).det := by
    intro i
    by_cases e : i = x
    · simpa only [B,ite_eq_left e] using ha
    · simp [B,e]
  obtain ⟨σ,good⟩ := h B u
  let used := (univ.erase x).image (fun i => (σ i).symm x)
  have smaller : used.card < (univ : Finset I).card :=
    lt_of_le_of_lt card_image_le (card_erase_lt_of_mem (mem_univ x))
  obtain ⟨j,_,outside⟩ := exists_mem_notMem_of_card_lt_card smaller
  have zero (i : I) (ne : i ≠ x) : column B σ j x i = 0 := by
    have e : σ i j ≠ x := fun eq => outside
      (mem_image.mpr ⟨i, mem_erase.mpr ⟨ne,mem_univ _⟩, (σ i).symm_apply_eq.mpr eq.symm⟩)
    exact (show column B σ j x i = (1 : Matrix I I R) (σ i j) x by
      simp only [column,of_apply,B,ite_eq_right ne]).trans (one_apply_ne e)
  exact ⟨σ x j, by simpa [column,B] using unit_entry _ x x (good j) zero⟩

/-- Three shears split coordinate x into a and b when a+b=1. -/
def splitBasis (x y : I) (b : R) : Matrix I I R :=
  transvection y x (-1) * (transvection x y (-b) * (transvection y x 1 * 1))

theorem Offline.localRing [Nontrivial R] (h : Offline I R) {x y : I} (xy : x ≠ y) :
    IsLocalRing R := by
  refine ⟨?_⟩
  intro a b hab
  have u : IsUnit (splitBasis x y b).det := by
    simp only [splitBasis,det_mul,det_transvection_of_ne _ _ xy,det_transvection_of_ne _ _ xy.symm,
      det_one,one_mul,isUnit_one]
  obtain ⟨r,hr⟩ := forced_entry h x _ u
  have e : 1 - b = a := sub_eq_iff_eq_add.mpr hab.symm
  unfold splitBasis at hr
  by_cases rx : r = x
  · subst r
    left
    rw [transvection_mul_apply_of_ne _ _ _ _ xy, transvection_mul_apply_same,
        transvection_mul_apply_of_ne _ _ _ _ xy, transvection_mul_apply_same] at hr
    simpa only [one_apply_eq,one_apply_ne xy.symm,one_mul,zero_add,mul_one,← sub_eq_add_neg,e] using hr
  by_cases ry : r = y
  · subst r
    right
    rw [transvection_mul_apply_same, transvection_mul_apply_of_ne _ _ _ _ xy.symm,
        transvection_mul_apply_same, transvection_mul_apply_same,
        transvection_mul_apply_of_ne _ _ _ _ xy,transvection_mul_apply_same] at hr
    simpa only [one_apply_eq,one_apply_ne xy.symm,one_mul,zero_add,mul_one,
      neg_mul,← sub_eq_add_neg,sub_sub_cancel] using hr
  rw [transvection_mul_apply_of_ne _ _ _ _ ry,transvection_mul_apply_of_ne _ _ _ _ rx,
      transvection_mul_apply_of_ne _ _ _ _ ry,one_apply_ne rx] at hr
  exact (not_isUnit_zero hr).elim

section Reduction
variable {K : Type*} [Field K] (f : R →+* K)
    (onto : Surjective f) (detect : ∀ a, IsUnit a ↔ f a ≠ 0)

include onto in
lemma lift_matrix (A : Matrix I I K) : ∃ B : Matrix I I R, f.mapMatrix B = A := by
  choose g hg using onto
  refine ⟨Matrix.of fun i j => g (A i j), ?_⟩
  ext i j
  exact hg (A i j)

include detect in
lemma unit_map (A : Matrix I I R) : IsUnit A.det ↔ IsUnit (f.mapMatrix A).det := by
  rw [detect, f.map_det, isUnit_iff_ne_zero]

lemma mapped_update (B : I → Matrix I I R) (i : I) (A : Matrix I I R) :
    (fun k => f.mapMatrix (update B i A k)) =
      update (fun k => f.mapMatrix (B k)) i (f.mapMatrix A) := by
  funext k
  by_cases e : k = i
  · subst k; simp
  · simp only [update_of_ne e]

include onto detect in
theorem game_map (n : ℕ) (S : Finset I) (B : I → Matrix I I R) (σ : I → Perm I) :
    Game n S B σ ↔ Game n S (fun i => f.mapMatrix (B i)) σ := by
  induction n generalizing S B σ with
  | zero =>
    rw [Game,Game]
    exact and_congr_right fun _ => forall_congr' fun j => unit_map f detect (column B σ j)
  | succ n ih =>
    rw [Game,Game]
    constructor
    · intro h i hi A ha
      obtain ⟨C,rfl⟩ := lift_matrix f onto A
      obtain ⟨r,w⟩ := h i hi C ((unit_map f detect C).mpr ha)
      refine ⟨r,?_⟩
      have t := (ih _ _ _).mp w
      rw [mapped_update] at t
      exact t
    · intro h i hi A ha
      obtain ⟨r,w⟩ := h i hi _ ((unit_map f detect A).mp ha)
      refine ⟨r,(ih _ _ _).mpr ?_⟩
      rw [mapped_update]
      exact w

include onto detect in
theorem online_map : Online I R ↔ Online I K := by
  unfold Online
  rw [game_map f onto detect]
  simp only [map_one]

include onto detect in
theorem offline_map : Offline I R ↔ Offline I K := by
  constructor
  · intro h C hc
    choose B eq using fun i => lift_matrix f onto (C i)
    have e : (fun i => f.mapMatrix (B i)) = C := funext eq
    subst C
    obtain ⟨σ,w⟩ := h B (fun i => (unit_map f detect _).mpr (hc i))
    exact ⟨σ,fun j => (unit_map f detect _).mp (w j)⟩
  · intro h B hb
    obtain ⟨σ,w⟩ := h (fun i => f.mapMatrix (B i)) (fun i => (unit_map f detect _).mp (hb i))
    exact ⟨σ,fun j => (unit_map f detect _).mpr (w j)⟩
end Reduction

open IsLocalRing

theorem online_residue [IsLocalRing R] : Online I R ↔ Online I (ResidueField R) :=
  online_map (residue R) residue_surjective (fun a => (residue_ne_zero_iff_isUnit a).symm)

theorem offline_residue [IsLocalRing R] : Offline I R ↔ Offline I (ResidueField R) :=
  offline_map (residue R) residue_surjective (fun a => (residue_ne_zero_iff_isUnit a).symm)

/-- Exact classification with adaptive input order, in all ranks at least two. -/
theorem online_iff [Nontrivial R] [Nontrivial I] :
    Online I R ↔ ∃ loc : IsLocalRing R, letI := loc; Online I (ResidueField R) := by
  constructor
  · intro h
    obtain ⟨x,y,xy⟩ := exists_pair_ne I
    let _ := h.offline.localRing xy
    exact ⟨inferInstance,online_residue.mp h⟩
  · rintro ⟨loc,h⟩
    let _ := loc
    exact online_residue.mpr h

/-- The same obstruction applies even if every row is known in advance. -/
theorem offline_iff [Nontrivial R] [Nontrivial I] :
    Offline I R ↔ ∃ loc : IsLocalRing R, letI := loc; Offline I (ResidueField R) := by
  constructor
  · intro h
    obtain ⟨x,y,xy⟩ := exists_pair_ne I
    let _ := h.localRing xy
    exact ⟨inferInstance,offline_residue.mp h⟩
  · rintro ⟨loc,h⟩
    let _ := loc
    exact offline_residue.mpr h

end PrimeRota.Rings

#print axioms PrimeRota.Rings.online_iff
#print axioms PrimeRota.Rings.offline_iff
