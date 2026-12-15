module

public import FieldVeto
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section

namespace PrimeRota.Three

open Matrix Equiv
local notation "J" => Fin 3

def ringCross {R : Type*} [CommRing R] (B C : Mat R) (i j k : J) : R :=
  B j (i+1) * C k (i+2) - B j (i+2) * C k (i+1)

/-- Normalized rank-three game with a veto predicate independent of matrix entries. -/
def UnitGame (R : Type*) [CommRing R] {V : Type*} (ok : V → Perm J → Prop)
    (m : ℕ) : Prop :=
  ∀ B : Mat R, IsUnit B.det → ∃ M : Finset (Perm J), M.card ≤ m ∧
    ∀ C : Mat R, IsUnit C.det → ∀ v : V,
      ∃ b ∈ M, ok v b ∧ ∃ c : Perm J, ∀ i, IsUnit (ringCross B C i (b i) (c i))

def PermSurvives (v b : Perm J) : Prop := b ≠ v
def CellSurvives (v : J × J) (b : Perm J) : Prop := b v.1 ≠ v.2

lemma map_ringCross {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (B C : Mat R) (i j k : J) :
    f (ringCross B C i j k) = ringCross (f.mapMatrix B) (f.mapMatrix C) i j k := by
  simp [ringCross, RingHom.mapMatrix_apply]

theorem unitGame_transfer {R K V : Type*} [CommRing R] [Field K]
    (f : R →+* K) (onto : Function.Surjective f) (detect : ∀ x, IsUnit x ↔ f x ≠ 0)
    (ok : V → Perm J → Prop) (m : ℕ) :
    UnitGame R ok m ↔ UnitGame K ok m := by
  have lift (A : Mat K) : ∃ B : Mat R, f.mapMatrix B = A := by
    choose a ha using fun i j => onto (A i j)
    exact ⟨Matrix.of a, by ext i j; exact ha i j⟩
  have det (B : Mat R) : IsUnit B.det ↔ IsUnit (f.mapMatrix B).det := by
    rw [isUnit_iff_ne_zero, ← f.map_det]
    exact detect _
  have cross (B C : Mat R) (i j k : J) :
      IsUnit (ringCross B C i j k) ↔
        IsUnit (ringCross (f.mapMatrix B) (f.mapMatrix C) i j k) := by
    rw [isUnit_iff_ne_zero, ← map_ringCross]
    exact detect _
  constructor
  · intro h B hB
    obtain ⟨B', rfl⟩ := lift B
    obtain ⟨M, hM, G⟩ := h B' ((det B').mpr hB)
    refine ⟨M, hM, ?_⟩
    intro C hC v
    obtain ⟨C', rfl⟩ := lift C
    obtain ⟨b, hb, hv, c, hc⟩ := G C' ((det C').mpr hC) v
    exact ⟨b, hb, hv, c, fun i => (cross B' C' i (b i) (c i)).mp (hc i)⟩
  · intro h B hB
    obtain ⟨M, hM, G⟩ := h (f.mapMatrix B) ((det B).mp hB)
    refine ⟨M, hM, ?_⟩
    intro C hC v
    obtain ⟨b, hb, hv, c, hc⟩ := G (f.mapMatrix C) ((det C).mp hC) v
    exact ⟨b, hb, hv, c, fun i => (cross B C i (b i) (c i)).mpr (hc i)⟩

lemma field_unit_perm (K : Type*) [Field K] (m : ℕ) :
    UnitGame K PermSurvives m ↔ FieldPermVeto K m := by
  simp [UnitGame, PermSurvives, FieldPermVeto, PermMenu, Works, isUnit_iff_ne_zero, ringCross, cross]

lemma field_unit_cell (K : Type*) [Field K] (m : ℕ) :
    UnitGame K CellSurvives m ↔ FieldCellVeto K m := by
  simp [UnitGame, CellSurvives, FieldCellVeto, CellMenu, Works, isUnit_iff_ne_zero,
    ringCross, cross, Prod.forall]

open IsLocalRing in
/-- The least normalized menu sizes over a local ring depend only on residue-field cubing. -/
theorem local_ring_exact_veto_thresholds (R : Type*) [CommRing R] [IsLocalRing R] :
    (Cubic (IsLocalRing.ResidueField R) →
      IsLeast {m | UnitGame R PermSurvives m} 2 ∧ IsLeast {m | UnitGame R CellSurvives m} 2) ∧
    (¬ Cubic (IsLocalRing.ResidueField R) →
      IsLeast {m | UnitGame R PermSurvives m} 5 ∧ IsLeast {m | UnitGame R CellSurvives m} 6) := by
  have eqP : {m | UnitGame R PermSurvives m} =
      {m | FieldPermVeto (ResidueField R) m} := by
    ext m
    exact (unitGame_transfer (residue R) residue_surjective
      (fun x => (residue_ne_zero_iff_isUnit x).symm) PermSurvives m).trans
        (field_unit_perm (ResidueField R) m)
  have eqC : {m | UnitGame R CellSurvives m} =
      {m | FieldCellVeto (ResidueField R) m} := by
    ext m
    exact (unitGame_transfer (residue R) residue_surjective
      (fun x => (residue_ne_zero_iff_isUnit x).symm) CellSurvives m).trans
        (field_unit_cell (ResidueField R) m)
  rw [eqP, eqC]
  exact ⟨cubic_exact_veto_thresholds, noncubic_exact_veto_thresholds⟩

theorem unitGame_forces_locality {R V : Type*} [CommRing R] [Nontrivial R] [Nonempty V]
    (ok : V → Perm J → Prop) (m : ℕ) (h : UnitGame R ok m) : IsLocalRing R := by
  refine ⟨?_⟩
  intro a b hab
  by_contra! hu
  let C : Mat R := !![a, b, 0; -1, 1, 0; 0, 0, 1]
  have e : C.det = 1 := by simpa [C, Matrix.det_fin_three] using hab
  obtain ⟨M, -, hM⟩ := h 1 (by simp)
  obtain ⟨d, -, -, c, hc⟩ := hM C (e.symm ▸ isUnit_one) (Classical.choice inferInstance)
  have q := hc (c.symm 0)
  rw [c.apply_symm_apply] at q
  generalize hi : c.symm 0 = i at q
  generalize hj : d i = j at q
  fin_cases i <;> fin_cases j <;> simp_all [ringCross, C, Matrix.one_apply]

/-- No menu of any size wins either normalized veto game over a nonlocal nonzero ring. -/
theorem nonlocal_no_veto_game (R : Type*) [CommRing R] [Nontrivial R]
    (hn : ¬ IsLocalRing R) (m : ℕ) :
    ¬ UnitGame R PermSurvives m ∧ ¬ UnitGame R CellSurvives m :=
  ⟨fun h => hn (unitGame_forces_locality _ _ h),
   fun h => hn (unitGame_forces_locality _ _ h)⟩

def ringColumn {R : Type*} [CommRing R] (A B C : Mat R) (i j k : J) : Mat R :=
  Matrix.of ![A i, B j, C k]

lemma ringColumn_mul {R : Type*} [CommRing R] (A B C D : Mat R) (i j k : J) :
    ringColumn A B C i j k * D = ringColumn (A * D) (B * D) (C * D) i j k := by
  ext r s
  fin_cases r <;> simp [ringColumn, Matrix.mul_apply]

lemma ringColumn_one {R : Type*} [CommRing R] (B C : Mat R) (i j k : J) :
    (ringColumn 1 B C i j k).det = ringCross B C i j k := by
  fin_cases i <;> simp [ringColumn, ringCross, Matrix.det_fin_three, Matrix.one_apply, sub_eq_add_neg, add_comm]

def FullUnitGame (R : Type*) [CommRing R] {V : Type*} (ok : V → Perm J → Prop)
    (m : ℕ) : Prop :=
  ∀ A B : Mat R, IsUnit A.det → IsUnit B.det →
    ∃ M : Finset (Perm J), M.card ≤ m ∧
      ∀ C : Mat R, IsUnit C.det → ∀ v : V,
        ∃ b ∈ M, ok v b ∧ ∃ c : Perm J, ∀ i, IsUnit (ringColumn A B C i (b i) (c i)).det

theorem fullUnitGame_iff {R V : Type*} [CommRing R] (ok : V → Perm J → Prop) (m : ℕ) :
    FullUnitGame R ok m ↔ UnitGame R ok m := by
  constructor
  · intro h B hB
    simpa only [ringColumn_one] using h 1 B (by simp) hB
  · intro h A B hA hB
    have hAi : IsUnit A⁻¹.det := by
      have e := congrArg Matrix.det (Matrix.mul_nonsing_inv A hA)
      rw [Matrix.det_mul, Matrix.det_one] at e
      exact IsUnit.of_mul_eq_one_right A.det e
    have unit_mul (X : Mat R) (u : IsUnit X.det) : IsUnit (X * A⁻¹).det := by
      rw [Matrix.det_mul]
      exact u.mul hAi
    obtain ⟨M, hM, good⟩ := h (B * A⁻¹) (unit_mul B hB)
    refine ⟨M, hM, ?_⟩
    intro C hC v
    obtain ⟨b, hb, hv, c, hc⟩ := good (C * A⁻¹) (unit_mul C hC) v
    refine ⟨b, hb, hv, c, fun i => ?_⟩
    have u := hc i
    rw [← ringColumn_one, ← Matrix.mul_nonsing_inv A hA, ← ringColumn_mul, Matrix.det_mul] at u
    exact ((Commute.all _ _).isUnit_mul_iff.mp u).1

open IsLocalRing in
theorem full_local_exact_veto_thresholds (R : Type*) [CommRing R] [IsLocalRing R] :
    (Cubic (ResidueField R) →
      IsLeast {m | FullUnitGame R PermSurvives m} 2 ∧
      IsLeast {m | FullUnitGame R CellSurvives m} 2) ∧
    (¬ Cubic (ResidueField R) →
      IsLeast {m | FullUnitGame R PermSurvives m} 5 ∧
      IsLeast {m | FullUnitGame R CellSurvives m} 6) := by
  simp_rw [fullUnitGame_iff]
  exact local_ring_exact_veto_thresholds R

theorem full_nonlocal_no_veto_game (R : Type*) [CommRing R] [Nontrivial R]
    (hn : ¬ IsLocalRing R) (m : ℕ) :
    ¬ FullUnitGame R PermSurvives m ∧ ¬ FullUnitGame R CellSurvives m := by
  simp_rw [fullUnitGame_iff]
  exact nonlocal_no_veto_game R hn m

end PrimeRota.Three

#print axioms PrimeRota.Three.unitGame_transfer
#print axioms PrimeRota.Three.local_ring_exact_veto_thresholds

#print axioms PrimeRota.Three.nonlocal_no_veto_game
#print axioms PrimeRota.Three.fullUnitGame_iff

#print axioms PrimeRota.Three.full_local_exact_veto_thresholds
#print axioms PrimeRota.Three.full_nonlocal_no_veto_game
