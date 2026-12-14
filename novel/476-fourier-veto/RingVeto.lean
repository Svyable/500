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

end PrimeRota.Three

#print axioms PrimeRota.Three.unitGame_transfer
#print axioms PrimeRota.Three.local_ring_exact_veto_thresholds
