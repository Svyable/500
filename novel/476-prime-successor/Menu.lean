import Flexible
import VetoThree

namespace PrimeRota.Rings
open Matrix Equiv Finset Three
local notation "J" => Fin 3
variable {K : Type*} [Field K] {R : Type*} [CommRing R]

def Completes (A B C : Mat R) (b : Perm J) :=
  ∃ c : Perm J, ∀ j, IsUnit (rows A B C j (b j) (c j)).det

/-- Either commit immediately avoiding a specified pair, or retain any four choices. -/
def Options (R : Type*) [CommRing R] : Prop :=
  ∀ A B : Mat R, IsUnit A.det → IsUnit B.det →
    (∀ i k : J, ∃ b : Perm J, b i ≠ k ∧ ∀ C : Mat R, IsUnit C.det → Completes A B C b) ∨
    (∀ C : Mat R, IsUnit C.det → ∀ P : Perm J → Prop, ∀ [DecidablePred P],
      3 < Fintype.card {b // P b} → ∃ b, P b ∧ Completes A B C b)

theorem field_options : Options K := by
  intro A B ha hb
  have u := mul_nonsing_inv A ha
  have h : IsUnit A⁻¹.det := by
    have t := congrArg Matrix.det u
    rw [det_mul,det_one] at t
    exact (IsUnit.mul_iff.mp (t.symm ▸ isUnit_one : IsUnit (A.det * A⁻¹.det))).2
  have ok (M : Mat K) (m : IsUnit M.det) : (M * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    exact (m.mul h).ne_zero
  have convertWorks (C : Mat K) (b : Perm J) (w : Works (B * A⁻¹) (C * A⁻¹) b) :
      Completes A B C b := by
    obtain ⟨c,g⟩ := w
    refine ⟨c,fun j => ?_⟩
    have eq : rows A B C j (b j) (c j) * A⁻¹ =
        rows (A * A⁻¹) (B * A⁻¹) (C * A⁻¹) j (b j) (c j) := by
      ext r s
      fin_cases r <;> rfl
    have t := congrArg Matrix.det eq
    rw [det_mul,u,std] at t
    exact (IsUnit.mul_iff.mp (isUnit_iff_ne_zero.mpr (t.symm ▸ g j :
      (rows A B C j (b j) (c j)).det * A⁻¹.det ≠ 0))).1
  by_cases s : ∀ b, (normals (B * A⁻¹) b).det = 0
  · right
    intro C hc P dec size
    obtain ⟨b,p,w⟩ := four _ _ (ok B hb) (ok C hc) s P size
    exact ⟨b,p,convertWorks C b w⟩
  left
  intro i k
  by_contra! bad
  apply s
  intro b
  by_cases e : b i = k
  · subst k
    have sing (r : Perm J) (ne : r i ≠ b i) : (normals (B * A⁻¹) r).det = 0 := by
      obtain ⟨C,hc,n⟩ := bad r ne
      exact not_not.mp fun hn => n (convertWorks C r (finish_safe _ _ _ hn (ok C hc)))
    have a := balanced _ _ (sing ((Equiv.addRight (1:J)).trans b)
      (b.injective.ne (show i + 1 ≠ i by simp)))
    have d := balanced _ _ (sing ((Equiv.addRight (2:J)).trans b)
      (b.injective.ne (show i + 2 ≠ i by simp)))
    simp at a d
    simp [normals,det_fin_three]
    grind
  obtain ⟨C,hc,n⟩ := bad b e
  exact not_not.mp fun hn => n (convertWorks C b (finish_safe _ _ _ hn (ok C hc)))

lemma options_pull (f : R →+* K) (detect : ∀ a, IsUnit a ↔ f a ≠ 0) : Options R := by
  have unit (M : Mat R) : IsUnit M.det ↔ IsUnit (f.mapMatrix M).det := by
    rw [detect,f.map_det,isUnit_iff_ne_zero]
  intro A B ha hb
  have liftC (C : Mat R) (b : Perm J)
      (w : Completes (f.mapMatrix A) (f.mapMatrix B) (f.mapMatrix C) b) :
      Completes A B C b := by
    obtain ⟨c,g⟩ := w
    refine ⟨c,fun j => (unit _).mpr ?_⟩
    have e : f.mapMatrix (rows A B C j (b j) (c j)) =
        rows (f.mapMatrix A) (f.mapMatrix B) (f.mapMatrix C) j (b j) (c j) := by
      ext r s
      fin_cases r <;> rfl
    rw [e]
    exact g j
  rcases field_options _ _ ((unit A).mp ha) ((unit B).mp hb) with t|t
  · left
    intro i k
    obtain ⟨b,ne,g⟩ := t i k
    exact ⟨b,ne,fun C hc => liftC C b (g _ ((unit C).mp hc))⟩
  right
  intro C hc P dec size
  obtain ⟨b,p,w⟩ := t _ ((unit C).mp hc) P size
  exact ⟨b,p,liftC C b w⟩

def OfflineVeto (R : Type*) [CommRing R] : Prop :=
  ∀ A B C : Mat R, IsUnit A.det → IsUnit B.det → IsUnit C.det →
    ∀ i k : J, ∃ b : Perm J, b i ≠ k ∧ Completes A B C b

lemma Options.veto (h : Options R) : OfflineVeto R := by
  intro A B C ha hb hc i k
  rcases h A B ha hb with t|t
  · obtain ⟨b,ne,w⟩ := t i k
    exact ⟨b,ne,w C hc⟩
  apply t C hc (fun b => b i ≠ k)
  fin_cases i <;> fin_cases k <;> decide

lemma OfflineVeto.offline (h : OfflineVeto R) : Offline J R := by
  intro B hb
  obtain ⟨b,_,c,g⟩ := h _ _ _ (hb 0) (hb 1) (hb 2) 0 0
  refine ⟨![1,b,c],fun j => ?_⟩
  rw [← Matrix.det_transpose]
  have e : (column B ![1,b,c] j)ᵀ = rows (B 0) (B 1) (B 2) j (b j) (c j) := by
    ext r s
    fin_cases r <;> rfl
  rw [e]
  exact g j

open IsLocalRing

theorem offline_veto_iff [Nontrivial R] : OfflineVeto R ↔ IsLocalRing R := by
  refine ⟨fun h => h.offline.localRing (x := 0) (y := 1) (by decide),?_⟩
  intro loc
  let _ := loc
  exact (options_pull (residue R) (fun a => (residue_ne_zero_iff_isUnit a).symm)).veto

theorem options_iff [Nontrivial R] : Options R ↔ IsLocalRing R := by
  refine ⟨fun h => offline_veto_iff.mp h.veto,?_⟩
  intro loc
  let _ := loc
  exact options_pull (residue R) (fun a => (residue_ne_zero_iff_isUnit a).symm)

end PrimeRota.Rings
#print axioms PrimeRota.Rings.offline_veto_iff
#print axioms PrimeRota.Rings.options_iff
