import Cubes
import RingRota

namespace PrimeRota.Rings
open Matrix Equiv Finset Three Function
local notation "J" => Fin 3
variable {K : Type*} [Field K] {R : Type*} [CommRing R]

def rows (A B C : Mat R) (i j k : J) : Mat R :=
  Matrix.of ![A i,B j,C k]

def Veto (R : Type*) [CommRing R] : Prop :=
  ∀ A B : Mat R, IsUnit A.det → IsUnit B.det → ∀ i k : J,
    ∃ b : Perm J, b i ≠ k ∧ ∀ C : Mat R, IsUnit C.det →
      ∃ c : Perm J, ∀ j, IsUnit (rows A B C j (b j) (c j)).det

lemma std (B C : Mat K) (i j k : J) :
    (rows 1 B C i j k).det = cross B C i j k := by
  rw [det_fin_three]
  fin_cases i <;> simp [rows,cross,Matrix.one_apply]; ring

lemma field_veto (hc : Cubic K) : Veto K := by
  intro A B ha hb i k
  have u := mul_nonsing_inv A ha
  have h : IsUnit A⁻¹.det := by
    have t := congrArg Matrix.det u
    rw [det_mul,det_one] at t
    exact (IsUnit.mul_iff.mp (t.symm ▸ isUnit_one : IsUnit (A.det * A⁻¹.det))).2
  have ok (M : Mat K) (m : IsUnit M.det) : (M * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    exact (m.mul h).ne_zero
  obtain ⟨b,ne,n⟩ := avoid hc _ (ok B hb) i k
  refine ⟨b,ne,?_⟩
  intro C hC
  obtain ⟨c,good⟩ := finish_safe _ _ _ n (ok C hC)
  refine ⟨c,fun j => ?_⟩
  have eq : rows A B C j (b j) (c j) * A⁻¹ =
      rows (A * A⁻¹) (B * A⁻¹) (C * A⁻¹) j (b j) (c j) := by
    ext r s
    fin_cases r <;> rfl
  have t := congrArg Matrix.det eq
  rw [det_mul,u,std] at t
  exact (IsUnit.mul_iff.mp (isUnit_iff_ne_zero.mpr (t.symm ▸ good j :
    (rows A B C j (b j) (c j)).det * A⁻¹.det ≠ 0))).1

lemma online_of_veto (h : Veto R) : Online J R := by
  unfold Online
  rw [show Fintype.card J = 3 by decide,Game]
  intro x _ A ha
  refine ⟨1,?_⟩
  rw [Game]
  intro y fresh B hb
  obtain ⟨b,_,win⟩ := h A B ha hb 0 0
  refine ⟨b,?_⟩
  rw [Game]
  intro z last C hC
  obtain ⟨c,g⟩ := win C hC
  refine ⟨c,?_⟩
  rw [Game]
  simp at fresh last
  have inj : Injective ![x,y,z] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> grind
  let e := Equiv.ofBijective ![x,y,z] ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  constructor
  · ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    fin_cases j <;> simp [e]
  intro j
  let M := column (update (update (update (fun _ => 1) x A) y B) z C)
    (update (update (update (fun _ => 1) x 1) y b) z c) j
  have eq : Mᵀ.submatrix e id = rows A B C j (b j) (c j) := by
    ext r s
    fin_cases r <;> simp [e,M,rows,column,Function.swap,Ne.symm fresh,Ne.symm last.1,Ne.symm last.2]
  have t := g j
  rw [← eq,det_permute,det_transpose] at t
  exact (IsUnit.mul_iff.mp t).2

theorem online_cubic (h : Online J K) : Cubic K := by
  by_contra hc
  obtain ⟨B,hb,lose⟩ := trap hc
  unfold Online at h
  rw [show Fintype.card J = 3 by decide,Game] at h
  obtain ⟨a,g⟩ := h 0 (by simp) 1 (by simp)
  rw [Game] at g
  obtain ⟨b,t⟩ := g 1 (by simp) B (isUnit_iff_ne_zero.mpr hb)
  rw [Game] at t
  obtain ⟨C,hC,f⟩ := lose (a.symm.trans b)
  obtain ⟨c,u⟩ := t 2 (by decide) C (isUnit_iff_ne_zero.mpr hC)
  rw [Game] at u
  apply f (a.symm.trans c)
  intro i
  have nz := u.2 (a.symm i)
  rw [← Matrix.det_transpose] at nz
  rw [← std]
  have e : (column (update (update (update (fun _ => 1) (0:J) 1) 1 B) 2 C)
      (update (update (update (fun _ => 1) 0 a) 1 b) 2 c) (a.symm i))ᵀ =
      rows 1 B C i ((a.symm.trans b) i) ((a.symm.trans c) i) := by
    ext r s
    fin_cases r <;> simp [column,rows]
  rw [e] at nz
  exact nz.ne_zero

lemma veto_pull (f : R →+* K) (detect : ∀ a, IsUnit a ↔ f a ≠ 0) (h : Veto K) :
    Veto R := by
  have unit (M : Mat R) : IsUnit M.det ↔ IsUnit (f.mapMatrix M).det := by
    rw [detect,f.map_det,isUnit_iff_ne_zero]
  intro A B ha hb i k
  obtain ⟨b,ne,t⟩ := h _ _ ((unit A).mp ha) ((unit B).mp hb) i k
  refine ⟨b,ne,?_⟩
  intro C hC
  obtain ⟨c,w⟩ := t _ ((unit C).mp hC)
  refine ⟨c,fun j => (unit _).mpr ?_⟩
  have e : f.mapMatrix (rows A B C j (b j) (c j)) =
      rows (f.mapMatrix A) (f.mapMatrix B) (f.mapMatrix C) j (b j) (c j) := by
    ext r s
    fin_cases r <;> rfl
  rw [e]
  exact w j

/-- Two exclusions in the first column already suffice to defeat the player. -/
theorem two_cells [Nontrivial R] (b c : Perm J) (x : b 0 ≠ 1) (y : b 0 ≠ 2) :
    ¬ IsUnit (rows (1 : Mat R) 1 1 0 (b 0) (c 0)).det := by
  have e : b 0 = 0 := by omega
  rw [e,det_fin_three]
  simp [rows, Matrix.one_apply]

open IsLocalRing

/-- Exact rank-three test for immediate play, including mixed characteristic. -/
theorem rank3_online [Nontrivial R] :
    Online J R ↔ ∃ loc : IsLocalRing R, letI := loc; Cubic (ResidueField R) := by
  constructor
  · intro win
    obtain ⟨loc,h⟩ := online_iff.mp win
    let _ := loc
    exact ⟨loc,online_cubic h⟩
  · rintro ⟨loc,h⟩
    let _ := loc
    exact online_residue.mpr (online_of_veto (field_veto h))

/-- A single forbidden vector-column pair after the second input costs nothing. -/
theorem rank3_veto [Nontrivial R] : Veto R ↔ Online J R := by
  refine ⟨online_of_veto,?_⟩
  intro win
  obtain ⟨loc,h⟩ := rank3_online.mp win
  let _ := loc
  exact veto_pull (residue R) (fun a => (residue_ne_zero_iff_isUnit a).symm) (field_veto h)

end PrimeRota.Rings

#print axioms PrimeRota.Rings.rank3_online
#print axioms PrimeRota.Rings.rank3_veto
#print axioms PrimeRota.Rings.two_cells
