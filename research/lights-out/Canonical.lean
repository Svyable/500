import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open Matrix
namespace Svyable.LightsOut

section
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
abbrev Form (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] :=
  V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2

private theorem binary (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem cancel_pair (a : ZMod 2) : a + a = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, h, zero_mul]

/-- In characteristic two the self-pairing of a symmetric form is linear over F₂. -/
def selfPairing (B : Form V) (hB : ∀ x y, B x y = B y x) : Module.Dual (ZMod 2) V where
  toFun x := B x x
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply, hB y x, add_assoc]
    rw [← add_assoc (B x y) (B x y), cancel_pair, zero_add]
  map_smul' a x := by
    rcases binary a with rfl | rfl <;> simp

/-- The self-pairing is represented by a vector, even when the form is degenerate. -/
theorem exists_canonical [FiniteDimensional (ZMod 2) V]
    (B : Form V) (hB : ∀ x y, B x y = B y x) :
    ∃ c, ∀ y, B y c = B y y := by
  have h : selfPairing B hB ∈ (LinearMap.ker B).dualAnnihilator := by
    refine (Submodule.mem_dualAnnihilator _).2 ?_
    intro x hx
    change B x x = 0
    rw [LinearMap.mem_ker.mp hx, LinearMap.zero_apply]
  rw [LinearMap.dualAnnihilator_ker_eq_range_flip] at h
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun y => LinearMap.congr_fun hc y⟩

/-- A single rank-one correction removes all self-pairings. -/
theorem correction_alternates (B : Form V) (y : V) :
    B y y + B y y * B y y = 0 := by
  rcases binary (B y y) with h | h <;> rw [h] <;> decide

/-- Membership in the corrected radical is a one-vector shift test. -/
theorem correction_radical_iff (B : Form V) (c y : V)
    (hc : ∀ z, B c z = B z z) :
    (∀ z, B y z + B y y * B z z = 0) ↔
      (∀ z, B (y + B y y • c) z = 0) := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hc]

/-- All representatives of the self-pairing have the same self-value. -/
theorem canonical_norm_independent (B : Form V) (hB : ∀ x y, B x y = B y x)
    (c e : V) (hc : ∀ z, B z c = B z z) (he : ∀ z, B z e = B z z) :
    B c c = B e e :=
  (he c).symm.trans ((hB c e).trans (hc e))

/-- The corrected radical is the old one with, at most, one extra coset. -/
theorem correction_radical_split (B : Form V) (hB : ∀ x y, B x y = B y x)
    (c y : V) (hc : ∀ z, B c z = B z z) :
    (∀ z, B y z + B y y * B z z = 0) ↔
      (∀ z, B y z = 0) ∨ (B c c = 1 ∧ ∀ z, B (y + c) z = 0) := by
  constructor
  · intro hy
    rcases binary (B y y) with hs | hs
    · exact Or.inl (fun z => by simpa only [hs, zero_mul, add_zero] using hy z)
    · refine Or.inr ⟨?_, ?_⟩
      · rcases binary (B c c) with h | h
        · exfalso
          have ht := hy c
          rw [hB y c, hc y, hs, h, mul_zero, add_zero] at ht
          exact one_ne_zero ht
        · exact h
      · simpa only [hs, one_smul] using (correction_radical_iff B c y hc).mp hy
  · rintro (hy | ⟨ht, hy⟩)
    · intro z
      rw [hy z, hy y, zero_mul, add_zero]
    · have hs : B y y = 1 := by
        have h := hy c
        simp only [map_add, LinearMap.add_apply, hB y c, hc y, ht] at h
        rcases binary (B y y) with hs | hs
        · simp only [hs, zero_add] at h
          exact (one_ne_zero h).elim
        · exact hs
      apply (correction_radical_iff B c y hc).mpr
      simpa only [hs, one_smul] using hy

end

/-- Minevich's diagonal theorem, stated directly as a matrix-vector equation. -/
theorem diagonal_reachable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod 2)) (hA : ∀ i j, A i j = A j i) :
    ∃ c, A *ᵥ c = fun i => A i i := by
  have hs : ∀ x y, A.toBilin' x y = A.toBilin' y x := by
    intro x y
    have hrow : x ᵥ* A = A *ᵥ x := by
      funext i
      change (∑ j, x j * A j i) = ∑ j, A i j * x j
      exact Finset.sum_congr rfl (fun j _ => by rw [hA j i, mul_comm])
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', Matrix.dotProduct_mulVec,
      hrow, dotProduct_comm]
  obtain ⟨c, hc⟩ := exists_canonical A.toBilin' hs
  refine ⟨c, funext fun i => ?_⟩
  have hi := hc (Pi.single i 1)
  rw [Matrix.toBilin'_single, Matrix.toBilin'_apply', single_dotProduct, one_mul] at hi
  exact hi

/-- All-on Lights Out on any finite symmetric board with self-switches. -/
theorem all_on {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod 2)) (hA : ∀ i j, A i j = A j i)
    (hdiag : ∀ i, A i i = 1) : ∃ c, A *ᵥ c = fun _ => 1 := by
  obtain ⟨c, hc⟩ := diagonal_reachable A hA
  exact ⟨c, hc.trans (funext hdiag)⟩

end Svyable.LightsOut

#print axioms Svyable.LightsOut.exists_canonical
#print axioms Svyable.LightsOut.diagonal_reachable
#print axioms Svyable.LightsOut.all_on
#print axioms Svyable.LightsOut.correction_alternates
#print axioms Svyable.LightsOut.correction_radical_iff
#print axioms Svyable.LightsOut.canonical_norm_independent
#print axioms Svyable.LightsOut.correction_radical_split
