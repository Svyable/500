import Mathlib.LinearAlgebra.Determinant
import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Determinants of projected Frobenius operators

An invariant-space Euler factor can be computed in the entire representation
by first applying the Reynolds projection. This is a local linear-algebra
bridge for the Artin holomorphy source, not a proof of global continuation.
Mathematical provenance: OpenAI, family 387, commit
0364b3e06d1c3b91010358658966a9ae79491f15, Apache-2.0;
BSD/P1/P1Main and BSDSpec/Artin/ComparatorBridge.
-/

noncomputable section

namespace ProjectedFrobenius

section Linear

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- The determinant of the full operator obtained by projecting onto an
invariant subspace equals the determinant on that subspace. No preservation
of the projection kernel by the original operator is required. -/
theorem det_projected (S : Submodule k V) (P F : Module.End k V)
    (hP : LinearMap.IsProj S P) (hF : S ≤ S.comap F) (z : k) :
    LinearMap.det (1 - z • (F.comp P)) =
      LinearMap.det (1 - z • F.restrict hF) := by
  let T : Module.End k V := 1 - z • (F.comp P)
  have hT : S ≤ S.comap T := by
    intro x hx
    change x - z • F (P x) ∈ S
    exact S.sub_mem hx (S.smul_mem z (hF (hP.map_mem x)))
  have hr : T.restrict hT = 1 - z • F.restrict hF := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change x.val - z • F (P x.val) = x.val - z • F x.val
    rw [hP.map_id _ x.property]
  have hq : S.mapQ S T hT = 1 := by
    apply LinearMap.ext
    intro y
    refine Submodule.Quotient.induction_on S y ?_
    intro x
    rw [Submodule.mapQ_apply]
    change (Submodule.Quotient.mk (x - z • F (P x)) : V ⧸ S) =
      Submodule.Quotient.mk x
    have hz : (Submodule.Quotient.mk (z • F (P x)) : V ⧸ S) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (S.smul_mem z (hF (hP.map_mem x)))
    rw [Submodule.Quotient.mk_sub, hz, sub_zero]
  change T.det = _
  rw [LinearMap.det_eq_det_mul_det S T hT, hr, hq]
  simp

end Linear

section Coset

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (H : Subgroup G)
  [Fintype H] [Invertible (Fintype.card H : k)]

/-- The average of the representation over the left coset `gH`,
parameterized bijectively by the elements of the finite subgroup. -/
def cosetAverage (g : G) : Module.End k V :=
  ⅟(Fintype.card H : k) • ∑ h : H, ρ (g * (h : G))

/-- The actual coset average is the representation of the coset representative
composed with the native Reynolds projection. -/
theorem cosetAverage_eq (g : G) :
    cosetAverage ρ H g = (ρ g).comp (Representation.averageMap (ρ.comp H.subtype)) := by
  have hmean : (Representation.averageMap (ρ.comp H.subtype)) =
      ⅟(Fintype.card H : k) • ∑ h : H, ρ (h : G) := by
    simp [Representation.averageMap, GroupAlgebra.average]
  rw [hmean]
  apply LinearMap.ext
  intro x
  simp only [cosetAverage, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, map_smul, map_sum, map_mul, mul_apply_eq_comp]

omit [Invertible (Fintype.card H : k)] [Fintype H] in
/-- A representative normalizing the subgroup in the indicated direction
preserves its invariant subspace. -/
theorem preserves_invariants (g : G)
    (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ H) :
    ∀ x ∈ Representation.invariants (ρ.comp H.subtype),
      ρ g x ∈ Representation.invariants (ρ.comp H.subtype) := by
  intro x hx
  change ρ g x ∈ (Representation.invariants (ρ.comp H.subtype))
  intro h
  have he := hx ⟨g⁻¹ * (h : G) * g, hg h h.property⟩
  change ρ (g⁻¹ * (h : G) * g) x = x at he
  change ρ (h : G) (ρ g x) = ρ g x
  calc
    ρ (h : G) (ρ g x) = ρ ((h : G) * g) x := by rw [map_mul, mul_apply_eq_comp]
    _ = ρ (g * (g⁻¹ * (h : G) * g)) x := by simp [mul_assoc]
    _ = ρ g (ρ (g⁻¹ * (h : G) * g) x) := by rw [map_mul, mul_apply_eq_comp]
    _ = ρ g x := congrArg (ρ g) he

variable [FiniteDimensional k V]

/-- Local Euler denominator using the full-space coset average equals the
denominator on subgroup invariants. This applies to the arithmetic Frobenius
coset of a finite decomposition group with its inertia subgroup. -/
theorem det_cosetAverage (g : G)
    (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ H) (z : k) :
    LinearMap.det (1 - z • cosetAverage ρ H g) =
      LinearMap.det (1 - z • (ρ g).restrict (preserves_invariants ρ H g hg)) := by
  rw [cosetAverage_eq]
  exact det_projected _ _ _ (Representation.isProj_averageMap (ρ.comp H.subtype))
    (preserves_invariants ρ H g hg) z

/-- The comparison also transports the reciprocals, with no separate
nonzero-denominator premise. -/
theorem local_factor (g : G)
    (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ H) (z : k) :
    (LinearMap.det (1 - z • cosetAverage ρ H g))⁻¹ =
      (LinearMap.det (1 - z • (ρ g).restrict (preserves_invariants ρ H g hg)))⁻¹ :=
  congrArg Inv.inv (det_cosetAverage ρ H g hg z)

end Coset

section Controls

/-- The projection kernel can fail invariance: the second column of F is
(1,3), yet the projected determinant on the first axis is exactly -1. -/
theorem kernel_not_needed :
    let P : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 0]
    let F : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 0, 3]
    F 0 1 ≠ 0 ∧ (1 - F * P).det = -1 := by
  norm_num [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- The swap sends the selected first axis outside itself; an unprojected
restriction is then not an endomorphism of that axis. -/
theorem invariant_needed :
    let F : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
    F 1 0 ≠ 0 := by decide

/-- A multiple of a projection need not act as identity on its range.
Using it in the determinant can disagree with the true restricted factor
(whose value here is zero). -/
theorem wrong_projection :
    let P : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 0]
    (1 - P).det ≠ (0 : ℤ) := by
  norm_num [Matrix.det_fin_two]

end Controls
end ProjectedFrobenius

#print axioms ProjectedFrobenius.det_projected
#print axioms ProjectedFrobenius.cosetAverage_eq
#print axioms ProjectedFrobenius.preserves_invariants
#print axioms ProjectedFrobenius.det_cosetAverage
#print axioms ProjectedFrobenius.local_factor
#print axioms ProjectedFrobenius.kernel_not_needed
#print axioms ProjectedFrobenius.invariant_needed
#print axioms ProjectedFrobenius.wrong_projection
