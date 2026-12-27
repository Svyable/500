import ProjectedFrobenius
import Mathlib.RingTheory.Frobenius
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Ideal.Basic

/-!
# Arithmetic Frobenius cosets and the local determinant

The native residue-congruence predicate singles out exactly one inertia
coset. In particular a finite average over *all* arithmetic Frobenius
elements is the Reynolds-composed operation, not a choice of one
representative on the whole representation.

The endpoint specializes to the exact finite local average in Formal
Conjectures PR 8059, ArtinHolomorphyConjecture. Mathematical provenance:
OpenAI family 387 (Apache-2.0, 0364b3e06d1c3b91010358658966a9ae79491f15).
No global continuation assertion is made.
-/

noncomputable section
open scoped Classical

namespace ArithmeticFrobenius

section RingAction

variable {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Group G] [MulSemiringAction G S] [SMulCommClass G R S]
  (Q : Ideal S) [Q.IsPrime]

/-- A native arithmetic Frobenius preserves membership of its prime ideal. -/
theorem stable_mem (g : G) (hg : IsArithFrobAt R g Q) (x : S) :
    g • x ∈ Q ↔ x ∈ Q := by
  change x ∈ Q.comap (MulSemiringAction.toAlgHom R S g) ↔ x ∈ Q
  rw [AlgHom.IsArithFrobAt.comap_eq hg]

/-- All arithmetic Frobenius elements at this prime comprise exactly the
coset of its native inertia subgroup, with no additional choice premise. -/
theorem frob_mul_iff (g : G) (hg : IsArithFrobAt R g Q) (h : G) :
    IsArithFrobAt R (g * h) Q ↔ h ∈ Q.inertia G := by
  constructor
  · intro hh
    apply Ideal.mem_inertia.mpr
    intro x
    apply (stable_mem Q g hg (h • x - x)).mp
    rw [smul_sub, ← mul_smul]
    have h1 : (g * h) • x - x ^ Nat.card (R ⧸ Q.under R) ∈ Q := hh x
    have h2 : g • x - x ^ Nat.card (R ⧸ Q.under R) ∈ Q := hg x
    convert Q.sub_mem h1 h2 using 1 <;> ring
  · intro hh x
    change (g * h) • x - x ^ Nat.card (R ⧸ Q.under R) ∈ Q
    have h1 := (stable_mem Q g hg (h • x - x)).mpr (Ideal.mem_inertia.mp hh x)
    rw [smul_sub, ← mul_smul] at h1
    have h2 : g • x - x ^ Nat.card (R ⧸ Q.under R) ∈ Q := hg x
    convert Q.add_mem h1 h2 using 1 <;> ring

/-- The representative normalizes the inertia subgroup in the direction
needed for preservation of subgroup invariants. -/
theorem frob_normalizes (g : G) (hg : IsArithFrobAt R g Q) :
    ∀ h ∈ Q.inertia G, g⁻¹ * h * g ∈ Q.inertia G := by
  intro h hh
  apply Ideal.mem_inertia.mpr
  intro x
  apply (stable_mem Q g hg _).mp
  rw [smul_sub, ← mul_smul, show g * (g⁻¹ * h * g) = h * g by simp [mul_assoc],
    mul_smul]
  exact Ideal.mem_inertia.mp hh (g • x)

/-- A finite coset is enumerated by the left multiplication embedding. -/
def cosetEmbedding (g : G) : (Q.inertia G) ↪ G :=
  ⟨fun h => g * (h : G), fun _ _ h => Subtype.ext (mul_left_cancel h)⟩

variable [Fintype G] [Fintype (Q.inertia G)]

/-- The complete set of arithmetic Frobenius elements, as used in the FC
finite local Euler factor. -/
def frobSet : Finset G :=
  Finset.univ.filter fun g => IsArithFrobAt R g Q

/-- Exact finite enumeration: no missing or repeated coset elements. -/
theorem frobSet_eq (g : G) (hg : IsArithFrobAt R g Q) :
    frobSet (R := R) (G := G) Q =
      Finset.univ.map (cosetEmbedding Q g) := by
  ext σ
  simp only [frobSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro hσ
    let h : Q.inertia G :=
      ⟨g⁻¹ * σ, (frob_mul_iff Q g hg _).mp (by simpa [mul_assoc] using hσ)⟩
    exact ⟨h, by simp [cosetEmbedding, h, mul_assoc]⟩
  · rintro ⟨h, rfl⟩
    exact (frob_mul_iff Q g hg _).mpr h.property

/-- Its exact cardinality is the inertia order, even at ramified primes. -/
theorem frobSet_card (g : G) (hg : IsArithFrobAt R g Q) :
    (frobSet (R := R) (G := G) Q).card = Fintype.card (Q.inertia G) := by
  rw [frobSet_eq Q g hg, Finset.card_map, Finset.card_univ]

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- Direct full-space average over all arithmetic Frobenius elements. -/
def frobAverage : Module.End k V :=
  ((frobSet (R := R) (G := G) Q).card : k)⁻¹ •
    ∑ g ∈ frobSet (R := R) (G := G) Q, ρ g

variable [Invertible (Fintype.card (Q.inertia G) : k)]

/-- The residue-congruence average is exactly the actual coset average of
the preceding finite determinant theorem. -/
theorem frobAverage_eq (g : G) (hg : IsArithFrobAt R g Q) :
    frobAverage (R := R) Q ρ =
      ProjectedFrobenius.cosetAverage ρ (Q.inertia G) g := by
  rw [frobAverage, frobSet_eq Q g hg, Finset.card_map, Finset.card_univ,
    Finset.sum_map, ProjectedFrobenius.cosetAverage]
  simp [cosetEmbedding, invOf_eq_inv]

variable [FiniteDimensional k V]

/-- The actual arithmetic Frobenius average has exactly the invariant-space
Euler determinant, for arbitrary scalar z. -/
theorem frobFactor (g : G) (hg : IsArithFrobAt R g Q) (z : k) :
    (LinearMap.det (1 - z • frobAverage (R := R) Q ρ))⁻¹ =
      (LinearMap.det (1 - z • (ρ g).restrict
        (ProjectedFrobenius.preserves_invariants ρ (Q.inertia G) g
          (frob_normalizes Q g hg))))⁻¹ := by
  rw [frobAverage_eq Q ρ g hg]
  exact ProjectedFrobenius.local_factor ρ (Q.inertia G) g (frob_normalizes Q g hg) z

end RingAction

section NumberFields

open NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L]

/-- The native group-action congruence is exactly the ring-of-integers
algebra-hom congruence used by the FC statement. -/
theorem mapAlgEquiv_frob_iff (g : L ≃ₐ[K] L) (Q : Ideal (𝓞 L)) :
    (RingOfIntegers.mapAlgEquiv g).toAlgHom.IsArithFrobAt Q ↔
      IsArithFrobAt (𝓞 K) g Q := by
  rfl

variable [IsGalois K L]

/-- An actual nonzero number-field prime always has an arithmetic
Frobenius in the finite relative Galois group. -/
theorem finite_frob_exists
    (P : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :
    ∃ g : L ≃ₐ[K] L, IsArithFrobAt (𝓞 K) g P.asIdeal := by
  haveI : Finite ((𝓞 L) ⧸ P.asIdeal) :=
    Ideal.finiteQuotientOfFreeOfNeBot P.asIdeal P.ne_bot
  haveI : IsGaloisGroup (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ K L
  exact IsArithFrobAt.exists_of_isInvariant _ _ _

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (L ≃ₐ[K] L) V)
  (P : IsDedekindDomain.HeightOneSpectrum (𝓞 L))

/-- The finite average of exactly the algebra-hom Frobenius predicate in
FC #8059; no separate abstract distribution of Frobenius is introduced. -/
def fcAverage : Module.End ℂ V :=
  let T := Finset.univ.filter fun g : L ≃ₐ[K] L =>
    (RingOfIntegers.mapAlgEquiv g).toAlgHom.IsArithFrobAt P.asIdeal
  ((T.card : ℂ)⁻¹) • ∑ g ∈ T, ρ g

/-- Direct equality between the FC local average formula and the native
arithmetic Frobenius average. -/
theorem fcAverage_eq :
    fcAverage ρ P = frobAverage (R := 𝓞 K) P.asIdeal ρ := by
  unfold fcAverage frobAverage frobSet
  simp only [mapAlgEquiv_frob_iff]

variable [FiniteDimensional ℂ V]

/-- The exact FC local average yields an invariant-space determinant for
*some actual arithmetic Frobenius*, with all scalar parameters at once. -/
theorem fcLocalFactor :
    ∃ g : L ≃ₐ[K] L, ∃ hg : IsArithFrobAt (𝓞 K) g P.asIdeal,
      ∀ z : ℂ, (LinearMap.det (1 - z • fcAverage ρ P))⁻¹ =
        (LinearMap.det (1 - z • (ρ g).restrict
          (ProjectedFrobenius.preserves_invariants ρ
            (P.asIdeal.inertia (L ≃ₐ[K] L)) g (frob_normalizes P.asIdeal g hg))))⁻¹ := by
  obtain ⟨g, hg⟩ := finite_frob_exists (K := K) P
  letI : Invertible (Fintype.card (P.asIdeal.inertia (L ≃ₐ[K] L)) : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  refine ⟨g, hg, fun z => ?_⟩
  rw [fcAverage_eq]
  exact frobFactor P.asIdeal ρ g hg z

end NumberFields

end ArithmeticFrobenius

#print axioms ArithmeticFrobenius.stable_mem
#print axioms ArithmeticFrobenius.frob_mul_iff
#print axioms ArithmeticFrobenius.frob_normalizes
#print axioms ArithmeticFrobenius.frobSet_eq
#print axioms ArithmeticFrobenius.frobSet_card
#print axioms ArithmeticFrobenius.frobAverage_eq
#print axioms ArithmeticFrobenius.frobFactor
#print axioms ArithmeticFrobenius.mapAlgEquiv_frob_iff
#print axioms ArithmeticFrobenius.finite_frob_exists
#print axioms ArithmeticFrobenius.fcAverage_eq
#print axioms ArithmeticFrobenius.fcLocalFactor
