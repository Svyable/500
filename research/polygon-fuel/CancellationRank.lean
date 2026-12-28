/-
Copyright 2026 Sven Hardy Benson
Licensed under Apache-2.0.
-/
module

public import PolygonFuel

@[expose] public section

/-!
# Exact post-cancellation support and finite rank saturation

A linear combination is admissible if the output has zero forbidden coordinates, after
all contributions have been summed. Restricting to individually admissible generator
columns can lose legal consequences.

Mathematical motivation: Yangcheng Li, *Finding Short Proofs with Clause Exchange across
Finite Fields* (2026), Lemma 2.1, p. 4, https://hexagonmath.org/pdf/2612.10300v1#page=4 .
The implementation independently derives elementary linear image and dimension identities,
then feeds the post-cancellation subspace update to the existing polygon-fuel rank theorem.
No clause derivability, proof search complexity, or novelty claim is made.
-/

namespace Svyable.CancellationRank

open Module

section LinearImage

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- All outputs admitted after the outside linear test is exactly zero. -/
def admittedImage (M : U →ₗ[K] V) (Q : V →ₗ[K] W) : Submodule K V :=
  (LinearMap.ker (Q.comp M)).map M

theorem mem_admittedImage (M : U →ₗ[K] V) (Q : V →ₗ[K] W) (y : V) :
    y ∈ admittedImage M Q ↔ ∃ x : U, Q (M x) = 0 ∧ M x = y := by
  rfl

/-- Cancellation before support restriction: this is the exact inside image. -/
theorem admittedImage_eq_intersection (M : U →ₗ[K] V) (Q : V →ₗ[K] W) :
    admittedImage M Q = LinearMap.range M ⊓ LinearMap.ker Q := by
  ext y
  rw [mem_admittedImage]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, hx⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, hx, rfl⟩

theorem admittedImage_le_kernel (M : U →ₗ[K] V) (Q : V →ₗ[K] W) :
    admittedImage M Q ≤ LinearMap.ker Q := by
  rw [admittedImage_eq_intersection]
  exact inf_le_right

/-- Restrict the outside test to the entire produced space. Rank-nullity charges
precisely the independent outside directions, not the number of offending columns. -/
theorem admittedRank_add_outsideRank [FiniteDimensional K U] [FiniteDimensional K V]
    (M : U →ₗ[K] V) (Q : V →ₗ[K] W) :
    finrank K (admittedImage M Q) + finrank K (LinearMap.range (Q.comp M)) =
      finrank K (LinearMap.range M) := by
  let A := Q.domRestrict (LinearMap.range M)
  have hr : LinearMap.range A = LinearMap.range (Q.comp M) := by
    ext w
    constructor
    · rintro ⟨⟨v, ⟨x, rfl⟩⟩, h⟩
      exact ⟨x, h⟩
    · rintro ⟨x, h⟩
      exact ⟨⟨M x, ⟨x, rfl⟩⟩, h⟩
  have hk : (LinearMap.ker A).map (LinearMap.range M).subtype =
      LinearMap.range M ⊓ LinearMap.ker Q := by
    ext v
    constructor
    · rintro ⟨⟨w, hw⟩, h, rfl⟩
      exact ⟨hw, h⟩
    · rintro ⟨hv, hq⟩
      exact ⟨⟨v, hv⟩, hq, rfl⟩
  have hd : finrank K (LinearMap.range M ⊓ LinearMap.ker Q : Submodule K V) =
      finrank K (LinearMap.ker A) := by
    rw [← hk, Submodule.finrank_map_subtype_eq]
  rw [admittedImage_eq_intersection, hd, ← hr, add_comm]
  exact A.finrank_range_add_finrank_ker

theorem admittedRank_eq [FiniteDimensional K U] [FiniteDimensional K V]
    (M : U →ₗ[K] V) (Q : V →ₗ[K] W) :
    finrank K (admittedImage M Q) =
      finrank K (LinearMap.range M) - finrank K (LinearMap.range (Q.comp M)) := by
  have h := admittedRank_add_outsideRank M Q
  omega

/-- For an idempotent projection, the allowed space is its range. -/
theorem projection_admittedImage (M : U →ₗ[K] V) (P : V →ₗ[K] V)
    (hP : P.comp P = P) :
    admittedImage M (LinearMap.id - P) = LinearMap.range M ⊓ LinearMap.range P := by
  rw [admittedImage_eq_intersection]
  have hk : LinearMap.ker (LinearMap.id - P) = LinearMap.range P := by
    ext v
    constructor
    · intro h
      change v - P v = 0 at h
      exact ⟨v, (sub_eq_zero.mp h).symm⟩
    · rintro ⟨x, rfl⟩
      change P x - P (P x) = 0
      have h := DFunLike.congr_fun hP x
      change P (P x) = P x at h
      exact sub_eq_zero.mpr h.symm
  rw [hk]

theorem projection_rank [FiniteDimensional K U] [FiniteDimensional K V]
    (M : U →ₗ[K] V) (P : V →ₗ[K] V) (hP : P.comp P = P) :
    finrank K (LinearMap.range M ⊓ LinearMap.range P : Submodule K V) =
      finrank K (LinearMap.range M) -
        finrank K (LinearMap.range ((LinearMap.id - P).comp M)) := by
  rw [← projection_admittedImage M P hP]
  exact admittedRank_eq M (LinearMap.id - P)

/-- For a chosen basis of the actual kernel, its images span every admitted output.
A solver may return any such basis; no independent-column assumption is needed. -/
theorem kernel_basis_images_span {ι : Type*}
    (M : U →ₗ[K] V) (Q : V →ₗ[K] W)
    (b : Basis ι K (LinearMap.ker (Q.comp M))) :
    Submodule.span K (Set.range fun i => M (b i : U)) = admittedImage M Q := by
  let T := M.domRestrict (LinearMap.ker (Q.comp M))
  have h := congrArg (Submodule.map T) b.span_eq
  rw [Submodule.map_span, Submodule.map_top, LinearMap.range_domRestrict] at h
  rw [← Set.range_comp] at h
  exact h

/-- Naive term-by-term pruning of the supplied generators, before cancellation. -/
def termwiseImage {ι : Type*} (M : U →ₗ[K] V) (Q : V →ₗ[K] W)
    (v : ι → U) : Submodule K V :=
  Submodule.span K {y | ∃ i, Q (M (v i)) = 0 ∧ M (v i) = y}

/-- It is always safe, but need not recover all legal combinations. -/
theorem termwise_le_admitted {ι : Type*} (M : U →ₗ[K] V) (Q : V →ₗ[K] W)
    (v : ι → U) : termwiseImage M Q v ≤ admittedImage M Q := by
  apply Submodule.span_le.mpr
  rintro y ⟨i, hi, rfl⟩
  exact (mem_admittedImage M Q _).mpr ⟨v i, hi, rfl⟩

end LinearImage

section Coordinates
variable {K ι U : Type*} [Field K] [AddCommGroup U] [Module K U]

/-- Native coordinate restriction to the outside rows. -/
def outsideMap (D : Set ι) : (ι → K) →ₗ[K] ({i // i ∉ D} → K) where
  toFun := fun x i => x i.1
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl

theorem outsideMap_zero_iff (D : Set ι) (x : ι → K) :
    outsideMap (K := K) D x = 0 ↔ ∀ i, i ∉ D → x i = 0 := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
  · intro h
    funext i
    exact h i.1 i.2

/-- Exact certificate in the coordinate-dictionary formulation. -/
theorem dictionary_mem_iff (D : Set ι) (M : U →ₗ[K] (ι → K)) (y : ι → K) :
    y ∈ admittedImage M (outsideMap D) ↔
      (∃ x : U, M x = y) ∧ (∀ i, i ∉ D → y i = 0) := by
  rw [admittedImage_eq_intersection]
  change (y ∈ LinearMap.range M ∧ outsideMap D y = 0) ↔ _
  rw [outsideMap_zero_iff]
  rfl

theorem dictionary_rank [Fintype ι] [DecidableEq ι] [FiniteDimensional K U]
    (D : Set ι) (M : U →ₗ[K] (ι → K)) :
    finrank K (admittedImage M (outsideMap D)) =
      finrank K (LinearMap.range M) - finrank K (LinearMap.range ((outsideMap D).comp M)) :=
  admittedRank_eq M (outsideMap D)

end Coordinates

section Saturation

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

/-- Start with a subspace, then add every permitted linear multiplier's admissible
outputs simultaneously. This is an abstract one-field linear saturation, not a
claim about a specific proof calculus or polynomial encoding. -/
def saturationStep (F : ι → V →ₗ[K] V) (Q : V →ₗ[K] W) (S : Submodule K V) :
    Submodule K V :=
  S ⊔ ⨆ h, admittedImage ((F h).domRestrict S) Q

/-- Membership of every legal multiplication from the current basis. -/
def Closed (F : ι → V →ₗ[K] V) (Q : V →ₗ[K] W) (S : Submodule K V) : Prop :=
  ∀ h x, x ∈ S → Q (F h x) = 0 → F h x ∈ S

theorem saturation_extensive (F : ι → V →ₗ[K] V) (Q : V →ₗ[K] W)
    (S : Submodule K V) : S ≤ saturationStep F Q S := le_sup_left

theorem saturation_allowed (F : ι → V →ₗ[K] V) (Q : V →ₗ[K] W)
    {S : Submodule K V} (hS : S ≤ LinearMap.ker Q) :
    saturationStep F Q S ≤ LinearMap.ker Q :=
  sup_le hS (iSup_le fun h => admittedImage_le_kernel ((F h).domRestrict S) Q)

theorem saturation_mono (F : ι → V →ₗ[K] V) (Q : V →ₗ[K] W) :
    Monotone (saturationStep F Q) := by
  intro S T hST
  apply sup_le
  · exact hST.trans (saturation_extensive F Q T)
  · apply iSup_le
    intro h y hy
    have hv := (mem_admittedImage ((F h).domRestrict S) Q y).mp hy
    obtain ⟨⟨x, hx⟩, hq, heq⟩ := hv
    have hy' : y ∈ admittedImage ((F h).domRestrict T) Q :=
      (mem_admittedImage ((F h).domRestrict T) Q y).mpr ⟨⟨x, hST hx⟩, hq, heq⟩
    have hinc : admittedImage ((F h).domRestrict T) Q ≤ saturationStep F Q T :=
      (le_iSup (fun h => admittedImage ((F h).domRestrict T) Q) h).trans le_sup_right
    exact hinc hy'

theorem saturation_fixed_iff (F : ι → V →ₗ[K] V) (Q : V →ₗ[K] W) (S : Submodule K V) :
    saturationStep F Q S = S ↔ Closed F Q S := by
  constructor
  · intro he h x hx hq
    have hy : F h x ∈ admittedImage ((F h).domRestrict S) Q :=
      (mem_admittedImage ((F h).domRestrict S) Q _).mpr ⟨⟨x, hx⟩, hq, rfl⟩
    have hinc : admittedImage ((F h).domRestrict S) Q ≤ saturationStep F Q S :=
      (le_iSup (fun h => admittedImage ((F h).domRestrict S) Q) h).trans le_sup_right
    exact he ▸ hinc hy
  · intro hC
    apply le_antisymm _ (saturation_extensive F Q S)
    apply sup_le le_rfl
    apply iSup_le
    intro h y hy
    obtain ⟨⟨x, hx⟩, hq, rfl⟩ :=
      (mem_admittedImage ((F h).domRestrict S) Q y).mp hy
    exact hC h x hx hq

theorem saturation_iter_allowed (F : ι → V →ₗ[K] V) (Q : V →ₗ[K] W)
    {S : Submodule K V} (hS : S ≤ LinearMap.ker Q) (n : ℕ) :
    ((saturationStep F Q)^[n]) S ≤ LinearMap.ker Q := by
  induction n with
  | zero => simpa using hS
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact saturation_allowed F Q ih

/-- Genuine reuse of the existing rank-budget stabilization endpoint: only the
remaining dimension of the dictionary space is relevant, even for enormous fuel. -/
theorem saturation_stabilizes [FiniteDimensional K V]
    (F : ι → V →ₗ[K] V) (Q : V →ₗ[K] W)
    {S : Submodule K V} (hS : S ≤ LinearMap.ker Q) :
    let n := finrank K (LinearMap.ker Q) - finrank K S
    saturationStep F Q (((saturationStep F Q)^[n]) S) = ((saturationStep F Q)^[n]) S := by
  dsimp only
  exact PolygonFuel.rank_budget_stabilizes (saturationStep F Q)
    (fun T : Submodule K V => finrank K T) S (finrank K (LinearMap.ker Q))
    (fun i => Submodule.finrank_mono (saturation_iter_allowed F Q hS i))
    (fun T hne => Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (saturation_extensive F Q T) hne.symm))

theorem saturation_iter_extensive (F : ι → V →ₗ[K] V) (Q : V →ₗ[K] W)
    (S : Submodule K V) (n : ℕ) : S ≤ ((saturationStep F Q)^[n]) S := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (saturation_extensive F Q _)

theorem saturation_iter_le_closed (F : ι → V →ₗ[K] V) (Q : V →ₗ[K] W)
    {S T : Submodule K V} (hST : S ≤ T) (hT : Closed F Q T) (n : ℕ) :
    ((saturationStep F Q)^[n]) S ≤ T := by
  induction n with
  | zero => exact hST
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ((saturation_mono F Q) ih).trans_eq ((saturation_fixed_iff F Q T).mpr hT)

/-- The bounded iteration produces the least space containing the initial space
and closed under the exact post-cancellation multiplication rule. -/
theorem saturation_least_closed [FiniteDimensional K V]
    (F : ι → V →ₗ[K] V) (Q : V →ₗ[K] W)
    {S : Submodule K V} (hS : S ≤ LinearMap.ker Q) :
    let n := finrank K (LinearMap.ker Q) - finrank K S
    let T := ((saturationStep F Q)^[n]) S
    S ≤ T ∧ T ≤ LinearMap.ker Q ∧ Closed F Q T ∧
      ∀ R : Submodule K V, S ≤ R → Closed F Q R → T ≤ R := by
  dsimp only
  exact ⟨saturation_iter_extensive F Q S _, saturation_iter_allowed F Q hS _,
    (saturation_fixed_iff F Q _).mp (saturation_stabilizes F Q hS),
    fun _ hSR hR => saturation_iter_le_closed F Q hSR hR _⟩

end Saturation

section Controls

abbrev F2 := ZMod 2
abbrev V2 := Fin 2 → F2

/-- Two offending columns whose outside row cancels over the binary field. -/
def controlMatrix : Matrix (Fin 2) (Fin 2) F2 := !![1, 0; 1, 1]

def controlMap : V2 →ₗ[F2] V2 := controlMatrix.mulVecLin

def controlOutside : V2 →ₗ[F2] F2 := LinearMap.proj 1

def controlColumns (i : Fin 2) : V2 := Pi.single i 1

theorem each_column_forbidden : ∀ i : Fin 2,
    controlOutside (controlMap (controlColumns i)) ≠ 0 := by
  unfold controlOutside controlMap controlColumns controlMatrix
  decide

theorem cancelled_output :
    controlMap (![1, 1] : V2) = ![1, 0] ∧
      controlOutside (controlMap (![1, 1] : V2)) = 0 := by
  unfold controlOutside controlMap controlMatrix
  decide

/-- Dropping every individually offending column loses a nonzero admissible output. -/
theorem termwise_strict_loss :
    termwiseImage controlMap controlOutside controlColumns = ⊥ ∧
      (![1, 0] : V2) ∈ admittedImage controlMap controlOutside ∧
      (![1, 0] : V2) ∉ termwiseImage controlMap controlOutside controlColumns := by
  have hbot : termwiseImage controlMap controlOutside controlColumns = ⊥ := by
    apply le_antisymm _ bot_le
    apply Submodule.span_le.mpr
    rintro y ⟨i, hi, _⟩
    exact (each_column_forbidden i hi).elim
  refine ⟨hbot, (mem_admittedImage controlMap controlOutside _).mpr
    ⟨![1, 1], cancelled_output.2, cancelled_output.1⟩, ?_⟩
  rw [hbot, Submodule.mem_bot]
  decide

/-- An actual one-step saturation in a four-coordinate binary dictionary:
the first two basis columns are individually rejected by the forbidden row,
but their sum introduces the previously absent third allowed coordinate. -/
abbrev V4 := Fin 4 → F2

def initialSpace : Submodule F2 V4 :=
  LinearMap.ker (LinearMap.proj 2) ⊓ LinearMap.ker (LinearMap.proj 3)

def multiplier4 : V4 →ₗ[F2] V4 :=
  (!![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 1, 1, 0, 0] :
    Matrix (Fin 4) (Fin 4) F2).mulVecLin

def outside4 : V4 →ₗ[F2] F2 := LinearMap.proj 3

theorem actual_saturation_advances :
    (![0, 0, 1, 0] : V4) ∈
      saturationStep (fun _ : Unit => multiplier4) outside4 initialSpace ∧
      (![0, 0, 1, 0] : V4) ∉ initialSpace := by
  let x : V4 := ![1, 1, 0, 0]
  let y : V4 := ![0, 0, 1, 0]
  have hx : x ∈ initialSpace := by
    change x 2 = 0 ∧ x 3 = 0
    decide
  have hq : outside4 (multiplier4 x) = 0 := by
    unfold outside4 multiplier4
    decide
  have he : multiplier4 x = y := by
    unfold multiplier4
    decide
  have hy : y ∈ admittedImage (multiplier4.domRestrict initialSpace) outside4 :=
    (mem_admittedImage _ _ _).mpr ⟨⟨x, hx⟩, hq, he⟩
  have hinc : admittedImage (multiplier4.domRestrict initialSpace) outside4 ≤
      saturationStep (fun _ : Unit => multiplier4) outside4 initialSpace :=
    (le_iSup (fun _ : Unit => admittedImage (multiplier4.domRestrict initialSpace) outside4)
      ()).trans le_sup_right
  refine ⟨hinc hy, ?_⟩
  change ¬ (y 2 = 0 ∧ y 3 = 0)
  decide

end Controls

end Svyable.CancellationRank
