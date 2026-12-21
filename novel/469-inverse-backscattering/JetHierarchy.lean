import Mathlib.Tactic.Abel

namespace AngularJetHierarchy

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Iteration of an additive endomorphism, written explicitly so the
    all-order hierarchy does not depend on function-iteration simp lemmas. -/
def homIterate {Z : Type*} [AddCommGroup Z] (T : Z →+ Z) : ℕ → Z → Z
  | 0, z => z
  | n + 1, z => T (homIterate T n z)

@[simp] theorem homIterate_zero {Z : Type*} [AddCommGroup Z]
    (T : Z →+ Z) (z : Z) :
    homIterate T 0 z = z := rfl

@[simp] theorem homIterate_succ {Z : Type*} [AddCommGroup Z]
    (T : Z →+ Z) (n : ℕ) (z : Z) :
    homIterate T (n + 1) z = T (homIterate T n z) := rfl

/-- Failure of an operator K to intertwine a potential-side generator
    Omega with a data-side generator D. -/
def defect (D : Y →+ Y) (Ω : X →+ X) (K : X →+ Y) : X →+ Y :=
  D.comp K - K.comp Ω

/-- Recursive all-order expansion. At each derivative, either the generator
    passes through to the argument or produces one additional defect. -/
def defectExpansion (D : Y →+ Y) (Ω : X →+ X) :
    ℕ → (X →+ Y) → X → Y
  | 0, K, x => K x
  | n + 1, K, x =>
      defectExpansion D Ω n K (Ω x) +
        defectExpansion D Ω n (defect D Ω K) x

theorem apply_eq_principal_add_defect
    (D : Y →+ Y) (Ω : X →+ X) (K : X →+ Y) (x : X) :
    D (K x) = K (Ω x) + defect D Ω K x := by
  simp [defect]

/-- Applying the data generator to an order-`n` expansion produces the
    order-`n+1` expansion. -/
theorem map_defectExpansion
    (D : Y →+ Y) (Ω : X →+ X) (n : ℕ) (K : X →+ Y) (x : X) :
    D (defectExpansion D Ω n K x) =
      defectExpansion D Ω (n + 1) K x := by
  induction n generalizing K x with
  | zero =>
      exact apply_eq_principal_add_defect D Ω K x
  | succ n ih =>
      simp only [defectExpansion, map_add]
      rw [ih, ih]
      rfl

/-- Iterating the data generator is exactly the recursively expanded defect
    hierarchy. This is the all-order noncommutative product rule. -/
theorem homIterate_apply_eq_defectExpansion
    (D : Y →+ Y) (Ω : X →+ X) (n : ℕ) (K : X →+ Y) (x : X) :
    homIterate D n (K x) = defectExpansion D Ω n K x := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      rw [homIterate_succ, ih, map_defectExpansion]

/-- The first differentiated equal-data identity. -/
theorem first_jet
    (D : Y →+ Y) (Ω : X →+ X) (P K : X →+ Y) (p : X)
    (hcov : D.comp P = P.comp Ω) (heq : P p = K p) :
    P (Ω p) = K (Ω p) + defect D Ω K p := by
  have hcovp := DFunLike.congr_fun hcov p
  change D (P p) = P (Ω p) at hcovp
  calc
    P (Ω p) = D (P p) := hcovp.symm
    _ = D (K p) := by rw [heq]
    _ = K (Ω p) + defect D Ω K p :=
      apply_eq_principal_add_defect D Ω K p

theorem second_defect_expansion
    (D : Y →+ Y) (Ω : X →+ X) (K : X →+ Y) (x : X) :
    D (D (K x)) =
      K (Ω (Ω x)) +
        (2 : ℕ) • defect D Ω K (Ω x) +
        defect D Ω (defect D Ω K) x := by
  rw [apply_eq_principal_add_defect D Ω K x, map_add]
  rw [apply_eq_principal_add_defect D Ω K (Ω x)]
  rw [apply_eq_principal_add_defect D Ω (defect D Ω K) x]
  abel

/-- The second differentiated equal-data identity. The coefficient two and
    the iterated defect are forced by the noncommutative product rule. -/
theorem second_jet
    (D : Y →+ Y) (Ω : X →+ X) (P K : X →+ Y) (p : X)
    (hcov : D.comp P = P.comp Ω) (heq : P p = K p) :
    P (Ω (Ω p)) =
      K (Ω (Ω p)) +
        (2 : ℕ) • defect D Ω K (Ω p) +
        defect D Ω (defect D Ω K) p := by
  have hcovp := DFunLike.congr_fun hcov p
  have hcovΩp := DFunLike.congr_fun hcov (Ω p)
  change D (P p) = P (Ω p) at hcovp
  change D (P (Ω p)) = P (Ω (Ω p)) at hcovΩp
  calc
    P (Ω (Ω p)) = D (P (Ω p)) := hcovΩp.symm
    _ = D (D (P p)) := by rw [hcovp]
    _ = D (D (K p)) := by rw [heq]
    _ = K (Ω (Ω p)) +
          (2 : ℕ) • defect D Ω K (Ω p) +
          defect D Ω (defect D Ω K) p :=
      second_defect_expansion D Ω K p

/-- Every angular order is already forced algebraically: covariance moves
    each data-side derivative through the principal transform. This is the
    complete raw hierarchy before expanding the iterated defects. -/
theorem nth_jet
    (D : Y →+ Y) (Ω : X →+ X) (P K : X →+ Y) (p : X)
    (hcov : D.comp P = P.comp Ω) (heq : P p = K p) :
    ∀ n : ℕ, P (homIterate Ω n p) = homIterate D n (K p) := by
  intro n
  induction n with
  | zero =>
      simpa using heq
  | succ n ih =>
      have hcovn := DFunLike.congr_fun hcov (homIterate Ω n p)
      change D (P (homIterate Ω n p)) =
        P (Ω (homIterate Ω n p)) at hcovn
      calc
        P (homIterate Ω (n + 1) p) =
            D (P (homIterate Ω n p)) := by
              rw [homIterate_succ]
              exact hcovn.symm
        _ = D (homIterate D n (K p)) := congrArg D ih
        _ = homIterate D (n + 1) (K p) := rfl

/-- Complete expanded hierarchy. Unlike `nth_jet`, this displays every
    lower-order commutator generated before order `n`. -/
theorem nth_jet_expanded
    (D : Y →+ Y) (Ω : X →+ X) (P K : X →+ Y) (p : X)
    (hcov : D.comp P = P.comp Ω) (heq : P p = K p) (n : ℕ) :
    P (homIterate Ω n p) = defectExpansion D Ω n K p := by
  calc
    P (homIterate Ω n p) = homIterate D n (K p) :=
      nth_jet D Ω P K p hcov heq n
    _ = defectExpansion D Ω n K p :=
      homIterate_apply_eq_defectExpansion D Ω n K p

/-- Exact abstract countermodel: taking data and potential operators both
    equal to the identity makes every element an equal-data solution, while
    an arbitrary generator still satisfies covariance and has zero defect.
    Consequently, hierarchy identities alone cannot bound angular jets. -/
theorem identity_model
    (Ω : X →+ X) (p : X) :
    ((Ω.comp (AddMonoidHom.id X) =
        (AddMonoidHom.id X).comp Ω) ∧
      (AddMonoidHom.id X) p = (AddMonoidHom.id X) p ∧
      defect Ω Ω (AddMonoidHom.id X) = 0) := by
  constructor
  · ext x
    rfl
  constructor
  · rfl
  · ext x
    simp [defect]

/-- The identity countermodel survives the hierarchy at every angular order,
    and it may be instantiated at any prescribed nonzero element. Thus even
    the complete algebraic hierarchy plus injectivity of the principal
    transform does not imply uniqueness. -/
theorem identity_model_all_jets
    (Ω : X →+ X) (p : X) (hp : p ≠ 0) :
    p ≠ 0 ∧
      (AddMonoidHom.id X) p = (AddMonoidHom.id X) p ∧
      (∀ n : ℕ,
        (AddMonoidHom.id X) (homIterate Ω n p) =
          homIterate Ω n ((AddMonoidHom.id X) p)) := by
  exact ⟨hp, rfl, fun _ => rfl⟩

#print axioms first_jet
#print axioms second_jet
#print axioms nth_jet
#print axioms nth_jet_expanded
#print axioms identity_model
#print axioms identity_model_all_jets

end AngularJetHierarchy

