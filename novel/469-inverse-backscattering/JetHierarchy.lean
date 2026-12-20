import Mathlib.Tactic.Abel

namespace AngularJetHierarchy

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Failure of an operator K to intertwine a potential-side generator
    Omega with a data-side generator D. -/
def defect (D : Y →+ Y) (Ω : X →+ X) (K : X →+ Y) : X →+ Y :=
  D.comp K - K.comp Ω

theorem apply_eq_principal_add_defect
    (D : Y →+ Y) (Ω : X →+ X) (K : X →+ Y) (x : X) :
    D (K x) = K (Ω x) + defect D Ω K x := by
  simp [defect]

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

#print axioms first_jet
#print axioms second_jet
#print axioms identity_model

end AngularJetHierarchy
