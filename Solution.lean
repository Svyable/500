/-
Copyright 2026 Sven Hardy Benson
Licensed under Apache-2.0.
Exact challenge vocabulary copied from certified source.
-/
module
public import Dimensionless
public import FreezeInverse

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped Topology
namespace AgingSpringThreshold

noncomputable def stiffness (ε p t : ℝ) : ℝ :=
  Real.exp (-ε * t ^ p)

noncomputable def frequency (ε p t : ℝ) : ℝ :=
  Real.exp (-ε * t ^ p / 2)

noncomputable def decayRate (ε p t : ℝ) : ℝ :=
  ε * p / 2 * t ^ (p - 1)

def Solves (q x v : ℝ → ℝ) : Prop :=
  ∀ t, 0 < t → HasDerivAt x (v t) t ∧ HasDerivAt v (-q t * x t) t

noncomputable def rayTail (m : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ s in Ioi u, m s

noncomputable def rayVolterra (Q f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ s in Ioi u, (s-u)*Q s*f s

noncomputable def rayIterate (Q : ℝ → ℝ) (f : ℝ → ℝ) : Nat → ℝ → ℝ
  | 0 => f
  | n+1 => rayVolterra Q (rayIterate Q f n)

noncomputable def responseTerm (Q f : ℝ → ℝ) (n : Nat) (u : ℝ) : ℝ :=
  (-1 : ℝ)^n * rayIterate Q f n u

noncomputable def rayResponse (Q f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑' n, responseTerm Q f n u

noncomputable def terminalSolution (Q : ℝ → ℝ) (u : ℝ) : ℝ :=
  rayResponse Q (fun _ => 1) u

noncomputable def terminalVelocity (Q : ℝ → ℝ) (u : ℝ) : ℝ :=
  rayTail (fun s => Q s*terminalSolution Q s) u

noncomputable def universalQ (u : ℝ) : ℝ := Real.exp (-2*u)

noncomputable def coefficientZero (q0 : ℝ → ℝ) : ℝ → ℝ :=
  terminalSolution q0

noncomputable def coefficientOne (q0 q1 : ℝ → ℝ) : ℝ → ℝ :=
  rayResponse q0 (fun u => -rayVolterra q1 (coefficientZero q0) u)

noncomputable def coefficientTwo (q0 q1 q2 : ℝ → ℝ) : ℝ → ℝ :=
  rayResponse q0 (fun u => -rayVolterra q1 (coefficientOne q0 q1) u -
    rayVolterra q2 (coefficientZero q0) u)

noncomputable def exponentA (p u : ℝ) : ℝ := 2*(p-1)/p*u^2

noncomputable def exponentB (p u : ℝ) : ℝ := (4/3)*(p-1)*(p-2)/p^2*u^3

noncomputable def firstPotential (p u : ℝ) : ℝ :=
  -exponentA p u * universalQ u

noncomputable def secondPotential (p u : ℝ) : ℝ :=
  ((exponentA p u)^2/2-exponentB p u)*universalQ u

noncomputable def physicalExponent (p h u : ℝ) : ℝ :=
  ((1+2*h*u/p)^p-1)/h

noncomputable def physicalQ (p h u : ℝ) : ℝ :=
  if h = 0 then Real.exp (-2*u) else Real.exp (-physicalExponent p h u)

noncomputable def physicalTerminal (p h t ℓ : ℝ) (s : ℝ) : ℝ :=
  terminalSolution (physicalQ p h) ((s-t)/ℓ)

noncomputable def physicalTerminalVelocity (p h t ℓ : ℝ) (s : ℝ) : ℝ :=
  terminalVelocity (physicalQ p h) ((s-t)/ℓ)/ℓ

noncomputable def curvature (p : ℝ) : ℝ := (p-1)/p

noncomputable def curvatureNext (p : ℝ) : ℝ := (p-2)/p

noncomputable def qA (u : ℝ) : ℝ := -2*u^2*universalQ u

noncomputable def qB (u : ℝ) : ℝ := 2*u^4*universalQ u

noncomputable def qC (u : ℝ) : ℝ := -(4/3)*u^3*universalQ u

noncomputable def responseU : ℝ → ℝ := coefficientOne universalQ qA

private theorem stiffness_eq : stiffness = Svyable.AgingSpring.stiffness := rfl
private theorem frequency_eq : frequency = Svyable.AgingSpring.frequency := rfl
private theorem decayRate_eq : decayRate = Svyable.AgingSpring.decayRate := rfl
private theorem Solves_eq : Solves = Svyable.AgingSpring.Solves := rfl
private theorem rayTail_eq : rayTail = Svyable.AgingSpring.rayTail := rfl
private theorem rayVolterra_eq : rayVolterra = Svyable.AgingSpring.rayVolterra := rfl
private theorem universalQ_eq : universalQ = Svyable.AgingSpring.universalQ := rfl
private theorem exponentA_eq : exponentA = Svyable.AgingSpring.exponentA := rfl
private theorem exponentB_eq : exponentB = Svyable.AgingSpring.exponentB := rfl
private theorem firstPotential_eq : firstPotential = Svyable.AgingSpring.firstPotential := rfl
private theorem secondPotential_eq : secondPotential = Svyable.AgingSpring.secondPotential := rfl
private theorem physicalExponent_eq : physicalExponent = Svyable.AgingSpring.physicalExponent := rfl
private theorem physicalQ_eq : physicalQ = Svyable.AgingSpring.physicalQ := rfl
private theorem curvature_eq : curvature = Svyable.AgingSpring.curvature := rfl
private theorem curvatureNext_eq : curvatureNext = Svyable.AgingSpring.curvatureNext := rfl
private theorem qA_eq : qA = Svyable.AgingSpring.qA := rfl
private theorem qB_eq : qB = Svyable.AgingSpring.qB := rfl
private theorem qC_eq : qC = Svyable.AgingSpring.qC := rfl

private theorem rayIterate_eq (Q f : ℝ → ℝ) (n : Nat) :
    rayIterate Q f n = Svyable.AgingSpring.rayIterate Q f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rayIterate,Svyable.AgingSpring.rayIterate,ih,rayVolterra_eq]

private theorem responseTerm_eq : responseTerm = Svyable.AgingSpring.responseTerm := by
  funext Q f n u
  simp only [responseTerm,Svyable.AgingSpring.responseTerm,rayIterate_eq]

private theorem rayResponse_eq : rayResponse = Svyable.AgingSpring.rayResponse := by
  funext Q f u
  unfold rayResponse Svyable.AgingSpring.rayResponse
  rw [responseTerm_eq]

private theorem terminalSolution_eq : terminalSolution = Svyable.AgingSpring.terminalSolution := by
  funext Q u
  simp only [terminalSolution,Svyable.AgingSpring.terminalSolution,rayResponse_eq]

private theorem terminalVelocity_eq : terminalVelocity = Svyable.AgingSpring.terminalVelocity := by
  funext Q u
  simp only [terminalVelocity,Svyable.AgingSpring.terminalVelocity,rayTail_eq,terminalSolution_eq]

private theorem coefficientZero_eq : coefficientZero = Svyable.AgingSpring.coefficientZero := by
  funext Q
  simp only [coefficientZero,Svyable.AgingSpring.coefficientZero,terminalSolution_eq]

private theorem coefficientOne_eq : coefficientOne = Svyable.AgingSpring.coefficientOne := by
  funext Q A
  simp only [coefficientOne,Svyable.AgingSpring.coefficientOne,rayResponse_eq,rayVolterra_eq,coefficientZero_eq]

private theorem coefficientTwo_eq : coefficientTwo = Svyable.AgingSpring.coefficientTwo := by
  funext Q A B
  simp only [coefficientTwo,Svyable.AgingSpring.coefficientTwo,rayResponse_eq,rayVolterra_eq,coefficientZero_eq,coefficientOne_eq]

private theorem physicalTerminal_eq : physicalTerminal = Svyable.AgingSpring.physicalTerminal := by
  funext p h t ℓ s
  simp only [physicalTerminal,Svyable.AgingSpring.physicalTerminal,terminalSolution_eq,physicalQ_eq]

private theorem physicalTerminalVelocity_eq : physicalTerminalVelocity = Svyable.AgingSpring.physicalTerminalVelocity := by
  funext p h t ℓ s
  simp only [physicalTerminalVelocity,Svyable.AgingSpring.physicalTerminalVelocity,terminalVelocity_eq,physicalQ_eq]

private theorem responseU_eq : responseU = Svyable.AgingSpring.responseU := by
  simp only [responseU,Svyable.AgingSpring.responseU,coefficientOne_eq,universalQ_eq,qA_eq]

theorem physical_epsilon_last_zero_expansion {p : ℝ} (hp : 0 < p) :
    ∃ u0 r1 r2 : ℝ,
      terminalSolution universalQ u0=0 ∧ 0 < terminalVelocity universalQ u0 ∧
      r1 = -coefficientOne universalQ (firstPotential p) u0 / terminalVelocity universalQ u0 ∧
      r2 = -(deriv (coefficientOne universalQ (firstPotential p)) u0*r1+
           coefficientTwo universalQ (firstPotential p) (secondPotential p) u0) /
           terminalVelocity universalQ u0 ∧
      ∃ ε0 > 0, ∃ E ≥ 0,
        ∀ ε : ℝ, 0 < ε → ε < ε0 →
          ∃ t > 0, ∃ ℓ > 0, frequency ε p t=decayRate ε p t ∧
            ℓ*frequency ε p t=1 ∧
            let h := 1/(ε*t^p)
            Solves (stiffness ε p) (physicalTerminal p h t ℓ) (physicalTerminalVelocity p h t ℓ) ∧
            Tendsto (physicalTerminal p h t ℓ) atTop (𝓝 1) ∧
            Tendsto (physicalTerminalVelocity p h t ℓ) atTop (𝓝 0) ∧
            ∃ T > 0, physicalTerminal p h t ℓ T=0 ∧
              (∀ s > T, 0 < physicalTerminal p h t ℓ s) ∧
              |T-(t+ℓ*(u0+h*r1+h^2*r2))| ≤ ℓ*E*h^3 := by
  simp only [terminalSolution_eq,terminalVelocity_eq,universalQ_eq,coefficientOne_eq,coefficientTwo_eq,
    firstPotential_eq,secondPotential_eq,frequency_eq,decayRate_eq,Solves_eq,stiffness_eq,
    physicalTerminal_eq,physicalTerminalVelocity_eq]
  exact Svyable.AgingSpring.physical_epsilon_last_zero_expansion hp

theorem dimensionless_root_integrals (p u : ℝ) (hz : terminalSolution universalQ u=0)
    (hd : terminalVelocity universalQ u≠0) :
    let a := curvature p
    let c := curvatureNext p
    let d := terminalVelocity universalQ u
    let y0 := coefficientZero universalQ
    let y1 := coefficientOne universalQ (firstPotential p)
    let y2 := coefficientTwo universalQ (firstPotential p) (secondPotential p)
    let I_A := rayTail (fun s => qA s*(y0 s)^2) u
    let I_B := rayTail (fun s => qA s*y0 s*responseU s+qB s*(y0 s)^2) u
    let I_C := rayTail (fun s => qC s*(y0 s)^2) u
    (-y1 u/d = a*I_A/d^2) ∧
    -(deriv y1 u*(-y1 u/d)+y2 u)/d =
      a^2*(I_B/d^2-deriv responseU u*I_A/d^3)+a*c*I_C/d^2 := by
  simp only [terminalSolution_eq,terminalVelocity_eq,universalQ_eq,coefficientZero_eq,
    coefficientOne_eq,coefficientTwo_eq,firstPotential_eq,secondPotential_eq,rayTail_eq,
    curvature_eq,curvatureNext_eq,qA_eq,qB_eq,qC_eq,responseU_eq] at hz hd ⊢
  exact Svyable.AgingSpring.dimensionless_root_integrals p u hz hd

end AgingSpringThreshold

#print axioms AgingSpringThreshold.physical_epsilon_last_zero_expansion
#print axioms AgingSpringThreshold.dimensionless_root_integrals
