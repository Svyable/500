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
  exact Svyable.AgingSpring.dimensionless_root_integrals p u hz hd

end AgingSpringThreshold

#print axioms AgingSpringThreshold.physical_epsilon_last_zero_expansion
#print axioms AgingSpringThreshold.dimensionless_root_integrals
