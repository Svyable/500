/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.
Transport the normalized result back to the physical spring.
-/
module
public import RootExpansion

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Svyable.AgingSpring
open Set Filter
open scoped Topology

theorem physicalQ_eq_normalized {p z u : ℝ} (hp : 0<p) (hz : 0<z) :
    physicalQ p (1/z) u = normalizedStiffness p z u := by
  simp only [physicalQ,div_ne_zero one_ne_zero hz.ne',ite_false,normalizedStiffness,physicalExponent]
  congr 1
  have he : 1+2*(1/z)*u/p=1+2*u/(p*z) := by field_simp
  rw [he]
  field_simp

noncomputable def physicalTerminal (p h t ℓ : ℝ) (s : ℝ) : ℝ :=
  terminalSolution (physicalQ p h) ((s-t)/ℓ)

noncomputable def physicalTerminalVelocity (p h t ℓ : ℝ) (s : ℝ) : ℝ :=
  terminalVelocity (physicalQ p h) ((s-t)/ℓ)/ℓ

/-- Exact rescaling solves the original positive-time spring ODE; no
differentiability at the initial cusp is imposed. -/
theorem physicalTerminal_solves {ε p t ℓ : ℝ}
    (hε : 0<ε) (hp : 0<p) (ht : 0<t)
    (hf : frequency ε p t = decayRate ε p t)
    (hl : ℓ*frequency ε p t=1)
    (hh : 1/(ε*t^p) ≤ 1) :
    Solves (stiffness ε p)
       (physicalTerminal p (1/(ε*t^p)) t ℓ)
       (physicalTerminalVelocity p (1/(ε*t^p)) t ℓ) := by
  let z := ε*t^p
  let h := 1/z
  have hz : 0<z := mul_pos hε (Real.rpow_pos_of_pos ht _)
  have hh0 : 0<h := by dsimp [h]; positivity
  have hℓ : 0<ℓ := by
    have hfreq : 0<frequency ε p t := by unfold frequency; positivity
    by_contra! hn
    have hmul := mul_nonpos_of_nonpos_of_nonneg hn hfreq.le
    linarith
  obtain ⟨hnorm,hscale⟩ := freeze_scale ε p t ℓ hε hp ht hf hl
  intro s hs
  let u := (s-t)/ℓ
  have harg : t+ℓ*u=s := by dsimp [u]; field_simp; ring
  have hbase : 0<1+2*u/(p*z) := by
    have he : t*(1+2*u/(p*z))=s := by
      have hr := (div_eq_div_iff ht.ne' (show p*z≠0 by positivity)).mp hscale
      calc
        _ = t+((2*t)/(p*z))*u := by ring
        _ = t+ℓ*u := by rw [show 2*t/(p*z)=ℓ from (div_eq_iff (show p*z≠0 by positivity)).mpr (by linarith)]
        _ = _ := harg
    exact (mul_pos_iff_of_pos_left ht).mp (by rw [he]; exact hs)
  have hQ : ℓ^2*stiffness ε p s=physicalQ p h u := by
    calc
      _ = ℓ^2*stiffness ε p (t+ℓ*u) := by rw [harg]
      _ = normalizedStiffness p z u := normalize_stiffness ε p t ℓ z u ht rfl hscale hnorm hbase.le
      _ = _ := (physicalQ_eq_normalized hp hz).symm
  have hod := physical_terminal_solution hp hh0.le hh
  have hinner : HasDerivAt (fun s : ℝ => (s-t)/ℓ) (1/ℓ) s := by
    simpa only [id_eq] using ((hasDerivAt_id s).sub_const t).div_const ℓ
  constructor
  · have hd := (hod.1 u).1
    have hc := hd.scomp_of_eq s hinner rfl
    change HasDerivAt (fun s => terminalSolution (physicalQ p h) ((s-t)/ℓ))
      (terminalVelocity (physicalQ p h) u/ℓ) s
    simpa only [Function.comp_def,smul_eq_mul,div_eq_mul_inv,mul_comm,mul_one,one_mul] using hc
  · have hd := (hod.1 u).2
    have hc := (hd.scomp_of_eq s hinner rfl).div_const ℓ
    convert hc using 1
    · rfl
    · change -stiffness ε p s * terminalSolution (physicalQ p h) u =
        ((1/ℓ)*(-physicalQ p h u*terminalSolution (physicalQ p h) u))/ℓ
      rw [←hQ]
      field_simp

/-- Terminal limits in physical time follow from the affine positive
scale, not a separate assumed boundary condition. -/
theorem physicalTerminal_limits {p h t ℓ : ℝ} (hp : 0<p) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hℓ : 0<ℓ) :
    Tendsto (physicalTerminal p h t ℓ) atTop (𝓝 1) ∧
      Tendsto (physicalTerminalVelocity p h t ℓ) atTop (𝓝 0) := by
  have hinner : Tendsto (fun s : ℝ => (s-t)/ℓ) atTop atTop :=
    by
      refine tendsto_atTop.2 (fun C => ?_)
      filter_upwards [eventually_ge_atTop (t+ℓ*C)] with s hs
      exact (le_div_iff₀ hℓ).mpr (by linarith)
  obtain ⟨_,hpos,hvel⟩ := physical_terminal_solution hp hh0 hh1
  exact ⟨hpos.comp hinner,by
    change Tendsto (fun s => terminalVelocity (physicalQ p h) ((s-t)/ℓ)/ℓ) atTop (𝓝 0)
    simpa only [Function.comp_def,zero_div] using (hvel.comp hinner).div_const ℓ⟩

#print axioms physicalQ_eq_normalized
#print axioms physicalTerminal_solves
#print axioms physicalTerminal_limits

/-- Actual physical-time result, at the original freeze scale. Error
is measured in physical units and the solution solves x''+q(t)x=0
with terminal data (1,0). No terminal condition is assumed as input. -/
theorem physical_time_last_zero_expansion {p : ℝ} (hp : 0<p) :
    ∃ u0 r1 r2 : ℝ,
      terminalSolution universalQ u0=0 ∧ 0<terminalVelocity universalQ u0 ∧
      r1 = -coefficientOne universalQ (firstPotential p) u0 / terminalVelocity universalQ u0 ∧
      r2 = -(deriv (coefficientOne universalQ (firstPotential p)) u0*r1+
           coefficientTwo universalQ (firstPotential p) (secondPotential p) u0) /
           terminalVelocity universalQ u0 ∧
      ∃ H>0, H ≤ 1 ∧ ∃ E ≥ 0,
        ∀ ε t ℓ : ℝ, 0<ε → 0<t →
          frequency ε p t=decayRate ε p t → ℓ*frequency ε p t=1 →
          1/(ε*t^p) ≤ H →
          let h := 1/(ε*t^p)
          Solves (stiffness ε p) (physicalTerminal p h t ℓ) (physicalTerminalVelocity p h t ℓ) ∧
          Tendsto (physicalTerminal p h t ℓ) atTop (𝓝 1) ∧
          Tendsto (physicalTerminalVelocity p h t ℓ) atTop (𝓝 0) ∧
          ∃ T>0, physicalTerminal p h t ℓ T=0 ∧
            (∀ s>T, 0<physicalTerminal p h t ℓ s) ∧
            |T-(t+ℓ*(u0+h*r1+h^2*r2))| ≤ ℓ*E*h^3 := by
  obtain ⟨u0,hzero,hvel,r1,r2,hr1,hr2,H,hH,hH1,E,hE,hexp⟩ := physical_last_zero_expansion hp
  refine ⟨u0,r1,r2,hzero,hvel,hr1,hr2,H,hH,hH1,E,hE,?_⟩
  intro ε t ℓ hε ht hf hl hhH
  dsimp only
  let z := ε*t^p
  let h := 1/z
  have hz : 0<z := mul_pos hε (Real.rpow_pos_of_pos ht _)
  have hh : 0<h := by dsimp [h]; positivity
  have hh1 := hhH.trans hH1
  have hℓ : 0<ℓ := by
    have hfreq : 0<frequency ε p t := by unfold frequency; positivity
    by_contra! hn
    have hmul := mul_nonpos_of_nonpos_of_nonneg hn hfreq.le
    linarith
  have hSol := physicalTerminal_solves hε hp ht hf hl hh1
  obtain ⟨hpos,hlimit⟩ := physicalTerminal_limits hp hh.le hh1 hℓ
  obtain ⟨u,hbase,hz0,hafter,herr⟩ := hexp h hh hhH
  let T := t+ℓ*u
  have hT : 0<T := by
    obtain ⟨_,hscale⟩ := freeze_scale ε p t ℓ hε hp ht hf hl
    have he : ℓ = (2/(p*z))*t := (div_eq_iff ht.ne').mp hscale
    have hratio : T=t*(1+2*h*u/p) := by
      dsimp only [T,h]
      rw [he]
      field_simp
    rw [hratio]
    exact mul_pos ht hbase
  have huT : (T-t)/ℓ=u := by dsimp [T]; field_simp; ring
  refine ⟨hSol,hpos,hlimit,T,hT,?_,?_,?_⟩
  · unfold physicalTerminal
    rw [huT]
    exact hz0
  · intro s hs
    unfold physicalTerminal
    apply hafter
    apply (lt_div_iff₀ hℓ).mpr
    dsimp [T] at hs
    linarith
  · have heq : T-(t+ℓ*(u0+h*r1+h^2*r2))=ℓ*(u-u0-(h*r1+h^2*r2)) := by
      dsimp [T]; ring
    rw [heq,abs_mul,abs_of_pos hℓ]
    calc
      _ ≤ ℓ*(E*h^3) := mul_le_mul_of_nonneg_left herr hℓ.le
      _ = _ := by ring

/-- Exact p=1 profile, including h=0; the entire normalized branch
is independent of h and the two correction potentials vanish. -/
theorem physicalQ_p_one (h : ℝ) : physicalQ 1 h = universalQ := by
  funext u
  by_cases hz : h=0
  · simp [physicalQ,hz,universalQ]
  · simp only [physicalQ,hz,ite_false,physicalExponent,Real.rpow_one,universalQ]
    congr 1
    field_simp
    ring

theorem physical_p_one_corrections (u : ℝ) :
    firstPotential 1 u=0 ∧ secondPotential 1 u=0 := by
  norm_num [firstPotential,secondPotential,exponentA,exponentB]

#print axioms physical_time_last_zero_expansion
#print axioms physicalQ_p_one
#print axioms physical_p_one_corrections

end Svyable.AgingSpring
