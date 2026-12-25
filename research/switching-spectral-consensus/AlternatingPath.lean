module

public import SwitchingConsensus

@[expose] public section

set_option maxHeartbeats 1000000

open scoped BigOperators
open Finset

namespace Svyable.SwitchingConsensus

/-- A two-edge path, with only the first edge active in step 0 and the second
active thereafter. Each instantaneous graph has an isolated vertex. -/
def altInc (t : ℕ) (_ : Unit) : Fin 3 → ℝ :=
  if t = 0 then edgeInc 0 1 else edgeInc 1 2

def altW (_ : ℕ) (_ : Unit) : ℝ := 1

theorem norm3 (x : Fin 3 → ℝ) : sqNorm x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [sqNorm, Fin.sum_univ_succ] <;> ring

theorem sum3 (x : Fin 3 → ℝ) : ∑ i, x i = x 0 + x 1 + x 2 := by
  simp [Fin.sum_univ_succ] <;> ring

theorem alt_energy0 (x : Fin 3 → ℝ) :
    energy (altInc 0) (altW 0) x = (x 0-x 1)^2 := by
  change energy (fun _ : Unit => edgeInc 0 1) (fun _ => 1) x = _
  rw [show (fun _ : Unit => edgeInc (0:Fin 3) 1) =
      (fun e : Unit => edgeInc ((fun _ : Unit => (0:Fin 3)) e) ((fun _ : Unit => (1:Fin 3)) e)) from rfl,
    graph_energy]
  simp

theorem alt_energy1 (x : Fin 3 → ℝ) :
    energy (altInc 1) (altW 1) x = (x 1-x 2)^2 := by
  change energy (fun _ : Unit => edgeInc 1 2) (fun _ => 1) x = _
  rw [show (fun _ : Unit => edgeInc (1:Fin 3) 2) =
      (fun e : Unit => edgeInc ((fun _ : Unit => (1:Fin 3)) e) ((fun _ : Unit => (2:Fin 3)) e)) from rfl,
    graph_energy]
  simp

theorem alt_lap0 (x : Fin 3 → ℝ) :
    lap (altInc 0) (altW 0) x = ![x 0-x 1, x 1-x 0, 0] := by
  funext i
  fin_cases i <;> simp [lap, grad, altInc, altW, edgeInc, Fin.sum_univ_succ] <;> ring

theorem alt_lap1 (x : Fin 3 → ℝ) :
    lap (altInc 1) (altW 1) x = ![0, x 1-x 2, x 2-x 1] := by
  funext i
  fin_cases i <;> simp [lap, grad, altInc, altW, edgeInc, Fin.sum_univ_succ] <;> ring

theorem alt_cap_energy (t : ℕ) (ht : t < 2) (x : Fin 3 → ℝ) :
    energy (altInc t) (altW t) x ≤ 2 * sqNorm x := by
  interval_cases t
  · rw [alt_energy0, norm3]
    nlinarith [sq_nonneg (x 0+x 1), sq_nonneg (x 2)]
  · rw [alt_energy1, norm3]
    nlinarith [sq_nonneg (x 1+x 2), sq_nonneg (x 0)]

theorem alt_cap_lap (t : ℕ) (ht : t < 2) (x : Fin 3 → ℝ) :
    sqNorm (lap (altInc t) (altW t) x) ≤ 2 * energy (altInc t) (altW t) x := by
  interval_cases t
  · rw [alt_energy0, alt_lap0, norm3]
    simp <;> nlinarith
  · rw [alt_energy1, alt_lap1, norm3]
    simp <;> nlinarith

/-- The union path has Rayleigh lower bound 1 at mean-zero, attained below. -/
theorem alt_aggregate_gap (x : Fin 3 → ℝ) (h : ∑ i, x i = 0) :
    sqNorm x ≤ ∑ t ∈ range 2, energy (altInc t) (altW t) x := by
  rw [sum3] at h
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    alt_energy0, alt_energy1, norm3]
  have h' : x 2 = -x 0 - x 1 := by linarith
  rw [h']
  nlinarith [sq_nonneg (x 1)]

theorem alt_gap_attained :
    let x : Fin 3 → ℝ := ![1, 0, -1]
    (∑ i, x i) = 0 ∧ 0 < sqNorm x ∧
      sqNorm x = ∑ t ∈ range 2, energy (altInc t) (altW t) x := by
  norm_num [sum3, norm3, Finset.sum_range_succ, alt_energy0, alt_energy1]

/-- Each individual graph has a nonconstant zero-energy, zero-mean direction. -/
theorem alt_no_instantaneous_gap :
    ∀ t < 2, ∃ x : Fin 3 → ℝ, (∑ i, x i)=0 ∧ 0<sqNorm x ∧
      energy (altInc t) (altW t) x=0 := by
  intro t ht
  interval_cases t
  · refine ⟨![1,1,-2], ?_, ?_, ?_⟩ <;> norm_num [sum3,norm3,alt_energy0]
  · refine ⟨![-2,1,1], ?_, ?_, ?_⟩ <;> norm_num [sum3,norm3,alt_energy1]

/-- Exact actual state after the two half-step pair averages. -/
theorem alt_trace2 (x : Fin 3 → ℝ) :
    trace altInc altW (1/2) x 2 =
      ![(x 0+x 1)/2, ((x 0+x 1)/2+x 2)/2, ((x 0+x 1)/2+x 2)/2] := by
  funext i
  fin_cases i <;> simp [trace, step, alt_lap0, alt_lap1] <;> ring

theorem alt_sharp_contraction (x : Fin 3 → ℝ) (h : ∑ i, x i = 0) :
    sqNorm (trace altInc altW (1/2) x 2) ≤ (1/4)*sqNorm x := by
  rw [sum3] at h
  rw [alt_trace2, norm3, norm3]
  simp
  have h' : x 2 = -x 0-x 1 := by linarith
  rw [h']
  nlinarith [sq_nonneg (x 0-x 1)]

/-- Equality in the sharp 1/4 contraction, so the disconnected-step example
also calibrates the slack of the general spectral tariff. -/
theorem alt_sharp_attained :
    let x : Fin 3 → ℝ := ![-1,-1,2]
    (∑ i, x i)=0 ∧ 0<sqNorm x ∧
      sqNorm (trace altInc altW (1/2) x 2)=(1/4)*sqNorm x := by
  norm_num [sum3,norm3,alt_trace2]

/-- The actual graph client consumes the general switching theorem. -/
theorem alt_portable_contraction (x : Fin 3 → ℝ) (h : ∑ i, x i = 0) :
    sqNorm (trace altInc altW (1/2) x 2) ≤ (7/8)*sqNorm x := by
  have h' := switching_block_contraction altInc altW (1/2) 2 1 1 x 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t e ht; norm_num [altW]) alt_cap_energy alt_cap_lap h
    (fun y hy => by simpa using alt_aggregate_gap y hy)
  norm_num [triangular, Finset.sum_range_succ] at h'
  linarith

#print axioms alt_cap_energy
#print axioms alt_cap_lap
#print axioms alt_aggregate_gap
#print axioms alt_gap_attained
#print axioms alt_no_instantaneous_gap
#print axioms alt_trace2
#print axioms alt_sharp_contraction
#print axioms alt_sharp_attained
#print axioms alt_portable_contraction

end Svyable.SwitchingConsensus
