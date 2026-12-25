module

public import AlternatingPath
public import OverlapTariff

@[expose] public section

set_option maxHeartbeats 2000000
open scoped BigOperators
open Finset

namespace Svyable.SwitchingConsensus

theorem alt_overlap : overlap altInc altW 2 = 1 := by
  norm_num [overlap, cross, altInc, altW, edgeInc, Finset.sum_range_succ, Fin.sum_univ_succ]

theorem alt_overlap_contraction (x : Fin 3 → ℝ) (h : ∑ i, x i = 0) :
    sqNorm (trace altInc altW (1/2) x 2) ≤ (7/9)*sqNorm x := by
  have h' := switching_overlap_contraction altInc altW (1/2) 2 (1/2) 1 x 2
    (by norm_num) (by norm_num) (by norm_num)
    (by intro t e ht; norm_num [altW]) alt_cap_lap h
    (fun y hy => by simpa using alt_aggregate_gap y hy)
  norm_num [alt_overlap] at h'
  linarith

theorem alt_overlap_smaller : overlap altInc altW 2 < 2^2 * triangular 2 := by
  norm_num [alt_overlap,triangular,Finset.sum_range_succ]

/-- Two copies of the perfect matching, then a bridging matching. Their union
is a six-vertex path, each individual graph still disconnected. -/
def repA (t : ℕ) (e : Fin 3) : Fin 6 :=
  if t < 2 then (![0,2,4] : Fin 3 → Fin 6) e else (![1,3,0] : Fin 3 → Fin 6) e

def repB (t : ℕ) (e : Fin 3) : Fin 6 :=
  if t < 2 then (![1,3,5] : Fin 3 → Fin 6) e else (![2,4,0] : Fin 3 → Fin 6) e

def repInc (t : ℕ) (e : Fin 3) : Fin 6 → ℝ := edgeInc (repA t e) (repB t e)

def repW (t : ℕ) (e : Fin 3) : ℝ := if t < 2 ∨ e ≠ 2 then 1 else 0

theorem rep_overlap : overlap repInc repW 3 = 20 := by
  norm_num [overlap, cross, repInc, repA, repB, repW, edgeInc,
    Finset.sum_range_succ, Fin.sum_univ_succ]

theorem repeated_matching_overlap_larger : 2^2 * triangular 3 < overlap repInc repW 3 := by
  norm_num [rep_overlap,triangular, Finset.sum_range_succ]

theorem norm6 (x : Fin 6 → ℝ) :
    sqNorm x = x 0^2+x 1^2+x 2^2+x 3^2+x 4^2+x 5^2 := by
  simp [sqNorm,Fin.sum_univ_succ]
  ring

theorem rep_energy01 (t : ℕ) (ht : t < 2) (x : Fin 6 → ℝ) :
    energy (repInc t) (repW t) x = (x 0-x 1)^2+(x 2-x 3)^2+(x 4-x 5)^2 := by
  unfold repInc
  rw [graph_energy]
  simp [repA,repB,repW,ht,Fin.sum_univ_succ]
  ring

theorem rep_energy2 (x : Fin 6 → ℝ) :
    energy (repInc 2) (repW 2) x = (x 1-x 2)^2+(x 3-x 4)^2 := by
  unfold repInc
  rw [graph_energy]
  norm_num [repA,repB,repW,Fin.sum_univ_succ]

/-- M=2 is the genuine spectral upper cap, rather than total-weight bound 6. -/
theorem rep_cap_energy (t : ℕ) (ht : t < 3) (x : Fin 6 → ℝ) :
    energy (repInc t) (repW t) x ≤ 2*sqNorm x := by
  by_cases ht' : t < 2
  · rw [rep_energy01 t ht',norm6]
    nlinarith [sq_nonneg (x 0+x 1),sq_nonneg (x 2+x 3),sq_nonneg (x 4+x 5)]
  · have he : t=2 := by omega
    subst t
    rw [rep_energy2,norm6]
    nlinarith [sq_nonneg (x 1+x 2),sq_nonneg (x 3+x 4),sq_nonneg (x 0),sq_nonneg (x 5)]

theorem rep_lap01 (t : ℕ) (ht : t < 2) (x : Fin 6 → ℝ) :
    lap (repInc t) (repW t) x =
      ![x 0-x 1,x 1-x 0,x 2-x 3,x 3-x 2,x 4-x 5,x 5-x 4] := by
  funext i
  fin_cases i <;> simp [lap,grad,repInc,repA,repB,repW,edgeInc,ht,Fin.sum_univ_succ] <;> ring

theorem rep_lap2 (x : Fin 6 → ℝ) :
    lap (repInc 2) (repW 2) x = ![0,x 1-x 2,x 2-x 1,x 3-x 4,x 4-x 3,0] := by
  funext i
  fin_cases i <;> norm_num [lap,grad,repInc,repA,repB,repW,edgeInc,Fin.sum_univ_succ] <;> ring

theorem rep_cap_lap (t : ℕ) (ht : t < 3) (x : Fin 6 → ℝ) :
    sqNorm (lap (repInc t) (repW t) x) ≤ 2*energy (repInc t) (repW t) x := by
  by_cases ht' : t < 2
  · rw [rep_lap01 t ht',rep_energy01 t ht',norm6]
    simp
    nlinarith
  · have he : t=2 := by omega
    subst t
    rw [rep_lap2,rep_energy2,norm6]
    simp
    nlinarith

/-- The union graph has no nonzero mean-zero vector with zero aggregate
energy: the weighted edges connect the entire path. -/
theorem rep_zero_energy (x : Fin 6 → ℝ) (hzero : ∑ i, x i = 0)
    (h : ∑ t ∈ range 3, energy (repInc t) (repW t) x = 0) : x = 0 := by
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_zero,zero_add,rep_energy01 0 (by decide) x,
    rep_energy01 1 (by decide) x,rep_energy2] at h
  have h01 : x 0=x 1 := by
    apply sub_eq_zero.mp
    apply pow_eq_zero (n := 2)
    nlinarith [sq_nonneg (x 0-x 1),sq_nonneg (x 2-x 3),
    sq_nonneg (x 4-x 5),sq_nonneg (x 1-x 2),sq_nonneg (x 3-x 4)]
  have h23 : x 2=x 3 := by
    apply sub_eq_zero.mp
    apply pow_eq_zero (n := 2)
    nlinarith [sq_nonneg (x 0-x 1),sq_nonneg (x 2-x 3),
    sq_nonneg (x 4-x 5),sq_nonneg (x 1-x 2),sq_nonneg (x 3-x 4)]
  have h45 : x 4=x 5 := by
    apply sub_eq_zero.mp
    apply pow_eq_zero (n := 2)
    nlinarith [sq_nonneg (x 0-x 1),sq_nonneg (x 2-x 3),
    sq_nonneg (x 4-x 5),sq_nonneg (x 1-x 2),sq_nonneg (x 3-x 4)]
  have h12 : x 1=x 2 := by
    apply sub_eq_zero.mp
    apply pow_eq_zero (n := 2)
    nlinarith [sq_nonneg (x 0-x 1),sq_nonneg (x 2-x 3),
    sq_nonneg (x 4-x 5),sq_nonneg (x 1-x 2),sq_nonneg (x 3-x 4)]
  have h34 : x 3=x 4 := by
    apply sub_eq_zero.mp
    apply pow_eq_zero (n := 2)
    nlinarith [sq_nonneg (x 0-x 1),sq_nonneg (x 2-x 3),
    sq_nonneg (x 4-x 5),sq_nonneg (x 1-x 2),sq_nonneg (x 3-x 4)]
  simp [Fin.sum_univ_succ] at hzero
  funext i
  fin_cases i <;> simp <;> linarith

#print axioms alt_overlap
#print axioms alt_overlap_contraction
#print axioms alt_overlap_smaller
#print axioms rep_overlap
#print axioms repeated_matching_overlap_larger
#print axioms rep_cap_energy
#print axioms rep_cap_lap
#print axioms rep_zero_energy

end Svyable.SwitchingConsensus
