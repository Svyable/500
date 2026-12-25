/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleDetour

set_option maxHeartbeats 5000000

namespace Erdos934Subcubic

/-- The aggregate Y--Z charge eliminates degree-one Z centers.
The input counts are induced by the actual eventual tube; the lemma
does not assert their existence. -/
theorem no_single_label_centers (e A B D : ℕ)
    (hN : A+B+D=10) (hLabels : A+2*B+3*D+2*e=24)
    (hPay : 5*A≤2*e) : e≤2 ∧ A=0 ∧ B=6+2*e ∧ D+2*e=4 := by
  omega

/-- Normalized final tariff. a0,a1,a2 are the opposite-branch
matching counts, x0,x1,x2 count opposite-label pairs, and s0,...,s5
count same-parity incidences.  Every row is an actual per-branch
degree budget.  This is the exact unique integer ledger. -/
theorem unique_label_ledger
    (a0 a1 a2 x0 x1 x2 s0 s1 s2 s3 s4 s5 t0 t1 : ℕ)
    (he : a0+a1+a2≤2)
    (ht : t0+t1+2*(a0+a1+a2)=4)
    (h0 : a0+x0+s0+t0=4) (h1 : a1+x1+s1+t1=4)
    (h2 : a2+x2+s2+t0=4) (h3 : a0+x0+s3+t1=4)
    (h4 : a1+x1+s4+t0=4) (h5 : a2+x2+s5+t1=4)
    (hs0 : s0≤a0 ∧ s0≤a2+a1) (hs1 : s1≤a1 ∧ s1≤a0+a2)
    (hs2 : s2≤a2 ∧ s2≤a1+a0) (hs3 : s3≤a0 ∧ s3≤a2+a1)
    (hs4 : s4≤a1 ∧ s4≤a0+a2) (hs5 : s5≤a2 ∧ s5≤a1+a0)
    (hx0 : 0<a0 → x0≤1) (hx1 : 0<a1 → x1≤1) (hx2 : 0<a2 → x2≤1) :
    a0=0 ∧ a1=0 ∧ a2=0 ∧ x0=2 ∧ x1=2 ∧ x2=2 ∧
      s0=0 ∧ s1=0 ∧ s2=0 ∧ s3=0 ∧ s4=0 ∧ s5=0 ∧ t0=2 ∧ t1=2 := by
  have za0 : a0=0 := by
    by_contra h
    have hh := hx0 (by omega)
    omega
  have za1 : a1=0 := by
    by_contra h
    have hh := hx1 (by omega)
    omega
  have za2 : a2=0 := by
    by_contra h
    have hh := hx2 (by omega)
    omega
  refine ⟨za0,za1,za2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

/-- Regression control: deleting the opposite-pair cap permits a
positive matching count. The cap is therefore load-bearing. -/
example : ∃ a0 a1 a2 x0 x1 x2 s0 s1 s2 s3 s4 s5 t0 t1 : ℕ,
    0<a0 ∧ a0+a1+a2≤2 ∧ t0+t1+2*(a0+a1+a2)=4 ∧
    a0+x0+s0+t0=4 ∧ a1+x1+s1+t1=4 ∧
    a2+x2+s2+t0=4 ∧ a0+x0+s3+t1=4 ∧
    a1+x1+s4+t0=4 ∧ a2+x2+s5+t1=4 ∧
    s0≤a0 ∧ s0≤a2+a1 ∧ s1≤a1 ∧ s1≤a0+a2 ∧
    s2≤a2 ∧ s2≤a1+a0 ∧ s3≤a0 ∧ s3≤a2+a1 ∧
    s4≤a1 ∧ s4≤a0+a2 ∧ s5≤a2 ∧ s5≤a1+a0 := by
  exact ⟨1,0,0,2,3,3,0,0,0,0,0,0,1,1,by decide⟩

#print axioms no_single_label_centers
#print axioms unique_label_ledger
end Erdos934Subcubic
