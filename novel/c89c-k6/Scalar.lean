import Joint
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp

namespace Joint
noncomputable section
set_option maxHeartbeats 2000000

def P (x : ℝ) :=
  1272763645952 + 321878753280*x + 321336115200*(1-x) +
  73822371840*x^2 + 58148782080*(1-x)^2 +
  11725701120*x^3 + 4411883520*(1-x)^3 +
  165150720*x^4 + 1462763520*(1-x)^4 +
  65667072*(1-x)^5 + 86507520*(1-x)^6 +
  1966080*(1-x)^8 + 1310720*(1-x)^9

def slope (x : ℝ) :=
  321878753280 - 321336115200 +
  2*73822371840*x - 2*58148782080*(1-x) +
  3*11725701120*x^2 - 3*4411883520*(1-x)^2 +
  4*165150720*x^3 - 4*1462763520*(1-x)^3 -
  5*65667072*(1-x)^4 - 6*86507520*(1-x)^5 -
  8*1966080*(1-x)^7 - 9*1310720*(1-x)^8

theorem tangent (x q : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    P q + slope q*(x-q) + 131971153920*(x-q)^2 ≤ P x := by
  have a := EdgeMeans.powers q x hq.1 hx.1
  have b := EdgeMeans.powers (1-q) (1-x) (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hx.2)
  unfold P slope
  have a2 := a 2
  have a3 := a 3
  have b2 := b 2
  have b3 := b 3
  have b4 := b 4
  have b5 := b 5
  have b7 := b 7
  have b8 := b 8
  norm_num at a2 a3 b2 b3 b4 b5 b7 b8
  linarith only [a2,a3,b2,b3,b4,b5,b7,b8]

/-- The continuous minimum and the counted family have a common lower
bound. Instantiating Counts and the two incidence hypotheses for graphons
is the external part of the proof. -/
theorem continuous_comparison :
    ∃ q ∈ Set.Icc (433/1000:ℝ) (434/1000), slope q = 0 ∧
      (∀ x ∈ Set.Icc (0:ℝ) 1, P q + 131971153920*(x-q)^2 ≤ P x) ∧
      (∀ (e : Energy) (c : Counts e) (z : Fin 192 → Face) (D m : ℝ),
        (∑ i, (z i).variance (1-q)) = 3*16384*e.V →
        P q+slope q*(m-q)+c.residual-D ≤ ∑ i, (z i).saving →
        P q+260640000*e.V ≤ D) := by
  have cont : Continuous slope := by unfold slope; fun_prop
  obtain ⟨q,hq,h⟩ := intermediate_value_Icc (by norm_num : (433/1000:ℝ) ≤ 434/1000)
    cont.continuousOn (show (0:ℝ) ∈ Set.Icc (slope (433/1000)) (slope (434/1000)) by
      constructor <;> norm_num [slope])
  refine ⟨q,hq,h,?_,?_⟩
  · intro x hx
    have u := tangent x q hx ⟨by linarith [hq.1],by linarith [hq.2]⟩
    simpa [h] using u
  · intro e c z D m inc count
    have u := rigidity c (1-q) (by linarith [hq.2]) (by linarith [hq.1])
      z inc D (P q+slope q*(m-q)) count
    simpa [h] using u

#print axioms continuous_comparison
end
end Joint
