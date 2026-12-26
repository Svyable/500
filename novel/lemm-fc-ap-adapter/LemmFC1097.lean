import FormalConjectures.ErdosProblems.«1097»
import LemmScalarAmplification

/-! Exact FC #1097 vocabulary adapter. The existing FC graph-to-AP theorem
(merged Svyable PR #10610) is consumed unchanged. The main externally
solved conjecture is not used. This is the classical Lemm/Ruzsa finite
lower-bound witness, not a novelty or optimal exponent claim. -/

open Finset Erdos1097 LemmScalarAmplification

namespace LemmFC1097

/-- Arbitrarily large integer sets realize the explicit exponent in the
actual signed, nonzero progression-difference predicate of FC #1097. -/
theorem unbounded_ap_lower (N : ℕ) :
    ∃ A : Finset ℤ, N < A.card ∧
      2 * ((A.card : ℝ) / 3) ^ ((1778988 : ℝ) / 1000000) <
        ((CommonDifferencesThreeTermAP A).ncard : ℝ) := by
  obtain ⟨G, hG, hgap⟩ := scalar_card_power (N^2)
  let D := (GraphDifferences G).card
  change N^2 < D at hG
  obtain ⟨A, hsize, hd⟩ := Erdos1097.erdos_1097.variants.graph_to_ap G
  change 2*D ≤ (CommonDifferencesThreeTermAP A).ncard at hd
  have hA : N < A.card := by
    by_contra h
    have hsq : A.card^2 ≤ N^2 := Nat.pow_le_pow_left (Nat.le_of_not_gt h) _
    have hw := Erdos1097.erdos_1097.variants.weaker A
    omega
  have hDnonneg : 0 ≤ (D:ℝ) := by positivity
  have hx : ((G.image Prod.fst).card : ℝ) < (D:ℝ)^((1000000:ℝ)/1778988) := hgap 0
  have hy : ((G.image Prod.snd).card : ℝ) < (D:ℝ)^((1000000:ℝ)/1778988) := hgap 1
  have hz : ((GraphSums G).card : ℝ) < (D:ℝ)^((1000000:ℝ)/1778988) := hgap 2
  have hsize' : (A.card:ℝ) ≤ (G.image Prod.fst).card + (G.image Prod.snd).card + (GraphSums G).card := by
    exact_mod_cast hsize
  have hlt : (A.card:ℝ)/3 < (D:ℝ)^((1000000:ℝ)/1778988) := by
    linarith only [hsize',hx,hy,hz]
  have hp := Real.rpow_lt_rpow (by positivity : 0 ≤ (A.card:ℝ)/3) hlt
    (by norm_num : 0 < (1778988:ℝ)/1000000)
  rw [← Real.rpow_mul hDnonneg, show ((1000000:ℝ)/1778988) * ((1778988:ℝ)/1000000) = 1 by norm_num,
    Real.rpow_one] at hp
  have hd' : 2*(D:ℝ) ≤ ((CommonDifferencesThreeTermAP A).ncard : ℝ) := by exact_mod_cast hd
  exact ⟨A,hA,by linarith only [hp,hd']⟩

#print axioms Erdos1097.erdos_1097.variants.graph_to_ap
#print axioms Erdos1097.erdos_1097.variants.weaker
#print axioms unbounded_ap_lower

end LemmFC1097
