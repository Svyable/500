import FormalConjectures.ErdosProblems.«1097»
import ZongIntegerPowers

/-! Native FC transport of the registered Zong lower bound, using exactly
the existing FC #10610 graph-to-AP lemma and its signed convention. -/

open Finset Erdos1097 ZongIntegerBridge ZongIntegerPowers

namespace ZongFC1097

theorem unbounded_ap_lower {c : ℝ} (h0 : 0 ≤ c)
    (hc : c < Real.log (2 * Real.sqrt 3) / Real.log 2) (N : ℕ) :
    ∃ A : Finset ℤ, N < A.card ∧
      2 * ((A.card : ℝ)/3)^c < ((CommonDifferencesThreeTermAP A).ncard : ℝ) := by
  obtain ⟨G,hG,hgap⟩ := unbounded_integer_examples h0 hc (N^2)
  obtain ⟨A,hsize,hd⟩ := Erdos1097.erdos_1097.variants.graph_to_ap G
  change 2*differences G ≤ (CommonDifferencesThreeTermAP A).ncard at hd
  have hA : N < A.card := by
    by_contra h
    have hsq := Nat.pow_le_pow_left (Nat.le_of_not_gt h) 2
    have hw := Erdos1097.erdos_1097.variants.weaker A
    omega
  have hx : (G.image Prod.fst).card ≤ width G :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hy : (G.image Prod.snd).card ≤ width G :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hz : (GraphSums G).card ≤ width G := le_max_right _ _
  have hsizeW : A.card ≤ 3*width G := by omega
  have hsizeR : (A.card:ℝ) ≤ 3*(width G:ℝ) := by exact_mod_cast hsizeW
  have hsmall : (A.card:ℝ)/3 ≤ (width G:ℝ) := by linarith only [hsizeR]
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ (A.card:ℝ)/3) hsmall h0
  have hdR : 2*(differences G:ℝ) ≤ ((CommonDifferencesThreeTermAP A).ncard : ℝ) := by exact_mod_cast hd
  exact ⟨A,hA,by linarith only [hpow,hgap,hdR]⟩

#print axioms Erdos1097.erdos_1097.variants.graph_to_ap
#print axioms Erdos1097.erdos_1097.variants.weaker
#print axioms unbounded_ap_lower

end ZongFC1097
