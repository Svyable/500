module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import QuenchCerts.GraphonDef
public import QuenchCerts.Witness89c
public import QuenchCerts.Algebra89c
public import QuenchCerts.BaseEval89c
public import QuenchCerts.DeltaEval89c

/- Adapted for Svyable/500 from G. Du and A. V. Parmar. See NOTICE.
   Revised probability, exact certificates and endpoints in this version. -/

@[expose] public section


namespace QuenchCerts

open Finset BigOperators

/-- Split `colorDensityReduced c` cleanly into the `H = ∅` base density and `H ≠ ∅` delta density. -/
private lemma colorDensityReduced_eq_base_add_delta (c : Bool) :
    colorDensityReduced c = baseColorDensity c + deltaColorDensity c := by
  unfold colorDensityReduced baseColorDensity deltaColorDensity baseTermW baseGraphVSum
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  have hmem : (∅ : Finset (Fin 6 × Fin 6)) ∈ (E_eq w).powerset.filter isEuler := by
    simp [Finset.mem_filter, Finset.mem_powerset, isEuler, degOdd]
  rw [← Finset.add_sum_erase _ _ hmem]
  simp only [Finset.prod_empty, mul_one, Finset.sdiff_empty]

/-- Exact monochromatic `K_6` homomorphism density of our 2,048-block witness `W89c`. -/
theorem graphonK6Density_W89c :
    graphonK6Density W89c =
      (1242667858732090558877255708886411456280615084744906658889050658422974289623654326190327580130276329265266515869064539252880354911517510495151951711388455295583397166690142784096185750040366444163764881012438094803778461827995227467201691414609306369044116571375663433499351615969549242555388448229927564462038372013105085762048320452910270661392228705295814722993687302853011780734198597360797629481241511308715027091874167487839404132577469208146030493011 : ℚ) / 27487790694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [graphonK6Density_W89c_eq_reduced,
      colorDensityReduced_eq_base_add_delta true,
      colorDensityReduced_eq_base_add_delta false]
  have hrearr :
      (baseColorDensity true + deltaColorDensity true) +
      (baseColorDensity false + deltaColorDensity false) =
      (baseColorDensity true + baseColorDensity false) +
      (deltaColorDensity true + deltaColorDensity false) := by ring
  rw [hrearr, baseColorDensity_sum, deltaColorDensity_sum]
  norm_num

/-- Main certified exact rational upper bound on `C_89c = ramseyMultiplicityK6`. -/
theorem c89c_le_exact :
    ramseyMultiplicityK6 ≤
      (1242667858732090558877255708886411456280615084744906658889050658422974289623654326190327580130276329265266515869064539252880354911517510495151951711388455295583397166690142784096185750040366444163764881012438094803778461827995227467201691414609306369044116571375663433499351615969549242555388448229927564462038372013105085762048320452910270661392228705295814722993687302853011780734198597360797629481241511308715027091874167487839404132577469208146030493011 : ℝ) / 27487790694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have h := ramseyMultiplicityK6_le_of_graphon (by decide : 0 < 2048) W89c W89c_nonneg W89c_le_one
  rw [graphonK6Density_W89c] at h
  push_cast at h
  exact h


theorem beats_arifuddin :
    ramseyMultiplicityK6 <
      (177317484356058583191507813054634696381717660665298943 : ℝ) /
      3922259566132139792965847407095371200939231757396361609216 :=
  lt_of_le_of_lt c89c_le_exact (by norm_num)

theorem refined_normalized :
    ramseyMultiplicityK6 <
      (740687762935215567873272722295767936873802593199 : ℝ) / 10^48 * (2 : ℝ)^(-14 : ℤ) :=
  lt_of_le_of_lt c89c_le_exact (by norm_num)
/-- The same strict improvement holds at every finite order, before taking limsup. -/
theorem finite_refined (n : ℕ) (hn : 6 ≤ n) :
    ∃ c : EdgeColoring n, (monoK6Count n c : ℚ) <
      (Nat.choose n 6 : ℚ) * (740687762935215567873272722295767936873802593199 / 10^48 / 2^14) := by
  obtain ⟨c,hc⟩ := exists_coloring_le_graphonK6Density (by decide : 0 < 2048)
    W89c W89c_nonneg W89c_le_one n hn
  refine ⟨c,lt_of_le_of_lt hc (mul_lt_mul_of_pos_left ?_ (Nat.cast_pos.mpr (Nat.choose_pos hn)))⟩
  rw [graphonK6Density_W89c]
  norm_num

end QuenchCerts
#print axioms QuenchCerts.finite_refined
#print axioms QuenchCerts.c89c_le_exact
#print axioms QuenchCerts.beats_arifuddin
#print axioms QuenchCerts.refined_normalized
