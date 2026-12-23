module
public import QuenchCerts.ULabels
public import QuenchCerts.Constant_89c
@[expose] public section
namespace QuenchCerts

/-- Exact density on branch head efe4656. -/
def previous : ℚ := (1242667858732090558877255708886411456280615084744906658889050658422974289623654326190327580130276329265266515869064539252880354911517510495151951711388455295583397166690142784096185750040366444163764881012438094803778461827995227467201691414609306369044116571375663433499351615969549242555388448229927564462038372013105085762048320452910270661392228705295814722993687302853011780734198597360797629481241511308715027091874167487839404132577469208146030493011 : ℚ) / 27487790694400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def radius : ℚ := 1/10^54
/-- A larger neighborhood beats the 135935/313467 comparison value. -/
theorem family_beats_arifuddin (A : OddTable) {r : ℚ} (hr : 0 ≤ r) (cap : r ≤ 3/10^16) :
    graphonK6Density (tilted A r) <
      (177317484356058583191507813054634696381717660665298943 : ℚ) /
      3922259566132139792965847407095371200939231757396361609216 := by
  have h := tilted_bound A hr (cap.trans (by norm_num))
  rw [graphonK6Density_W89c] at h
  have hs : r^2 ≤ (3/10^16 : ℚ)^2 := by
    rw [sq, sq]
    exact mul_le_mul cap cap hr (by norm_num)
  refine lt_of_le_of_lt (h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℚ) ≤ 210)) _)) ?_
  norm_num

#print axioms family_beats_arifuddin

theorem family_improves (A : OddTable) :
    graphonK6Density (tilted A radius) + 1/10^106 < previous := by
  have h := tilted_bound A (r := radius) (by norm_num [radius]) (by norm_num [radius])
  rw [graphonK6Density_W89c] at h
  refine lt_of_le_of_lt (add_le_add_left h _) ?_
  norm_num [previous,radius]

def twoLabel := tilted interaction radius

theorem twoLabel_improves :
    graphonK6Density twoLabel + 1/10^106 < previous ∧
    entry radius 0 0 - entry radius 1 0 - entry radius 0 2 + entry radius 1 2 ≠ 0 ∧
    entry radius 0 0 ≠ entry radius 1 1 := by
  refine ⟨family_improves interaction, ?_, ?_⟩
  · rw [(genuine radius).1]
    norm_num [radius]
  · apply sub_ne_zero.mp
    rw [(genuine radius).2]
    norm_num [radius]

theorem twoLabel_valid (i j : Fin 2048) :
    0 ≤ twoLabel i j ∧ twoLabel i j ≤ 1 :=
  tilted_unit interaction (by norm_num [radius]) (by norm_num [radius]) i j

theorem twoLabel_ramsey :
    ramseyMultiplicityK6 ≤ (graphonK6Density twoLabel : ℝ) ∧
    (graphonK6Density twoLabel : ℝ) + 1/10^106 < (previous : ℝ) := by
  refine ⟨ramseyMultiplicityK6_le_of_graphon (by decide) twoLabel
    (fun i j => (twoLabel_valid i j).1) (fun i j => (twoLabel_valid i j).2), ?_⟩
  have h := Rat.cast_lt (K := ℝ) |>.mpr twoLabel_improves.1
  push_cast at h
  exact h

theorem twoLabel_finite (n : ℕ) (hn : 6 ≤ n) :
    ∃ c : EdgeColoring n, (monoK6Count n c : ℚ) <
      (Nat.choose n 6 : ℚ) * (previous - 1/10^106) := by
  obtain ⟨c,hc⟩ := exists_coloring_le_graphonK6Density (by decide) twoLabel
    (fun i j => (twoLabel_valid i j).1) (fun i j => (twoLabel_valid i j).2) n hn
  exact ⟨c,lt_of_le_of_lt hc (mul_lt_mul_of_pos_left (lt_sub_iff_add_lt.mpr twoLabel_improves.1)
    (Nat.cast_pos.mpr (Nat.choose_pos hn)))⟩

#print axioms family_improves
#print axioms twoLabel_improves
#print axioms twoLabel_ramsey
#print axioms twoLabel_finite
end QuenchCerts
