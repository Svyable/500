module
public import FCBridge
@[expose] public section
namespace Erdos80
/-- Exact quarter-density values in the triangle-covered model of FC #80.
The infinite residue family is for k≥1 only; 5, 11 and 17 are separate exact orders. -/
theorem quarter_exact :
    (∀ k : ℕ, 0 < k → f (1/4) (12*k+4) = 2*k+1) ∧
    f (1/4) 5 = 2 ∧ f (1/4) 11 = 3 ∧ f (1/4) 17 = 4 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro k hk
    apply FCQuarter.fc_of_leastLevel (by omega)
    exact Erdos600.residue_four_exact k hk
  · exact FCQuarter.fc_of_leastLevel (by decide) Erdos600.quarter_five_exact
  · exact FCQuarter.fc_of_leastLevel (by decide) Erdos600.quarter_eleven_exact
  · exact FCQuarter.fc_of_leastLevel (by decide) Erdos600.quarter_seventeen_exact
end Erdos80

#print axioms Erdos80.quarter_exact
