import Example460
namespace ErdosGen.Generated
variable (F G lower : ℕ → ℝ) (C : ℝ)
variable (gap : ∀ n, |F n - G n| ≤ C) (dom : ∀ n, lower n ≤ G n)
include dom gap in
def lower_core_to_core_full : Edge (claimPort (Diverges lower)) (claimPort (Diverges F)) :=
  (lowerToCore G lower dom).then (coreToFull F G C gap)
#print axioms lower_core_to_core_full
include gap in
def core_full_to_full_core : Edge (claimPort (Diverges G)) (claimPort (Diverges G)) :=
  (coreToFull F G C gap).then (fullToCore F G C gap)
#print axioms core_full_to_full_core
include gap in
def full_core_to_core_full : Edge (claimPort (Diverges F)) (claimPort (Diverges F)) :=
  (fullToCore F G C gap).then (coreToFull F G C gap)
#print axioms full_core_to_core_full
end ErdosGen.Generated
