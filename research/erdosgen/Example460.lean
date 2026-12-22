import Spine
namespace ErdosGen

-- Declare the actual propositions, not just names of the problems.
-- The assumptions are intentionally parameters: no assertion that the #460 wall is solved.
section
variable (F G lower : ℕ → ℝ) (C : ℝ)
variable (gap : ∀ n, |F n - G n| ≤ C) (dom : ∀ n, lower n ≤ G n)

def claimPort (P : Prop) : Port := ⟨Unit, fun _ => P⟩

def lowerToCore : Edge (claimPort (Diverges lower)) (claimPort (Diverges G)) :=
  ⟨id, fun _ h => by
    intro M
    obtain ⟨N, hN⟩ := h M
    exact ⟨N, fun n hn => lt_of_lt_of_le (hN n hn) (dom n)⟩⟩

def coreToFull : Edge (claimPort (Diverges G)) (claimPort (Diverges F)) :=
  ⟨id, fun _ h => (diverges_of_bounded_gap C gap).mpr h⟩

def fullToCore : Edge (claimPort (Diverges F)) (claimPort (Diverges G)) :=
  ⟨id, fun _ h => (diverges_of_bounded_gap C gap).mp h⟩

include gap dom in
theorem erdos460_composition (h : Diverges lower) : Diverges F :=
  ((lowerToCore G lower dom).then (coreToFull F G C gap)).sound () h

include gap in
theorem erdos460_failure_transfer (h : ¬ Diverges F) : ¬ Diverges G :=
  no_source_of_no_target (coreToFull F G C gap) (fun _ => h) ()

include gap in
theorem erdos460_equivalence : Diverges F ↔ Diverges G :=
  ⟨(fullToCore F G C gap).sound (), (coreToFull F G C gap).sound ()⟩
end
#print axioms erdos460_composition
#print axioms erdos460_failure_transfer
#print axioms erdos460_equivalence
end ErdosGen
