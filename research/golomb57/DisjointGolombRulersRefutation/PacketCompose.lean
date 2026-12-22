import DisjointGolombRulersRefutation.Core
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
theorem rangeStep {f : ℕ → Bool} {n s : ℕ}
    (h₁ : f s = true) (h₂ : allRangeGo n (s + 1) f = true) :
    allRangeGo (n + 1) s f = true := by
  change (f s && allRangeGo n (s + 1) f) = true
  rw [h₁, h₂]
  rfl
theorem rangeEnd (f : ℕ → Bool) (s : ℕ) : allRangeGo 0 s f = true := rfl
end DisjointGolombRulersRefutation
