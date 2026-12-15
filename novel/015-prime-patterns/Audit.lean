import Rigid
import ElementaryStatements

namespace PrimePatterns

/-- The original repository predicate at #17, including its prime convention. -/
theorem twin_pin : ProofAtlas500.TwinPrime ↔ PrimePairs 2 := by
  simp only [ProofAtlas500.TwinPrime, PrimePairs, ProofAtlas500.IsPrime, Nat.prime_def]

theorem nearFull_twin (h : NearFull) : ProofAtlas500.TwinPrime :=
  twin_pin.mpr (consequences h).2.1

#print axioms PrimePatterns.completion_iff
#print axioms PrimePatterns.force_residue
#print axioms PrimePatterns.mask
#print axioms PrimePatterns.exact_iff_tuples
#print axioms PrimePatterns.pack_tests
#print axioms PrimePatterns.transfer
#print axioms PrimePatterns.nearFull_iff_tuples
#print axioms PrimePatterns.dickson_tuples
#print axioms PrimePatterns.dickson_sophie
#print axioms PrimePatterns.polignac_of_tuples
#print axioms PrimePatterns.twin_pin
#print axioms PrimePatterns.nearFull_twin
#print axioms PrimePatterns.consequences
#print axioms PrimePatterns.dickson_consequences
#print axioms PrimePatterns.Window.pi_le
#print axioms PrimePatterns.Window.admissible
#print axioms PrimePatterns.Window.size
#print axioms PrimePatterns.Window.inside
#print axioms PrimePatterns.Window.beats_iff
#print axioms PrimePatterns.Window.many_windows
#print axioms PrimePatterns.Window.misses_of_subadditive
#print axioms PrimePatterns.Window.fixed_width
#print axioms PrimePatterns.Window.incompatible
#print axioms PrimePatterns.Window.progression
#print axioms PrimePatterns.Window.first_exclusion
#print axioms PrimePatterns.Window.separation
#print axioms PrimePatterns.Window.packing_iff

end PrimePatterns
