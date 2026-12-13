import Rigid
import Frontier
import Interior
import Incidence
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

#print axioms PrimePatterns.Bitmap.count
#print axioms PrimePatterns.Bitmap.pi_bound
#print axioms PrimePatterns.Bitmap.admissible
#print axioms PrimePatterns.Intervals.minmax
#print axioms PrimePatterns.Intervals.single_witness
#print axioms PrimePatterns.Intervals.ratio_iff
#print axioms PrimePatterns.Intervals.subadditive_iff
#print axioms PrimePatterns.Gain.legal_barrier
#print axioms PrimePatterns.Incidence.moment
#print axioms PrimePatterns.Gain.amplify
#print axioms PrimePatterns.Gain.barrier
#print axioms PrimePatterns.Phase.lower_bound
#print axioms PrimePatterns.Phase.overlap
#print axioms PrimePatterns.Phase.unique_exception
#print axioms PrimePatterns.Dense.admissible
#print axioms PrimePatterns.Dense.inside
#print axioms PrimePatterns.Dense.size
#print axioms PrimePatterns.Dense.pi_le
#print axioms PrimePatterns.Dense.surplus
#print axioms PrimePatterns.Dense.many
#print axioms PrimePatterns.Dense.loss
#print axioms PrimePatterns.Dense.miss_floor
#print axioms PrimePatterns.Dense.factor_eight
#print axioms PrimePatterns.Dense.checked_columns
#print axioms PrimePatterns.Dense.forced
#print axioms PrimePatterns.Dense.near_phase
#print axioms PrimePatterns.Dense.near_bound
#print axioms PrimePatterns.Dense.target

#print axioms PrimePatterns.Interior.size
#print axioms PrimePatterns.Interior.inside
#print axioms PrimePatterns.Interior.admissible
#print axioms PrimePatterns.Interior.pi_le
#print axioms PrimePatterns.Interior.surplus
#print axioms PrimePatterns.Interior.loss
#print axioms PrimePatterns.Interior.many
#print axioms PrimePatterns.Interior.miss_floor
#print axioms PrimePatterns.Interior.inner_excess

end PrimePatterns
