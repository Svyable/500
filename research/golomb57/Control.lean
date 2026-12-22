import DisjointGolombRulersRefutation.Core
open DisjointGolombRulersRefutation.Core
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem actual_ruler_rejected_as_exhaustion : check10ForLg1g9g2 0 55 1 2 5 = false := by decide +kernel
#print axioms actual_ruler_rejected_as_exhaustion
