import Ramsey498

namespace Ramsey498

-- Chunk 6 of the cert41 kernel check: first vertices 36..40.
set_option maxHeartbeats 0 in
theorem chunk41_6 :
    loopA cert41 41 (2 ^ 41 - 1) 36 5 = true := by
  decide +kernel

#print axioms chunk41_6

end Ramsey498
