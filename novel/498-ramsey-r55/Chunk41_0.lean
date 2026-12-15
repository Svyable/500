import Ramsey498

namespace Ramsey498

-- Chunk 0 of the cert41 kernel check: first vertices 0..5.
set_option maxHeartbeats 0 in
theorem chunk41_0 :
    loopA cert41 41 (2 ^ 41 - 1) 0 6 = true := by
  decide +kernel

#print axioms chunk41_0

end Ramsey498
