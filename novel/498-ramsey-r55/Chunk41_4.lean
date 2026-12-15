import Ramsey498

namespace Ramsey498

-- Chunk 4 of the cert41 kernel check: first vertices 24..29.
set_option maxHeartbeats 0 in
theorem chunk41_4 :
    loopA cert41 41 (2 ^ 41 - 1) 24 6 = true := by
  decide +kernel

#print axioms chunk41_4

end Ramsey498
