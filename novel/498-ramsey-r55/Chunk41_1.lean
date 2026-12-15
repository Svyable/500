import Ramsey498

namespace Ramsey498

-- Chunk 1 of the cert41 kernel check: first vertices 6..11.
set_option maxHeartbeats 0 in
theorem chunk41_1 :
    loopA cert41 41 (2 ^ 41 - 1) 6 6 = true := by
  decide +kernel

#print axioms chunk41_1

end Ramsey498
