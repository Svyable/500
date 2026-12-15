import Ramsey498

namespace Ramsey498

-- Chunk 3 of the cert41 kernel check: first vertices 18..23.
set_option maxHeartbeats 0 in
theorem chunk41_3 :
    loopA cert41 41 (2 ^ 41 - 1) 18 6 = true := by
  decide +kernel

#print axioms chunk41_3

end Ramsey498
