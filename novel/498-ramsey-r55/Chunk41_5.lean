import Ramsey498

namespace Ramsey498

-- Chunk 5 of the cert41 kernel check: first vertices 30..35.
set_option maxHeartbeats 0 in
theorem chunk41_5 :
    loopA cert41 41 (2 ^ 41 - 1) 30 6 = true := by
  decide +kernel

#print axioms chunk41_5

end Ramsey498
