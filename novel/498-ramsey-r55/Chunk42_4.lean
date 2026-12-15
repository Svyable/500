import Ramsey498

namespace Ramsey498

-- Chunk 4 of the cert42 kernel check: first vertices 24..29.
set_option maxHeartbeats 0 in
theorem chunk42_4 :
    loopA cert42 42 (2 ^ 42 - 1) 24 6 = true := by
  decide +kernel

#print axioms chunk42_4

end Ramsey498
