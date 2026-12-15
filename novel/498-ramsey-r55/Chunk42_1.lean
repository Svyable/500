import Ramsey498

namespace Ramsey498

-- Chunk 1 of the cert42 kernel check: first vertices 6..11.
set_option maxHeartbeats 0 in
theorem chunk42_1 :
    loopA cert42 42 (2 ^ 42 - 1) 6 6 = true := by
  decide +kernel

#print axioms chunk42_1

end Ramsey498
