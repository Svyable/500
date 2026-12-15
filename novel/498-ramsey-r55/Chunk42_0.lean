import Ramsey498

namespace Ramsey498

-- Chunk 0 of the cert42 kernel check: first vertices 0..5.
set_option maxHeartbeats 0 in
theorem chunk42_0 :
    loopA cert42 42 (2 ^ 42 - 1) 0 6 = true := by
  decide +kernel

#print axioms chunk42_0

end Ramsey498
