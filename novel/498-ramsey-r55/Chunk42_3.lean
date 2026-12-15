import Ramsey498

namespace Ramsey498

-- Chunk 3 of the cert42 kernel check: first vertices 18..23.
set_option maxHeartbeats 0 in
theorem chunk42_3 :
    loopA cert42 42 (2 ^ 42 - 1) 18 6 = true := by
  decide +kernel

#print axioms chunk42_3

end Ramsey498
