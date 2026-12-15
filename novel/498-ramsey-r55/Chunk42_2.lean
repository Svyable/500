import Ramsey498

namespace Ramsey498

-- Chunk 2 of the cert42 kernel check: first vertices 12..17.
set_option maxHeartbeats 0 in
theorem chunk42_2 :
    loopA cert42 42 (2 ^ 42 - 1) 12 6 = true := by
  decide +kernel

#print axioms chunk42_2

end Ramsey498
