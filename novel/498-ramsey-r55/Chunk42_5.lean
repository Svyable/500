import Ramsey498

namespace Ramsey498

-- Chunk 5 of the cert42 kernel check: first vertices 30..35.
set_option maxHeartbeats 0 in
theorem chunk42_5 :
    loopA cert42 42 (2 ^ 42 - 1) 30 6 = true := by
  decide +kernel

#print axioms chunk42_5

end Ramsey498
