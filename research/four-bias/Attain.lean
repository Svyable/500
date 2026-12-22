import Exact
import Support
namespace FourBias
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem exampleCount : count example9 = 27 := by
  unfold count
  decide +kernel
#print axioms exampleCount
end FourBias
