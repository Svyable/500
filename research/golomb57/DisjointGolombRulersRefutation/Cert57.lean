import DisjointGolombRulersRefutation.Core
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def checkPair (mode L : ℕ) : Bool :=
  allRange 1 (2 * L - 102) fun g1 =>
    allRange 1 (2 * L - 101 - g1) fun g9 =>
      check10ForLg1g9 mode L g1 g9

end DisjointGolombRulersRefutation
