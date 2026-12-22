import BlockSeed
import Assembly

namespace Grow
open Eight

theorem exhausted50 : Exhausted 50 :=
  Blocks.exhaustion (by decide) Blocks.closed50

/-- Both fourth-block choices are impossible, since even their common
three-block prefix is impossible in a clean graph of this size. -/
theorem noHex50 {n} (G : Graph n) (sm : n ≤ 50) (h4 : ¬ Cycle G 4)
    (h8 : ¬ Cycle G 8) (h16 : ¬ Cycle G 16) : ¬ Cycle G 6 :=
  fun six => Blocks.closed50 (Blocks.ready (by decide) sm ⟨h4,h8,h16⟩ six)

/-- Any nonempty cubic bipartite graph avoiding simple cycles of lengths
4, 8 and 16 has order at least 102. No connectedness hypothesis. -/
theorem order102 {n} (G : Graph n) (hn : 0 < n) (h4 : ¬ Cycle G 4)
    (h8 : ¬ Cycle G 8) (h16 : ¬ Cycle G 16) : 102 ≤ 2*n :=
  order102_of_exhaustion exhausted50 G hn h4 h8 h16

end Grow
#print axioms Grow.exhausted50
#print axioms Grow.noHex50
#print axioms Grow.order102
