import E18Defs

set_option maxRecDepth 1000000

namespace E18

theorem countChunk25 : countDepth2 204800 13 = (8100, 8179) := by
  decide +kernel

end E18
