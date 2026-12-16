import E18Defs

set_option maxRecDepth 1000000

namespace E18

theorem countChunk2 : countDepth2 16384 13 = (7099, 7880) := by
  decide +kernel

end E18
