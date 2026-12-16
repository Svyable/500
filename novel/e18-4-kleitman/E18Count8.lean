import E18Defs

set_option maxRecDepth 1000000

namespace E18

theorem countChunk8 : countDepth2 65536 13 = (7099, 7880) := by
  decide +kernel

end E18
