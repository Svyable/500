import E18Defs

set_option maxRecDepth 1000000

namespace E18

theorem countChunk4 : countDepth2 32768 13 = (7099, 7880) := by
  decide +kernel

end E18
