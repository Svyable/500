import E18Defs

set_option maxRecDepth 1000000

namespace E18

theorem countChunk16 : countDepth2 131072 13 = (7099, 7880) := by
  decide +kernel

end E18
