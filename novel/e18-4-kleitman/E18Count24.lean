import E18Defs

set_option maxRecDepth 1000000

namespace E18

theorem countChunk24 : countDepth2 196608 13 = (7814, 8112) := by
  decide +kernel

end E18
