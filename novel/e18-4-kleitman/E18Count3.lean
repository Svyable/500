import E18Defs

set_option maxRecDepth 1000000

namespace E18

theorem countChunk3 : countDepth2 24576 13 = (7814, 8112) := by
  decide +kernel

end E18
