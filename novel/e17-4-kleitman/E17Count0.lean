import E17Defs

set_option maxRecDepth 1000000

namespace E17

theorem countChunk0 : countDepth2 0 13 = (5812, 7495) := by
  decide +kernel

end E17
