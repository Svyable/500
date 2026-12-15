import E17Defs

set_option maxRecDepth 1000000

namespace E17

theorem countChunk3 : countDepth2 24576 13 = (7814, 8123) := by
  decide +kernel

end E17
