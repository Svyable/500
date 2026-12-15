import E17Defs

set_option maxRecDepth 1000000

namespace E17

theorem countChunk6 : countDepth2 49152 13 = (7814, 8123) := by
  decide +kernel

end E17
