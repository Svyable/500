import E17Defs

set_option maxRecDepth 1000000

namespace E17

theorem countChunk5 : countDepth2 40960 13 = (7814, 8123) := by
  decide +kernel

end E17
