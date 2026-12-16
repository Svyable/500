import E17Defs

set_option maxRecDepth 1000000

namespace E17

theorem countChunk2 : countDepth2 16384 13 = (7099, 7936) := by
  decide +kernel

end E17
