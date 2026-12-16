import E17Defs

set_option maxRecDepth 1000000

namespace E17

theorem countChunk4 : countDepth2 32768 13 = (7099, 7936) := by
  decide +kernel

end E17
