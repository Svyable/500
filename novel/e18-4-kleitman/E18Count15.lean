import E18Defs

set_option maxRecDepth 1000000

namespace E18

theorem countChunk15 : countDepth2 122880 13 = (8178, 8191) := by
  decide +kernel

end E18
