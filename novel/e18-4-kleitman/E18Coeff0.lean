import E18Defs

set_option maxRecDepth 1000000

namespace E18

theorem coeffCheck0_true :
    checkChunkAux 0 (coeffChunkTree 0) 8192 = true := by
  decide +kernel

theorem coeffCheck1_true :
    checkChunkAux 1 (coeffChunkTree 1) 8192 = true := by
  decide +kernel

theorem coeffCheck2_true :
    checkChunkAux 2 (coeffChunkTree 2) 8192 = true := by
  decide +kernel

theorem coeffCheck3_true :
    checkChunkAux 3 (coeffChunkTree 3) 8192 = true := by
  decide +kernel

end E18
