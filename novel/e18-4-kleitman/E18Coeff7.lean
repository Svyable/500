import E18Defs

set_option maxRecDepth 1000000

namespace E18

theorem coeffCheck28_true :
    checkChunkAux 28 (coeffChunkTree 28) 8192 = true := by
  decide +kernel

theorem coeffCheck29_true :
    checkChunkAux 29 (coeffChunkTree 29) 8192 = true := by
  decide +kernel

theorem coeffCheck30_true :
    checkChunkAux 30 (coeffChunkTree 30) 8192 = true := by
  decide +kernel

theorem coeffCheck31_true :
    checkChunkAux 31 (coeffChunkTree 31) 8192 = true := by
  decide +kernel

end E18
