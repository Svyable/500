import E18Defs

set_option maxRecDepth 1000000

namespace E18

theorem coeffCheck20_true :
    checkChunkAux 20 (coeffChunkTree 20) 8192 = true := by
  decide +kernel

theorem coeffCheck21_true :
    checkChunkAux 21 (coeffChunkTree 21) 8192 = true := by
  decide +kernel

theorem coeffCheck22_true :
    checkChunkAux 22 (coeffChunkTree 22) 8192 = true := by
  decide +kernel

theorem coeffCheck23_true :
    checkChunkAux 23 (coeffChunkTree 23) 8192 = true := by
  decide +kernel

end E18
