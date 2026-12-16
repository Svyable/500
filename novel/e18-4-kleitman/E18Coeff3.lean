import E18Defs

set_option maxRecDepth 1000000

namespace E18

theorem coeffCheck12_true :
    checkChunkAux 12 (coeffChunkTree 12) 8192 = true := by
  decide +kernel

theorem coeffCheck13_true :
    checkChunkAux 13 (coeffChunkTree 13) 8192 = true := by
  decide +kernel

theorem coeffCheck14_true :
    checkChunkAux 14 (coeffChunkTree 14) 8192 = true := by
  decide +kernel

theorem coeffCheck15_true :
    checkChunkAux 15 (coeffChunkTree 15) 8192 = true := by
  decide +kernel

end E18
