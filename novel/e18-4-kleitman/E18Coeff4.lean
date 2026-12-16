import E18Defs

set_option maxRecDepth 1000000

namespace E18

theorem coeffCheck16_true :
    checkChunkAux 16 (coeffChunkTree 16) 8192 = true := by
  decide +kernel

theorem coeffCheck17_true :
    checkChunkAux 17 (coeffChunkTree 17) 8192 = true := by
  decide +kernel

theorem coeffCheck18_true :
    checkChunkAux 18 (coeffChunkTree 18) 8192 = true := by
  decide +kernel

theorem coeffCheck19_true :
    checkChunkAux 19 (coeffChunkTree 19) 8192 = true := by
  decide +kernel

end E18
