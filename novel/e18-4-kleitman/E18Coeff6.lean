import E18Defs

set_option maxRecDepth 1000000

namespace E18

theorem coeffCheck24_true :
    checkChunkAux 24 (coeffChunkTree 24) 8192 = true := by
  decide +kernel

theorem coeffCheck25_true :
    checkChunkAux 25 (coeffChunkTree 25) 8192 = true := by
  decide +kernel

theorem coeffCheck26_true :
    checkChunkAux 26 (coeffChunkTree 26) 8192 = true := by
  decide +kernel

theorem coeffCheck27_true :
    checkChunkAux 27 (coeffChunkTree 27) 8192 = true := by
  decide +kernel

end E18
