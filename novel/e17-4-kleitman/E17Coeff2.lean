import E17Defs

set_option maxRecDepth 1000000

namespace E17

theorem coeffCheck8_true :
    checkChunkAux 8 (coeffChunkTree 8) 8192 = true := by
  decide +kernel

theorem coeffCheck9_true :
    checkChunkAux 9 (coeffChunkTree 9) 8192 = true := by
  decide +kernel

theorem coeffCheck10_true :
    checkChunkAux 10 (coeffChunkTree 10) 8192 = true := by
  decide +kernel

theorem coeffCheck11_true :
    checkChunkAux 11 (coeffChunkTree 11) 8192 = true := by
  decide +kernel

end E17
