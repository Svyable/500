import E17Defs

set_option maxRecDepth 1000000

namespace E17

theorem coeffCheck4_true :
    checkChunkAux 4 (coeffChunkTree 4) 8192 = true := by
  decide +kernel

theorem coeffCheck5_true :
    checkChunkAux 5 (coeffChunkTree 5) 8192 = true := by
  decide +kernel

theorem coeffCheck6_true :
    checkChunkAux 6 (coeffChunkTree 6) 8192 = true := by
  decide +kernel

theorem coeffCheck7_true :
    checkChunkAux 7 (coeffChunkTree 7) 8192 = true := by
  decide +kernel

end E17
