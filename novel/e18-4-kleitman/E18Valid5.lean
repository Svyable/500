import E18Defs

set_option maxRecDepth 1000000

namespace E18

theorem validCheck20_true :
    (packedGroup20.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck21_true :
    (packedGroup21.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck22_true :
    (packedGroup22.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck23_true :
    (packedGroup23.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

end E18
