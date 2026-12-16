import E18Defs

set_option maxRecDepth 1000000

namespace E18

theorem validCheck24_true :
    (packedGroup24.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck25_true :
    (packedGroup25.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck26_true :
    (packedGroup26.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck27_true :
    (packedGroup27.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

end E18
