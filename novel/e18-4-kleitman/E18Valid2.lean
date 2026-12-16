import E18Defs

set_option maxRecDepth 1000000

namespace E18

theorem validCheck8_true :
    (packedGroup8.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck9_true :
    (packedGroup9.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck10_true :
    (packedGroup10.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck11_true :
    (packedGroup11.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

end E18
