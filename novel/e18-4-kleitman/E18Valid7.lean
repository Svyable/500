import E18Defs

set_option maxRecDepth 1000000

namespace E18

theorem validCheck28_true :
    (packedGroup28.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck29_true :
    (packedGroup29.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck30_true :
    (packedGroup30.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck31_true :
    (packedGroup31.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

end E18
