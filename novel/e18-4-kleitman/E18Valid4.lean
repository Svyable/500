import E18Defs

set_option maxRecDepth 1000000

namespace E18

theorem validCheck16_true :
    (packedGroup16.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck17_true :
    (packedGroup17.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck18_true :
    (packedGroup18.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck19_true :
    (packedGroup19.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

end E18
