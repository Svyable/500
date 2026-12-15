import E17Defs

set_option maxRecDepth 1000000

namespace E17

theorem validCheck0_true :
    (packedGroup0.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck1_true :
    (packedGroup1.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck2_true :
    (packedGroup2.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck3_true :
    (packedGroup3.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

end E17
