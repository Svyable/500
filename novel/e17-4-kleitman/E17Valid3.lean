import E17Defs

set_option maxRecDepth 1000000

namespace E17

theorem validCheck12_true :
    (packedGroup12.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck13_true :
    (packedGroup13.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck14_true :
    (packedGroup14.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck15_true :
    (packedGroup15.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

end E17
