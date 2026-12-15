import E17Defs

set_option maxRecDepth 1000000

namespace E17

theorem validCheck4_true :
    (packedGroup4.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck5_true :
    (packedGroup5.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck6_true :
    (packedGroup6.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

theorem validCheck7_true :
    (packedGroup7.flatMap decodeChunk).all Row.validB = true := by
  decide +kernel

end E17
