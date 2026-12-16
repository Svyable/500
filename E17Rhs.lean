import E17Defs

set_option maxRecDepth 1000000

namespace E17

def rhsCheck : Bool := decide (rhsTotal = 7218676)

theorem rhsCheck_true : rhsCheck = true := by decide +kernel

end E17
