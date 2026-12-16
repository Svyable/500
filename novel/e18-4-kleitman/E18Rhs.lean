import E18Defs

set_option maxRecDepth 1000000

namespace E18

def rhsCheck : Bool := decide (rhsTotal = 9248040)

theorem rhsCheck_true : rhsCheck = true := by decide +kernel

end E18
