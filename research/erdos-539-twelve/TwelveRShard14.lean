/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRNode14
import TwelveRNode30
import TwelveRNode46
import TwelveRNode62
import TwelveRNode78
import TwelveRNode94
import TwelveRNode110
import TwelveRNode126
import TwelveRNode142
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def rshard14 : List RNode := [rn14,rn30,rn46,rn62,rn78,rn94,rn110,rn126,rn142]
theorem rshard14_ok : rshard14.all rcheck=true := by
  simp only [rshard14,List.all_cons,List.all_nil,rn14_ok,rn30_ok,rn46_ok,rn62_ok,rn78_ok,rn94_ok,rn110_ok,rn126_ok,rn142_ok,Bool.and_self]
end Erdos539Twelve
