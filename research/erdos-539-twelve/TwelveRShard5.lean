/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRNode5
import TwelveRNode21
import TwelveRNode37
import TwelveRNode53
import TwelveRNode69
import TwelveRNode85
import TwelveRNode101
import TwelveRNode117
import TwelveRNode133
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def rshard5 : List RNode := [rn5,rn21,rn37,rn53,rn69,rn85,rn101,rn117,rn133]
theorem rshard5_ok : rshard5.all rcheck=true := by
  simp only [rshard5,List.all_cons,List.all_nil,rn5_ok,rn21_ok,rn37_ok,rn53_ok,rn69_ok,rn85_ok,rn101_ok,rn117_ok,rn133_ok,Bool.and_self]
end Erdos539Twelve
