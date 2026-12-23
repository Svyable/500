/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRNode12
import TwelveRNode28
import TwelveRNode44
import TwelveRNode60
import TwelveRNode76
import TwelveRNode92
import TwelveRNode108
import TwelveRNode124
import TwelveRNode140
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def rshard12 : List RNode := [rn12,rn28,rn44,rn60,rn76,rn92,rn108,rn124,rn140]
theorem rshard12_ok : rshard12.all rcheck=true := by
  simp only [rshard12,List.all_cons,List.all_nil,rn12_ok,rn28_ok,rn44_ok,rn60_ok,rn76_ok,rn92_ok,rn108_ok,rn124_ok,rn140_ok,Bool.and_self]
end Erdos539Twelve
