/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRNode4
import TwelveRNode20
import TwelveRNode36
import TwelveRNode52
import TwelveRNode68
import TwelveRNode84
import TwelveRNode100
import TwelveRNode116
import TwelveRNode132
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def rshard4 : List RNode := [rn4,rn20,rn36,rn52,rn68,rn84,rn100,rn116,rn132]
theorem rshard4_ok : rshard4.all rcheck=true := by
  simp only [rshard4,List.all_cons,List.all_nil,rn4_ok,rn20_ok,rn36_ok,rn52_ok,rn68_ok,rn84_ok,rn100_ok,rn116_ok,rn132_ok,Bool.and_self]
end Erdos539Twelve
