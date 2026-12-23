/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRNode11
import TwelveRNode27
import TwelveRNode43
import TwelveRNode59
import TwelveRNode75
import TwelveRNode91
import TwelveRNode107
import TwelveRNode123
import TwelveRNode139
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def rshard11 : List RNode := [rn11,rn27,rn43,rn59,rn75,rn91,rn107,rn123,rn139]
theorem rshard11_ok : rshard11.all rcheck=true := by
  simp only [rshard11,List.all_cons,List.all_nil,rn11_ok,rn27_ok,rn43_ok,rn59_ok,rn75_ok,rn91_ok,rn107_ok,rn123_ok,rn139_ok,Bool.and_self]
end Erdos539Twelve
