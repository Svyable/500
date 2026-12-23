/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn144_b0 : checkBlockP rn144.node (block0.take 3)=true := by decide +kernel
theorem rn144_ok : rcheck rn144=true := by
  apply rcheck_blocks rn144 prefix2
  · exact prefix2_ok
  · simp only [prefix2,List.all_cons,List.all_nil,rn144_b0,Bool.and_self]
#print axioms rn144_ok
end Erdos539Twelve
