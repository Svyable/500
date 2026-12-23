/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn5_b0 : checkBlockP rn5.node (block0.take 3)=true := by decide +kernel
theorem rn5_ok : rcheck rn5=true := by
  apply rcheck_blocks rn5 prefix2
  · exact prefix2_ok
  · simp only [prefix2,List.all_cons,List.all_nil,rn5_b0,Bool.and_self]
#print axioms rn5_ok
end Erdos539Twelve
