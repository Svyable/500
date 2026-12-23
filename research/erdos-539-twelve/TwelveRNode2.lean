/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn2_b0 : checkBlockP rn2.node (block0.take 7)=true := by decide +kernel
theorem rn2_ok : rcheck rn2=true := by
  apply rcheck_blocks rn2 prefix6
  · exact prefix6_ok
  · simp only [prefix6,List.all_cons,List.all_nil,rn2_b0,Bool.and_self]
#print axioms rn2_ok
end Erdos539Twelve
