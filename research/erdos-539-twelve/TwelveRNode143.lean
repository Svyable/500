/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn143_b0 : checkBlockP rn143.node (block0.take 2)=true := by decide +kernel
theorem rn143_ok : rcheck rn143=true := by
  apply rcheck_blocks rn143 prefix1
  · exact prefix1_ok
  · simp only [prefix1,List.all_cons,List.all_nil,rn143_b0,Bool.and_self]
#print axioms rn143_ok
end Erdos539Twelve
