/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn42_b0 : checkBlockP rn42.node block0=true := by decide +kernel
theorem rn42_b1 : checkBlockP rn42.node block1=true := by decide +kernel
theorem rn42_b2 : checkBlockP rn42.node (block2.take 4)=true := by decide +kernel
theorem rn42_ok : rcheck rn42=true := by
  apply rcheck_blocks rn42 prefix19
  · exact prefix19_ok
  · simp only [prefix19,List.all_cons,List.all_nil,rn42_b0,rn42_b1,rn42_b2,Bool.and_self]
#print axioms rn42_ok
end Erdos539Twelve
