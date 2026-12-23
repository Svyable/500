/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn83_b0 : checkBlockP rn83.node block0=true := by decide +kernel
theorem rn83_b1 : checkBlockP rn83.node (block1.take 7)=true := by decide +kernel
theorem rn83_ok : rcheck rn83=true := by
  apply rcheck_blocks rn83 prefix14
  · exact prefix14_ok
  · simp only [prefix14,List.all_cons,List.all_nil,rn83_b0,rn83_b1,Bool.and_self]
#print axioms rn83_ok
end Erdos539Twelve
