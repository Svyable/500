/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn145_b0 : checkBlockP rn145.node (block0.take 2)=true := by decide +kernel
theorem rn145_ok : rcheck rn145=true := by
  apply rcheck_blocks rn145 prefix1
  · exact prefix1_ok
  · simp only [prefix1,List.all_cons,List.all_nil,rn145_b0,Bool.and_self]
#print axioms rn145_ok
end Erdos539Twelve
