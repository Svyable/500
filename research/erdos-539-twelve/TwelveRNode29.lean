/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn29_b0 : checkBlockP rn29.node block0=true := by decide +kernel
theorem rn29_b1 : checkBlockP rn29.node (block1.take 4)=true := by decide +kernel
theorem rn29_ok : rcheck rn29=true := by
  apply rcheck_blocks rn29 prefix11
  · exact prefix11_ok
  · simp only [prefix11,List.all_cons,List.all_nil,rn29_b0,rn29_b1,Bool.and_self]
#print axioms rn29_ok
end Erdos539Twelve
