/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn81_b0 : checkBlockP rn81.node block0=true := by decide +kernel
theorem rn81_b1 : checkBlockP rn81.node block1=true := by decide +kernel
theorem rn81_b2 : checkBlockP rn81.node (block2.take 1)=true := by decide +kernel
theorem rn81_ok : rcheck rn81=true := by
  apply rcheck_blocks rn81 prefix16
  · exact prefix16_ok
  · simp only [prefix16,List.all_cons,List.all_nil,rn81_b0,rn81_b1,rn81_b2,Bool.and_self]
#print axioms rn81_ok
end Erdos539Twelve
