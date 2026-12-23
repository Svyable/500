/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn6_b0 : checkBlockP rn6.node block0=true := by decide +kernel
theorem rn6_b1 : checkBlockP rn6.node block1=true := by decide +kernel
theorem rn6_b2 : checkBlockP rn6.node block2=true := by decide +kernel
theorem rn6_b3 : checkBlockP rn6.node block3=true := by decide +kernel
theorem rn6_b4 : checkBlockP rn6.node block4=true := by decide +kernel
theorem rn6_b5 : checkBlockP rn6.node (block5.take 2)=true := by decide +kernel
theorem rn6_ok : rcheck rn6=true := by
  apply rcheck_blocks rn6 prefix41
  · exact prefix41_ok
  · simp only [prefix41,List.all_cons,List.all_nil,rn6_b0,rn6_b1,rn6_b2,rn6_b3,rn6_b4,rn6_b5,Bool.and_self]
#print axioms rn6_ok
end Erdos539Twelve
