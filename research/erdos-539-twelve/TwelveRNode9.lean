/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn9_b0 : checkBlockP rn9.node block0=true := by decide +kernel
theorem rn9_b1 : checkBlockP rn9.node block1=true := by decide +kernel
theorem rn9_b2 : checkBlockP rn9.node block2=true := by decide +kernel
theorem rn9_b3 : checkBlockP rn9.node block3=true := by decide +kernel
theorem rn9_b4 : checkBlockP rn9.node (block4.take 6)=true := by decide +kernel
theorem rn9_ok : rcheck rn9=true := by
  apply rcheck_blocks rn9 prefix37
  · exact prefix37_ok
  · simp only [prefix37,List.all_cons,List.all_nil,rn9_b0,rn9_b1,rn9_b2,rn9_b3,rn9_b4,Bool.and_self]
#print axioms rn9_ok
end Erdos539Twelve
