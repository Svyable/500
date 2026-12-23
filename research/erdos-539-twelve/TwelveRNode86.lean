/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn86_b0 : checkBlockP rn86.node block0=true := by decide +kernel
theorem rn86_b1 : checkBlockP rn86.node block1=true := by decide +kernel
theorem rn86_b2 : checkBlockP rn86.node block2=true := by decide +kernel
theorem rn86_b3 : checkBlockP rn86.node block3=true := by decide +kernel
theorem rn86_b4 : checkBlockP rn86.node block4=true := by decide +kernel
theorem rn86_b5 : checkBlockP rn86.node block5=true := by decide +kernel
theorem rn86_b6 : checkBlockP rn86.node (block6.take 5)=true := by decide +kernel
theorem rn86_ok : rcheck rn86=true := by
  apply rcheck_blocks rn86 prefix52
  · exact prefix52_ok
  · simp only [prefix52,List.all_cons,List.all_nil,rn86_b0,rn86_b1,rn86_b2,rn86_b3,rn86_b4,rn86_b5,rn86_b6,Bool.and_self]
#print axioms rn86_ok
end Erdos539Twelve
