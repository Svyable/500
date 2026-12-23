/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn91_b0 : checkBlockP rn91.node block0=true := by decide +kernel
theorem rn91_b1 : checkBlockP rn91.node block1=true := by decide +kernel
theorem rn91_b2 : checkBlockP rn91.node block2=true := by decide +kernel
theorem rn91_b3 : checkBlockP rn91.node block3=true := by decide +kernel
theorem rn91_b4 : checkBlockP rn91.node block4=true := by decide +kernel
theorem rn91_b5 : checkBlockP rn91.node block5=true := by decide +kernel
theorem rn91_b6 : checkBlockP rn91.node (block6.take 1)=true := by decide +kernel
theorem rn91_ok : rcheck rn91=true := by
  apply rcheck_blocks rn91 prefix48
  · exact prefix48_ok
  · simp only [prefix48,List.all_cons,List.all_nil,rn91_b0,rn91_b1,rn91_b2,rn91_b3,rn91_b4,rn91_b5,rn91_b6,Bool.and_self]
#print axioms rn91_ok
end Erdos539Twelve
