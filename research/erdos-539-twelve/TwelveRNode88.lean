/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn88_b0 : checkBlockP rn88.node block0=true := by decide +kernel
theorem rn88_b1 : checkBlockP rn88.node block1=true := by decide +kernel
theorem rn88_b2 : checkBlockP rn88.node block2=true := by decide +kernel
theorem rn88_b3 : checkBlockP rn88.node block3=true := by decide +kernel
theorem rn88_b4 : checkBlockP rn88.node block4=true := by decide +kernel
theorem rn88_b5 : checkBlockP rn88.node block5=true := by decide +kernel
theorem rn88_b6 : checkBlockP rn88.node (block6.take 3)=true := by decide +kernel
theorem rn88_ok : rcheck rn88=true := by
  apply rcheck_blocks rn88 prefix50
  · exact prefix50_ok
  · simp only [prefix50,List.all_cons,List.all_nil,rn88_b0,rn88_b1,rn88_b2,rn88_b3,rn88_b4,rn88_b5,rn88_b6,Bool.and_self]
#print axioms rn88_ok
end Erdos539Twelve
