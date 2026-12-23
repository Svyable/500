/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn61_b0 : checkBlockP rn61.node block0=true := by decide +kernel
theorem rn61_b1 : checkBlockP rn61.node block1=true := by decide +kernel
theorem rn61_b2 : checkBlockP rn61.node block2=true := by decide +kernel
theorem rn61_b3 : checkBlockP rn61.node block3=true := by decide +kernel
theorem rn61_b4 : checkBlockP rn61.node block4=true := by decide +kernel
theorem rn61_b5 : checkBlockP rn61.node block5=true := by decide +kernel
theorem rn61_b6 : checkBlockP rn61.node block6=true := by decide +kernel
theorem rn61_b7 : checkBlockP rn61.node block7=true := by decide +kernel
theorem rn61_b8 : checkBlockP rn61.node block8=true := by decide +kernel
theorem rn61_b9 : checkBlockP rn61.node block9=true := by decide +kernel
theorem rn61_b10 : checkBlockP rn61.node block10=true := by decide +kernel
theorem rn61_b11 : checkBlockP rn61.node block11=true := by decide +kernel
theorem rn61_b12 : checkBlockP rn61.node block12=true := by decide +kernel
theorem rn61_b13 : checkBlockP rn61.node (block13.take 2)=true := by decide +kernel
theorem rn61_ok : rcheck rn61=true := by
  apply rcheck_blocks rn61 prefix105
  · exact prefix105_ok
  · simp only [prefix105,List.all_cons,List.all_nil,rn61_b0,rn61_b1,rn61_b2,rn61_b3,rn61_b4,rn61_b5,rn61_b6,rn61_b7,rn61_b8,rn61_b9,rn61_b10,rn61_b11,rn61_b12,rn61_b13,Bool.and_self]
#print axioms rn61_ok
end Erdos539Twelve
