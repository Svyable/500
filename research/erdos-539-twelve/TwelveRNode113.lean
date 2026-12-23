/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn113_b0 : checkBlockP rn113.node block0=true := by decide +kernel
theorem rn113_b1 : checkBlockP rn113.node block1=true := by decide +kernel
theorem rn113_b2 : checkBlockP rn113.node block2=true := by decide +kernel
theorem rn113_b3 : checkBlockP rn113.node block3=true := by decide +kernel
theorem rn113_b4 : checkBlockP rn113.node block4=true := by decide +kernel
theorem rn113_b5 : checkBlockP rn113.node block5=true := by decide +kernel
theorem rn113_b6 : checkBlockP rn113.node block6=true := by decide +kernel
theorem rn113_b7 : checkBlockP rn113.node block7=true := by decide +kernel
theorem rn113_b8 : checkBlockP rn113.node block8=true := by decide +kernel
theorem rn113_b9 : checkBlockP rn113.node block9=true := by decide +kernel
theorem rn113_b10 : checkBlockP rn113.node block10=true := by decide +kernel
theorem rn113_b11 : checkBlockP rn113.node block11=true := by decide +kernel
theorem rn113_b12 : checkBlockP rn113.node block12=true := by decide +kernel
theorem rn113_b13 : checkBlockP rn113.node block13=true := by decide +kernel
theorem rn113_b14 : checkBlockP rn113.node block14=true := by decide +kernel
theorem rn113_b15 : checkBlockP rn113.node (block15.take 4)=true := by decide +kernel
theorem rn113_ok : rcheck rn113=true := by
  apply rcheck_blocks rn113 prefix123
  · exact prefix123_ok
  · simp only [prefix123,List.all_cons,List.all_nil,rn113_b0,rn113_b1,rn113_b2,rn113_b3,rn113_b4,rn113_b5,rn113_b6,rn113_b7,rn113_b8,rn113_b9,rn113_b10,rn113_b11,rn113_b12,rn113_b13,rn113_b14,rn113_b15,Bool.and_self]
#print axioms rn113_ok
end Erdos539Twelve
