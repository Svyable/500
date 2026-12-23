/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn76_b0 : checkBlockP rn76.node block0=true := by decide +kernel
theorem rn76_b1 : checkBlockP rn76.node block1=true := by decide +kernel
theorem rn76_b2 : checkBlockP rn76.node block2=true := by decide +kernel
theorem rn76_b3 : checkBlockP rn76.node block3=true := by decide +kernel
theorem rn76_b4 : checkBlockP rn76.node block4=true := by decide +kernel
theorem rn76_b5 : checkBlockP rn76.node block5=true := by decide +kernel
theorem rn76_b6 : checkBlockP rn76.node block6=true := by decide +kernel
theorem rn76_b7 : checkBlockP rn76.node block7=true := by decide +kernel
theorem rn76_b8 : checkBlockP rn76.node block8=true := by decide +kernel
theorem rn76_b9 : checkBlockP rn76.node block9=true := by decide +kernel
theorem rn76_b10 : checkBlockP rn76.node block10=true := by decide +kernel
theorem rn76_b11 : checkBlockP rn76.node block11=true := by decide +kernel
theorem rn76_b12 : checkBlockP rn76.node (block12.take 6)=true := by decide +kernel
theorem rn76_ok : rcheck rn76=true := by
  apply rcheck_blocks rn76 prefix101
  · exact prefix101_ok
  · simp only [prefix101,List.all_cons,List.all_nil,rn76_b0,rn76_b1,rn76_b2,rn76_b3,rn76_b4,rn76_b5,rn76_b6,rn76_b7,rn76_b8,rn76_b9,rn76_b10,rn76_b11,rn76_b12,Bool.and_self]
#print axioms rn76_ok
end Erdos539Twelve
