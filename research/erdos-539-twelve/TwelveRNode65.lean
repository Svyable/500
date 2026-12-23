/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn65_b0 : checkBlockP rn65.node block0=true := by decide +kernel
theorem rn65_b1 : checkBlockP rn65.node block1=true := by decide +kernel
theorem rn65_b2 : checkBlockP rn65.node block2=true := by decide +kernel
theorem rn65_b3 : checkBlockP rn65.node block3=true := by decide +kernel
theorem rn65_b4 : checkBlockP rn65.node block4=true := by decide +kernel
theorem rn65_b5 : checkBlockP rn65.node block5=true := by decide +kernel
theorem rn65_b6 : checkBlockP rn65.node block6=true := by decide +kernel
theorem rn65_b7 : checkBlockP rn65.node block7=true := by decide +kernel
theorem rn65_b8 : checkBlockP rn65.node block8=true := by decide +kernel
theorem rn65_b9 : checkBlockP rn65.node block9=true := by decide +kernel
theorem rn65_b10 : checkBlockP rn65.node block10=true := by decide +kernel
theorem rn65_b11 : checkBlockP rn65.node (block11.take 3)=true := by decide +kernel
theorem rn65_ok : rcheck rn65=true := by
  apply rcheck_blocks rn65 prefix90
  · exact prefix90_ok
  · simp only [prefix90,List.all_cons,List.all_nil,rn65_b0,rn65_b1,rn65_b2,rn65_b3,rn65_b4,rn65_b5,rn65_b6,rn65_b7,rn65_b8,rn65_b9,rn65_b10,rn65_b11,Bool.and_self]
#print axioms rn65_ok
end Erdos539Twelve
