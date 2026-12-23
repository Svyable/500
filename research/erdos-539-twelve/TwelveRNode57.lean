/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn57_b0 : checkBlockP rn57.node block0=true := by decide +kernel
theorem rn57_b1 : checkBlockP rn57.node block1=true := by decide +kernel
theorem rn57_b2 : checkBlockP rn57.node block2=true := by decide +kernel
theorem rn57_b3 : checkBlockP rn57.node block3=true := by decide +kernel
theorem rn57_b4 : checkBlockP rn57.node block4=true := by decide +kernel
theorem rn57_b5 : checkBlockP rn57.node block5=true := by decide +kernel
theorem rn57_b6 : checkBlockP rn57.node block6=true := by decide +kernel
theorem rn57_b7 : checkBlockP rn57.node block7=true := by decide +kernel
theorem rn57_b8 : checkBlockP rn57.node block8=true := by decide +kernel
theorem rn57_b9 : checkBlockP rn57.node block9=true := by decide +kernel
theorem rn57_b10 : checkBlockP rn57.node block10=true := by decide +kernel
theorem rn57_b11 : checkBlockP rn57.node (block11.take 4)=true := by decide +kernel
theorem rn57_ok : rcheck rn57=true := by
  apply rcheck_blocks rn57 prefix91
  · exact prefix91_ok
  · simp only [prefix91,List.all_cons,List.all_nil,rn57_b0,rn57_b1,rn57_b2,rn57_b3,rn57_b4,rn57_b5,rn57_b6,rn57_b7,rn57_b8,rn57_b9,rn57_b10,rn57_b11,Bool.and_self]
#print axioms rn57_ok
end Erdos539Twelve
