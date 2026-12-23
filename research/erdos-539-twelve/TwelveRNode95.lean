/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn95_b0 : checkBlockP rn95.node block0=true := by decide +kernel
theorem rn95_b1 : checkBlockP rn95.node block1=true := by decide +kernel
theorem rn95_b2 : checkBlockP rn95.node block2=true := by decide +kernel
theorem rn95_b3 : checkBlockP rn95.node block3=true := by decide +kernel
theorem rn95_b4 : checkBlockP rn95.node block4=true := by decide +kernel
theorem rn95_b5 : checkBlockP rn95.node block5=true := by decide +kernel
theorem rn95_b6 : checkBlockP rn95.node block6=true := by decide +kernel
theorem rn95_b7 : checkBlockP rn95.node block7=true := by decide +kernel
theorem rn95_b8 : checkBlockP rn95.node block8=true := by decide +kernel
theorem rn95_b9 : checkBlockP rn95.node block9=true := by decide +kernel
theorem rn95_b10 : checkBlockP rn95.node (block10.take 4)=true := by decide +kernel
theorem rn95_ok : rcheck rn95=true := by
  apply rcheck_blocks rn95 prefix83
  · exact prefix83_ok
  · simp only [prefix83,List.all_cons,List.all_nil,rn95_b0,rn95_b1,rn95_b2,rn95_b3,rn95_b4,rn95_b5,rn95_b6,rn95_b7,rn95_b8,rn95_b9,rn95_b10,Bool.and_self]
#print axioms rn95_ok
end Erdos539Twelve
