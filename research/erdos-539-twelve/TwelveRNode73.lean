/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn73_b0 : checkBlockP rn73.node block0=true := by decide +kernel
theorem rn73_b1 : checkBlockP rn73.node block1=true := by decide +kernel
theorem rn73_b2 : checkBlockP rn73.node block2=true := by decide +kernel
theorem rn73_b3 : checkBlockP rn73.node block3=true := by decide +kernel
theorem rn73_b4 : checkBlockP rn73.node block4=true := by decide +kernel
theorem rn73_b5 : checkBlockP rn73.node block5=true := by decide +kernel
theorem rn73_b6 : checkBlockP rn73.node block6=true := by decide +kernel
theorem rn73_b7 : checkBlockP rn73.node block7=true := by decide +kernel
theorem rn73_b8 : checkBlockP rn73.node block8=true := by decide +kernel
theorem rn73_b9 : checkBlockP rn73.node block9=true := by decide +kernel
theorem rn73_b10 : checkBlockP rn73.node block10=true := by decide +kernel
theorem rn73_b11 : checkBlockP rn73.node block11=true := by decide +kernel
theorem rn73_b12 : checkBlockP rn73.node block12=true := by decide +kernel
theorem rn73_ok : rcheck rn73=true := by
  apply rcheck_blocks rn73 prefix103
  · exact prefix103_ok
  · simp only [prefix103,List.all_cons,List.all_nil,rn73_b0,rn73_b1,rn73_b2,rn73_b3,rn73_b4,rn73_b5,rn73_b6,rn73_b7,rn73_b8,rn73_b9,rn73_b10,rn73_b11,rn73_b12,Bool.and_self]
#print axioms rn73_ok
end Erdos539Twelve
