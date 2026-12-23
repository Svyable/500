/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn100_b0 : checkBlockP rn100.node block0=true := by decide +kernel
theorem rn100_b1 : checkBlockP rn100.node block1=true := by decide +kernel
theorem rn100_b2 : checkBlockP rn100.node block2=true := by decide +kernel
theorem rn100_b3 : checkBlockP rn100.node block3=true := by decide +kernel
theorem rn100_b4 : checkBlockP rn100.node block4=true := by decide +kernel
theorem rn100_b5 : checkBlockP rn100.node block5=true := by decide +kernel
theorem rn100_b6 : checkBlockP rn100.node block6=true := by decide +kernel
theorem rn100_b7 : checkBlockP rn100.node block7=true := by decide +kernel
theorem rn100_b8 : checkBlockP rn100.node block8=true := by decide +kernel
theorem rn100_b9 : checkBlockP rn100.node block9=true := by decide +kernel
theorem rn100_ok : rcheck rn100=true := by
  apply rcheck_blocks rn100 prefix79
  · exact prefix79_ok
  · simp only [prefix79,List.all_cons,List.all_nil,rn100_b0,rn100_b1,rn100_b2,rn100_b3,rn100_b4,rn100_b5,rn100_b6,rn100_b7,rn100_b8,rn100_b9,Bool.and_self]
#print axioms rn100_ok
end Erdos539Twelve
