/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn30_b0 : checkBlockP rn30.node block0=true := by decide +kernel
theorem rn30_b1 : checkBlockP rn30.node block1=true := by decide +kernel
theorem rn30_b2 : checkBlockP rn30.node block2=true := by decide +kernel
theorem rn30_b3 : checkBlockP rn30.node block3=true := by decide +kernel
theorem rn30_b4 : checkBlockP rn30.node block4=true := by decide +kernel
theorem rn30_b5 : checkBlockP rn30.node block5=true := by decide +kernel
theorem rn30_b6 : checkBlockP rn30.node block6=true := by decide +kernel
theorem rn30_b7 : checkBlockP rn30.node block7=true := by decide +kernel
theorem rn30_ok : rcheck rn30=true := by
  apply rcheck_blocks rn30 prefix63
  · exact prefix63_ok
  · simp only [prefix63,List.all_cons,List.all_nil,rn30_b0,rn30_b1,rn30_b2,rn30_b3,rn30_b4,rn30_b5,rn30_b6,rn30_b7,Bool.and_self]
#print axioms rn30_ok
end Erdos539Twelve
