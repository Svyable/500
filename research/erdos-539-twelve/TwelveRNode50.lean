/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn50_b0 : checkBlockP rn50.node block0=true := by decide +kernel
theorem rn50_b1 : checkBlockP rn50.node block1=true := by decide +kernel
theorem rn50_b2 : checkBlockP rn50.node block2=true := by decide +kernel
theorem rn50_b3 : checkBlockP rn50.node block3=true := by decide +kernel
theorem rn50_b4 : checkBlockP rn50.node block4=true := by decide +kernel
theorem rn50_b5 : checkBlockP rn50.node block5=true := by decide +kernel
theorem rn50_b6 : checkBlockP rn50.node block6=true := by decide +kernel
theorem rn50_ok : rcheck rn50=true := by
  apply rcheck_blocks rn50 prefix55
  · exact prefix55_ok
  · simp only [prefix55,List.all_cons,List.all_nil,rn50_b0,rn50_b1,rn50_b2,rn50_b3,rn50_b4,rn50_b5,rn50_b6,Bool.and_self]
#print axioms rn50_ok
end Erdos539Twelve
