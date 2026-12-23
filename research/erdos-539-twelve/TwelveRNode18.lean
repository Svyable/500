/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn18_b0 : checkBlockP rn18.node block0=true := by decide +kernel
theorem rn18_b1 : checkBlockP rn18.node block1=true := by decide +kernel
theorem rn18_b2 : checkBlockP rn18.node block2=true := by decide +kernel
theorem rn18_b3 : checkBlockP rn18.node block3=true := by decide +kernel
theorem rn18_b4 : checkBlockP rn18.node (block4.take 1)=true := by decide +kernel
theorem rn18_ok : rcheck rn18=true := by
  apply rcheck_blocks rn18 prefix32
  · exact prefix32_ok
  · simp only [prefix32,List.all_cons,List.all_nil,rn18_b0,rn18_b1,rn18_b2,rn18_b3,rn18_b4,Bool.and_self]
#print axioms rn18_ok
end Erdos539Twelve
