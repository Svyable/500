/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn10_b0 : checkBlockP rn10.node block0=true := by decide +kernel
theorem rn10_b1 : checkBlockP rn10.node block1=true := by decide +kernel
theorem rn10_b2 : checkBlockP rn10.node block2=true := by decide +kernel
theorem rn10_b3 : checkBlockP rn10.node block3=true := by decide +kernel
theorem rn10_b4 : checkBlockP rn10.node (block4.take 7)=true := by decide +kernel
theorem rn10_ok : rcheck rn10=true := by
  apply rcheck_blocks rn10 prefix38
  · exact prefix38_ok
  · simp only [prefix38,List.all_cons,List.all_nil,rn10_b0,rn10_b1,rn10_b2,rn10_b3,rn10_b4,Bool.and_self]
#print axioms rn10_ok
end Erdos539Twelve
