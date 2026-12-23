/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn47_b0 : checkBlockP rn47.node block0=true := by decide +kernel
theorem rn47_b1 : checkBlockP rn47.node block1=true := by decide +kernel
theorem rn47_b2 : checkBlockP rn47.node block2=true := by decide +kernel
theorem rn47_b3 : checkBlockP rn47.node block3=true := by decide +kernel
theorem rn47_b4 : checkBlockP rn47.node block4=true := by decide +kernel
theorem rn47_b5 : checkBlockP rn47.node block5=true := by decide +kernel
theorem rn47_b6 : checkBlockP rn47.node block6=true := by decide +kernel
theorem rn47_b7 : checkBlockP rn47.node (block7.take 1)=true := by decide +kernel
theorem rn47_ok : rcheck rn47=true := by
  apply rcheck_blocks rn47 prefix56
  · exact prefix56_ok
  · simp only [prefix56,List.all_cons,List.all_nil,rn47_b0,rn47_b1,rn47_b2,rn47_b3,rn47_b4,rn47_b5,rn47_b6,rn47_b7,Bool.and_self]
#print axioms rn47_ok
end Erdos539Twelve
