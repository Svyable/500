/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn20_b0 : checkBlockP rn20.node block0=true := by decide +kernel
theorem rn20_b1 : checkBlockP rn20.node block1=true := by decide +kernel
theorem rn20_b2 : checkBlockP rn20.node block2=true := by decide +kernel
theorem rn20_b3 : checkBlockP rn20.node (block3.take 7)=true := by decide +kernel
theorem rn20_ok : rcheck rn20=true := by
  apply rcheck_blocks rn20 prefix30
  · exact prefix30_ok
  · simp only [prefix30,List.all_cons,List.all_nil,rn20_b0,rn20_b1,rn20_b2,rn20_b3,Bool.and_self]
#print axioms rn20_ok
end Erdos539Twelve
