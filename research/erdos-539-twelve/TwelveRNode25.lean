/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn25_b0 : checkBlockP rn25.node block0=true := by decide +kernel
theorem rn25_b1 : checkBlockP rn25.node block1=true := by decide +kernel
theorem rn25_b2 : checkBlockP rn25.node block2=true := by decide +kernel
theorem rn25_b3 : checkBlockP rn25.node (block3.take 2)=true := by decide +kernel
theorem rn25_ok : rcheck rn25=true := by
  apply rcheck_blocks rn25 prefix25
  · exact prefix25_ok
  · simp only [prefix25,List.all_cons,List.all_nil,rn25_b0,rn25_b1,rn25_b2,rn25_b3,Bool.and_self]
#print axioms rn25_ok
end Erdos539Twelve
