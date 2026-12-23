/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn82_b0 : checkBlockP rn82.node block0=true := by decide +kernel
theorem rn82_b1 : checkBlockP rn82.node (block1.take 6)=true := by decide +kernel
theorem rn82_ok : rcheck rn82=true := by
  apply rcheck_blocks rn82 prefix13
  · exact prefix13_ok
  · simp only [prefix13,List.all_cons,List.all_nil,rn82_b0,rn82_b1,Bool.and_self]
#print axioms rn82_ok
end Erdos539Twelve
