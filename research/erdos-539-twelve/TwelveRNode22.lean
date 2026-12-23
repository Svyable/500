/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn22_b0 : checkBlockP rn22.node block0=true := by decide +kernel
theorem rn22_ok : rcheck rn22=true := by
  apply rcheck_blocks rn22 prefix7
  · exact prefix7_ok
  · simp only [prefix7,List.all_cons,List.all_nil,rn22_b0,Bool.and_self]
#print axioms rn22_ok
end Erdos539Twelve
