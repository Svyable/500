/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn80_b0 : checkBlockP rn80.node block0=true := by decide +kernel
theorem rn80_b1 : checkBlockP rn80.node block1=true := by decide +kernel
theorem rn80_ok : rcheck rn80=true := by
  apply rcheck_blocks rn80 prefix15
  · exact prefix15_ok
  · simp only [prefix15,List.all_cons,List.all_nil,rn80_b0,rn80_b1,Bool.and_self]
#print axioms rn80_ok
end Erdos539Twelve
