/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn8_b0 : checkBlockP rn8.node block0=true := by decide +kernel
theorem rn8_b1 : checkBlockP rn8.node block1=true := by decide +kernel
theorem rn8_b2 : checkBlockP rn8.node block2=true := by decide +kernel
theorem rn8_b3 : checkBlockP rn8.node block3=true := by decide +kernel
theorem rn8_b4 : checkBlockP rn8.node block4=true := by decide +kernel
theorem rn8_ok : rcheck rn8=true := by
  apply rcheck_blocks rn8 prefix39
  · exact prefix39_ok
  · simp only [prefix39,List.all_cons,List.all_nil,rn8_b0,rn8_b1,rn8_b2,rn8_b3,rn8_b4,Bool.and_self]
#print axioms rn8_ok
end Erdos539Twelve
