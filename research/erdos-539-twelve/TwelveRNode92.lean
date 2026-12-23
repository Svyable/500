/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn92_b0 : checkBlockP rn92.node block0=true := by decide +kernel
theorem rn92_b1 : checkBlockP rn92.node block1=true := by decide +kernel
theorem rn92_b2 : checkBlockP rn92.node block2=true := by decide +kernel
theorem rn92_b3 : checkBlockP rn92.node block3=true := by decide +kernel
theorem rn92_b4 : checkBlockP rn92.node block4=true := by decide +kernel
theorem rn92_b5 : checkBlockP rn92.node block5=true := by decide +kernel
theorem rn92_b6 : checkBlockP rn92.node (block6.take 2)=true := by decide +kernel
theorem rn92_ok : rcheck rn92=true := by
  apply rcheck_blocks rn92 prefix49
  · exact prefix49_ok
  · simp only [prefix49,List.all_cons,List.all_nil,rn92_b0,rn92_b1,rn92_b2,rn92_b3,rn92_b4,rn92_b5,rn92_b6,Bool.and_self]
#print axioms rn92_ok
end Erdos539Twelve
