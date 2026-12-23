/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn108_b0 : checkBlockP rn108.node block0=true := by decide +kernel
theorem rn108_b1 : checkBlockP rn108.node block1=true := by decide +kernel
theorem rn108_b2 : checkBlockP rn108.node block2=true := by decide +kernel
theorem rn108_b3 : checkBlockP rn108.node block3=true := by decide +kernel
theorem rn108_b4 : checkBlockP rn108.node block4=true := by decide +kernel
theorem rn108_b5 : checkBlockP rn108.node block5=true := by decide +kernel
theorem rn108_b6 : checkBlockP rn108.node block6=true := by decide +kernel
theorem rn108_b7 : checkBlockP rn108.node block7=true := by decide +kernel
theorem rn108_b8 : checkBlockP rn108.node block8=true := by decide +kernel
theorem rn108_b9 : checkBlockP rn108.node (block9.take 6)=true := by decide +kernel
theorem rn108_ok : rcheck rn108=true := by
  apply rcheck_blocks rn108 prefix77
  · exact prefix77_ok
  · simp only [prefix77,List.all_cons,List.all_nil,rn108_b0,rn108_b1,rn108_b2,rn108_b3,rn108_b4,rn108_b5,rn108_b6,rn108_b7,rn108_b8,rn108_b9,Bool.and_self]
#print axioms rn108_ok
end Erdos539Twelve
