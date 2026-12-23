/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn97_b0 : checkBlockP rn97.node block0=true := by decide +kernel
theorem rn97_b1 : checkBlockP rn97.node block1=true := by decide +kernel
theorem rn97_b2 : checkBlockP rn97.node block2=true := by decide +kernel
theorem rn97_b3 : checkBlockP rn97.node block3=true := by decide +kernel
theorem rn97_b4 : checkBlockP rn97.node block4=true := by decide +kernel
theorem rn97_b5 : checkBlockP rn97.node block5=true := by decide +kernel
theorem rn97_b6 : checkBlockP rn97.node block6=true := by decide +kernel
theorem rn97_b7 : checkBlockP rn97.node block7=true := by decide +kernel
theorem rn97_b8 : checkBlockP rn97.node block8=true := by decide +kernel
theorem rn97_b9 : checkBlockP rn97.node block9=true := by decide +kernel
theorem rn97_b10 : checkBlockP rn97.node block10=true := by decide +kernel
theorem rn97_b11 : checkBlockP rn97.node block11=true := by decide +kernel
theorem rn97_b12 : checkBlockP rn97.node (block12.take 3)=true := by decide +kernel
theorem rn97_ok : rcheck rn97=true := by
  apply rcheck_blocks rn97 prefix98
  · exact prefix98_ok
  · simp only [prefix98,List.all_cons,List.all_nil,rn97_b0,rn97_b1,rn97_b2,rn97_b3,rn97_b4,rn97_b5,rn97_b6,rn97_b7,rn97_b8,rn97_b9,rn97_b10,rn97_b11,rn97_b12,Bool.and_self]
#print axioms rn97_ok
end Erdos539Twelve
