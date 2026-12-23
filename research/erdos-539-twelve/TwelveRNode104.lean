/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn104_b0 : checkBlockP rn104.node block0=true := by decide +kernel
theorem rn104_b1 : checkBlockP rn104.node block1=true := by decide +kernel
theorem rn104_b2 : checkBlockP rn104.node block2=true := by decide +kernel
theorem rn104_b3 : checkBlockP rn104.node block3=true := by decide +kernel
theorem rn104_b4 : checkBlockP rn104.node block4=true := by decide +kernel
theorem rn104_b5 : checkBlockP rn104.node block5=true := by decide +kernel
theorem rn104_b6 : checkBlockP rn104.node block6=true := by decide +kernel
theorem rn104_b7 : checkBlockP rn104.node block7=true := by decide +kernel
theorem rn104_b8 : checkBlockP rn104.node block8=true := by decide +kernel
theorem rn104_b9 : checkBlockP rn104.node block9=true := by decide +kernel
theorem rn104_b10 : checkBlockP rn104.node block10=true := by decide +kernel
theorem rn104_b11 : checkBlockP rn104.node block11=true := by decide +kernel
theorem rn104_b12 : checkBlockP rn104.node (block12.take 2)=true := by decide +kernel
theorem rn104_ok : rcheck rn104=true := by
  apply rcheck_blocks rn104 prefix97
  · exact prefix97_ok
  · simp only [prefix97,List.all_cons,List.all_nil,rn104_b0,rn104_b1,rn104_b2,rn104_b3,rn104_b4,rn104_b5,rn104_b6,rn104_b7,rn104_b8,rn104_b9,rn104_b10,rn104_b11,rn104_b12,Bool.and_self]
#print axioms rn104_ok
end Erdos539Twelve
