/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn55_b0 : checkBlockP rn55.node block0=true := by decide +kernel
theorem rn55_b1 : checkBlockP rn55.node block1=true := by decide +kernel
theorem rn55_b2 : checkBlockP rn55.node block2=true := by decide +kernel
theorem rn55_b3 : checkBlockP rn55.node block3=true := by decide +kernel
theorem rn55_b4 : checkBlockP rn55.node block4=true := by decide +kernel
theorem rn55_b5 : checkBlockP rn55.node block5=true := by decide +kernel
theorem rn55_b6 : checkBlockP rn55.node block6=true := by decide +kernel
theorem rn55_b7 : checkBlockP rn55.node block7=true := by decide +kernel
theorem rn55_b8 : checkBlockP rn55.node block8=true := by decide +kernel
theorem rn55_b9 : checkBlockP rn55.node block9=true := by decide +kernel
theorem rn55_b10 : checkBlockP rn55.node block10=true := by decide +kernel
theorem rn55_b11 : checkBlockP rn55.node block11=true := by decide +kernel
theorem rn55_b12 : checkBlockP rn55.node block12=true := by decide +kernel
theorem rn55_b13 : checkBlockP rn55.node (block13.take 5)=true := by decide +kernel
theorem rn55_ok : rcheck rn55=true := by
  apply rcheck_blocks rn55 prefix108
  · exact prefix108_ok
  · simp only [prefix108,List.all_cons,List.all_nil,rn55_b0,rn55_b1,rn55_b2,rn55_b3,rn55_b4,rn55_b5,rn55_b6,rn55_b7,rn55_b8,rn55_b9,rn55_b10,rn55_b11,rn55_b12,rn55_b13,Bool.and_self]
#print axioms rn55_ok
end Erdos539Twelve
