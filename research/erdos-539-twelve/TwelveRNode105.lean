/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn105_b0 : checkBlockP rn105.node block0=true := by decide +kernel
theorem rn105_b1 : checkBlockP rn105.node block1=true := by decide +kernel
theorem rn105_b2 : checkBlockP rn105.node block2=true := by decide +kernel
theorem rn105_b3 : checkBlockP rn105.node block3=true := by decide +kernel
theorem rn105_b4 : checkBlockP rn105.node block4=true := by decide +kernel
theorem rn105_b5 : checkBlockP rn105.node block5=true := by decide +kernel
theorem rn105_b6 : checkBlockP rn105.node block6=true := by decide +kernel
theorem rn105_b7 : checkBlockP rn105.node block7=true := by decide +kernel
theorem rn105_b8 : checkBlockP rn105.node block8=true := by decide +kernel
theorem rn105_b9 : checkBlockP rn105.node block9=true := by decide +kernel
theorem rn105_b10 : checkBlockP rn105.node block10=true := by decide +kernel
theorem rn105_b11 : checkBlockP rn105.node block11=true := by decide +kernel
theorem rn105_b12 : checkBlockP rn105.node block12=true := by decide +kernel
theorem rn105_b13 : checkBlockP rn105.node block13=true := by decide +kernel
theorem rn105_b14 : checkBlockP rn105.node block14=true := by decide +kernel
theorem rn105_b15 : checkBlockP rn105.node (block15.take 6)=true := by decide +kernel
theorem rn105_ok : rcheck rn105=true := by
  apply rcheck_blocks rn105 prefix125
  · exact prefix125_ok
  · simp only [prefix125,List.all_cons,List.all_nil,rn105_b0,rn105_b1,rn105_b2,rn105_b3,rn105_b4,rn105_b5,rn105_b6,rn105_b7,rn105_b8,rn105_b9,rn105_b10,rn105_b11,rn105_b12,rn105_b13,rn105_b14,rn105_b15,Bool.and_self]
#print axioms rn105_ok
end Erdos539Twelve
