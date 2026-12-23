/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn118_b0 : checkBlockP rn118.node block0=true := by decide +kernel
theorem rn118_b1 : checkBlockP rn118.node block1=true := by decide +kernel
theorem rn118_b2 : checkBlockP rn118.node block2=true := by decide +kernel
theorem rn118_b3 : checkBlockP rn118.node block3=true := by decide +kernel
theorem rn118_b4 : checkBlockP rn118.node block4=true := by decide +kernel
theorem rn118_b5 : checkBlockP rn118.node block5=true := by decide +kernel
theorem rn118_b6 : checkBlockP rn118.node block6=true := by decide +kernel
theorem rn118_b7 : checkBlockP rn118.node block7=true := by decide +kernel
theorem rn118_b8 : checkBlockP rn118.node block8=true := by decide +kernel
theorem rn118_b9 : checkBlockP rn118.node block9=true := by decide +kernel
theorem rn118_b10 : checkBlockP rn118.node block10=true := by decide +kernel
theorem rn118_b11 : checkBlockP rn118.node (block11.take 7)=true := by decide +kernel
theorem rn118_ok : rcheck rn118=true := by
  apply rcheck_blocks rn118 prefix94
  · exact prefix94_ok
  · simp only [prefix94,List.all_cons,List.all_nil,rn118_b0,rn118_b1,rn118_b2,rn118_b3,rn118_b4,rn118_b5,rn118_b6,rn118_b7,rn118_b8,rn118_b9,rn118_b10,rn118_b11,Bool.and_self]
#print axioms rn118_ok
end Erdos539Twelve
