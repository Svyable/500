/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn96_b0 : checkBlockP rn96.node block0=true := by decide +kernel
theorem rn96_b1 : checkBlockP rn96.node block1=true := by decide +kernel
theorem rn96_b2 : checkBlockP rn96.node block2=true := by decide +kernel
theorem rn96_b3 : checkBlockP rn96.node block3=true := by decide +kernel
theorem rn96_b4 : checkBlockP rn96.node block4=true := by decide +kernel
theorem rn96_b5 : checkBlockP rn96.node block5=true := by decide +kernel
theorem rn96_b6 : checkBlockP rn96.node block6=true := by decide +kernel
theorem rn96_b7 : checkBlockP rn96.node block7=true := by decide +kernel
theorem rn96_b8 : checkBlockP rn96.node block8=true := by decide +kernel
theorem rn96_b9 : checkBlockP rn96.node block9=true := by decide +kernel
theorem rn96_b10 : checkBlockP rn96.node (block10.take 5)=true := by decide +kernel
theorem rn96_ok : rcheck rn96=true := by
  apply rcheck_blocks rn96 prefix84
  · exact prefix84_ok
  · simp only [prefix84,List.all_cons,List.all_nil,rn96_b0,rn96_b1,rn96_b2,rn96_b3,rn96_b4,rn96_b5,rn96_b6,rn96_b7,rn96_b8,rn96_b9,rn96_b10,Bool.and_self]
#print axioms rn96_ok
end Erdos539Twelve
