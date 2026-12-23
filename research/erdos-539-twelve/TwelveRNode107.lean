/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn107_b0 : checkBlockP rn107.node block0=true := by decide +kernel
theorem rn107_b1 : checkBlockP rn107.node block1=true := by decide +kernel
theorem rn107_b2 : checkBlockP rn107.node block2=true := by decide +kernel
theorem rn107_b3 : checkBlockP rn107.node block3=true := by decide +kernel
theorem rn107_b4 : checkBlockP rn107.node block4=true := by decide +kernel
theorem rn107_b5 : checkBlockP rn107.node block5=true := by decide +kernel
theorem rn107_b6 : checkBlockP rn107.node block6=true := by decide +kernel
theorem rn107_b7 : checkBlockP rn107.node block7=true := by decide +kernel
theorem rn107_b8 : checkBlockP rn107.node block8=true := by decide +kernel
theorem rn107_b9 : checkBlockP rn107.node block9=true := by decide +kernel
theorem rn107_b10 : checkBlockP rn107.node block10=true := by decide +kernel
theorem rn107_b11 : checkBlockP rn107.node block11=true := by decide +kernel
theorem rn107_b12 : checkBlockP rn107.node (block12.take 1)=true := by decide +kernel
theorem rn107_ok : rcheck rn107=true := by
  apply rcheck_blocks rn107 prefix96
  · exact prefix96_ok
  · simp only [prefix96,List.all_cons,List.all_nil,rn107_b0,rn107_b1,rn107_b2,rn107_b3,rn107_b4,rn107_b5,rn107_b6,rn107_b7,rn107_b8,rn107_b9,rn107_b10,rn107_b11,rn107_b12,Bool.and_self]
#print axioms rn107_ok
end Erdos539Twelve
