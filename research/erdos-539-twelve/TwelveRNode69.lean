/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn69_b0 : checkBlockP rn69.node block0=true := by decide +kernel
theorem rn69_b1 : checkBlockP rn69.node block1=true := by decide +kernel
theorem rn69_b2 : checkBlockP rn69.node block2=true := by decide +kernel
theorem rn69_b3 : checkBlockP rn69.node block3=true := by decide +kernel
theorem rn69_b4 : checkBlockP rn69.node block4=true := by decide +kernel
theorem rn69_b5 : checkBlockP rn69.node block5=true := by decide +kernel
theorem rn69_b6 : checkBlockP rn69.node block6=true := by decide +kernel
theorem rn69_b7 : checkBlockP rn69.node block7=true := by decide +kernel
theorem rn69_b8 : checkBlockP rn69.node block8=true := by decide +kernel
theorem rn69_b9 : checkBlockP rn69.node block9=true := by decide +kernel
theorem rn69_b10 : checkBlockP rn69.node (block10.take 6)=true := by decide +kernel
theorem rn69_ok : rcheck rn69=true := by
  apply rcheck_blocks rn69 prefix85
  · exact prefix85_ok
  · simp only [prefix85,List.all_cons,List.all_nil,rn69_b0,rn69_b1,rn69_b2,rn69_b3,rn69_b4,rn69_b5,rn69_b6,rn69_b7,rn69_b8,rn69_b9,rn69_b10,Bool.and_self]
#print axioms rn69_ok
end Erdos539Twelve
