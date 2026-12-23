/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn77_b0 : checkBlockP rn77.node block0=true := by decide +kernel
theorem rn77_b1 : checkBlockP rn77.node block1=true := by decide +kernel
theorem rn77_b2 : checkBlockP rn77.node block2=true := by decide +kernel
theorem rn77_b3 : checkBlockP rn77.node block3=true := by decide +kernel
theorem rn77_b4 : checkBlockP rn77.node block4=true := by decide +kernel
theorem rn77_b5 : checkBlockP rn77.node block5=true := by decide +kernel
theorem rn77_b6 : checkBlockP rn77.node block6=true := by decide +kernel
theorem rn77_b7 : checkBlockP rn77.node block7=true := by decide +kernel
theorem rn77_b8 : checkBlockP rn77.node block8=true := by decide +kernel
theorem rn77_b9 : checkBlockP rn77.node block9=true := by decide +kernel
theorem rn77_b10 : checkBlockP rn77.node block10=true := by decide +kernel
theorem rn77_b11 : checkBlockP rn77.node block11=true := by decide +kernel
theorem rn77_b12 : checkBlockP rn77.node (block12.take 5)=true := by decide +kernel
theorem rn77_ok : rcheck rn77=true := by
  apply rcheck_blocks rn77 prefix100
  · exact prefix100_ok
  · simp only [prefix100,List.all_cons,List.all_nil,rn77_b0,rn77_b1,rn77_b2,rn77_b3,rn77_b4,rn77_b5,rn77_b6,rn77_b7,rn77_b8,rn77_b9,rn77_b10,rn77_b11,rn77_b12,Bool.and_self]
#print axioms rn77_ok
end Erdos539Twelve
