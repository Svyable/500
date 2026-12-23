/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn115_b0 : checkBlockP rn115.node block0=true := by decide +kernel
theorem rn115_b1 : checkBlockP rn115.node block1=true := by decide +kernel
theorem rn115_b2 : checkBlockP rn115.node block2=true := by decide +kernel
theorem rn115_b3 : checkBlockP rn115.node block3=true := by decide +kernel
theorem rn115_b4 : checkBlockP rn115.node block4=true := by decide +kernel
theorem rn115_b5 : checkBlockP rn115.node block5=true := by decide +kernel
theorem rn115_b6 : checkBlockP rn115.node block6=true := by decide +kernel
theorem rn115_b7 : checkBlockP rn115.node block7=true := by decide +kernel
theorem rn115_b8 : checkBlockP rn115.node block8=true := by decide +kernel
theorem rn115_b9 : checkBlockP rn115.node (block9.take 2)=true := by decide +kernel
theorem rn115_ok : rcheck rn115=true := by
  apply rcheck_blocks rn115 prefix73
  · exact prefix73_ok
  · simp only [prefix73,List.all_cons,List.all_nil,rn115_b0,rn115_b1,rn115_b2,rn115_b3,rn115_b4,rn115_b5,rn115_b6,rn115_b7,rn115_b8,rn115_b9,Bool.and_self]
#print axioms rn115_ok
end Erdos539Twelve
