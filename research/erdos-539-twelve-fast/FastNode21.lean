/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
import TwelveSlack
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn21_b0 : checkBlockP rn21.node block0=true := by
  apply checkBlockFast_sound
  decide +kernel
theorem rn21_b1 : checkBlockP rn21.node block1=true := by
  apply checkBlockFast_sound
  decide +kernel
theorem rn21_b2 : checkBlockP rn21.node block2=true := by
  apply checkBlockFast_sound
  decide +kernel
theorem rn21_b3 : checkBlockP rn21.node block3=true := by
  apply checkBlockFast_sound
  decide +kernel
theorem rn21_b4 : checkBlockP rn21.node block4=true := by
  apply checkBlockFast_sound
  decide +kernel
theorem rn21_b5 : checkBlockP rn21.node block5=true := by
  apply checkBlockFast_sound
  decide +kernel
theorem rn21_b6 : checkBlockP rn21.node block6=true := by
  apply checkBlockFast_sound
  decide +kernel
theorem rn21_b7 : checkBlockP rn21.node block7=true := by
  apply checkBlockFast_sound
  decide +kernel
theorem rn21_b8 : checkBlockP rn21.node (block8.take 1)=true := by
  apply checkBlockFast_sound
  decide +kernel
theorem rn21_ok : rcheck rn21=true := by
  apply rcheck_blocks rn21 prefix64
  · exact prefix64_ok
  · simp only [prefix64,List.all_cons,List.all_nil,rn21_b0,rn21_b1,rn21_b2,rn21_b3,rn21_b4,rn21_b5,rn21_b6,rn21_b7,rn21_b8,Bool.and_self]
#print axioms rn21_ok
end Erdos539Twelve
