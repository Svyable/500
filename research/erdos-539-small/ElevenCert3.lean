/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ElevenCertBase
namespace Erdos539Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def node3 : Node := ⟨1,([0,0,0,0,0,0,1,1,1,1,1],[6]),[([0,0,0,0,0,1,7,7,8,8,8],[6,6]),([0,0,0,0,0,1,7,8,8,8,8],[5,6]),([0,0,0,0,0,1,7,8,8,8,8],[6,6]),([0,0,0,0,1,1,7,7,8,8,8],[5,6]),([0,0,0,0,1,1,7,7,8,8,8],[6,6]),([0,0,0,0,1,1,7,8,8,8,8],[5,6]),([0,0,0,0,1,1,7,8,8,8,8],[6,6]),([0,0,0,1,1,1,7,7,8,8,8],[5,6]),([0,0,0,1,1,1,7,7,8,8,8],[6,6]),([0,0,0,1,1,1,7,8,8,8,8],[6,6]),([0,0,0,2,2,2,7,8,8,8,8],[4,6]),([0,0,1,1,1,1,7,7,7,7,7],[6,6]),([0,1,1,1,1,1,7,7,7,7,7],[5,6]),([0,1,1,1,1,1,7,7,7,7,7],[6,6]),([1,1,1,2,2,2,7,7,7,7,8],[4,6]),([1,1,1,2,2,2,7,7,7,8,8],[5,6]),([1,1,2,2,2,2,7,7,7,7,8],[4,6]),([1,1,2,2,2,2,7,7,7,8,8],[4,6]),([1,2,2,2,2,2,7,7,7,7,7],[5,6]),([1,2,2,3,3,3,7,7,7,8,8],[5,6]),([2,2,2,3,3,3,7,7,7,8,8],[5,6])]⟩
theorem node3_ok : checkNode node3=true := by decide +kernel
def node27 : Node := ⟨2,([0,0,0,0,1,1,7,7,8,8,8],[5,5]),[([1,2,2,2,8,8,50,50,56,56,56],[5,5,5])]⟩
theorem node27_ok : checkNode node27=true := by decide +kernel
def node51 : Node := ⟨2,([0,0,0,1,1,1,7,7,8,8,8],[6,5]),[]⟩
theorem node51_ok : checkNode node51=true := by decide +kernel
def node75 : Node := ⟨2,([0,0,0,1,7,8,8,8,8,8,8],[6,6]),[]⟩
theorem node75_ok : checkNode node75=true := by decide +kernel
def node99 : Node := ⟨2,([1,1,1,1,2,2,2,7,7,7,7],[4,6]),[]⟩
theorem node99_ok : checkNode node99=true := by decide +kernel
def node123 : Node := ⟨2,([1,1,2,2,2,2,7,7,7,8,8],[4,6]),[]⟩
theorem node123_ok : checkNode node123=true := by decide +kernel
def node147 : Node := ⟨2,([1,1,2,7,7,9,9,9,14,15,15],[4,5]),[]⟩
theorem node147_ok : checkNode node147=true := by decide +kernel
def node171 : Node := ⟨2,([1,2,2,2,7,7,8,9,14,15,15],[4,4]),[]⟩
theorem node171_ok : checkNode node171=true := by decide +kernel
def node195 : Node := ⟨2,([2,2,3,3,3,7,7,7,8,8,8],[5,6]),[]⟩
theorem node195_ok : checkNode node195=true := by decide +kernel
def node219 : Node := ⟨3,([0,1,1,1,1,7,49,49,56,56,56],[6,6,5]),[]⟩
theorem node219_ok : checkNode node219=true := by decide +kernel
def node243 : Node := ⟨3,([0,1,7,7,8,8,8,49,49,49,49],[6,5,6]),[]⟩
theorem node243_ok : checkNode node243=true := by decide +kernel
def node267 : Node := ⟨3,([1,2,2,2,8,8,50,50,56,56,56],[5,5,6]),[]⟩
theorem node267_ok : checkNode node267=true := by decide +kernel
def node291 : Node := ⟨3,([1,7,7,7,8,8,8,51,51,51,51],[4,6,6]),[]⟩
theorem node291_ok : checkNode node291=true := by decide +kernel
def node315 : Node := ⟨3,([7,8,8,14,14,14,50,50,50,56,57],[6,5,5]),[]⟩
theorem node315_ok : checkNode node315=true := by decide +kernel
def shard3 : List Node := [node3,node27,node51,node75,node99,node123,node147,node171,node195,node219,node243,node267,node291,node315]
theorem shard3_ok : shard3.all checkNode=true := by
  simp only [shard3,List.all_cons,List.all_nil,node3_ok,node27_ok,node51_ok,node75_ok,node99_ok,node123_ok,node147_ok,node171_ok,node195_ok,node219_ok,node243_ok,node267_ok,node291_ok,node315_ok,Bool.and_self]
#print axioms shard3_ok
end Erdos539Eleven
