/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ElevenCertBase
namespace Erdos539Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def node10 : Node := ⟨1,([0,0,0,1,1,1,1,1,2,2,2],[5]),[([1,1,2,7,7,7,9,9,14,15,15],[4,5]),([1,1,2,7,7,7,9,9,15,15,15],[5,5]),([1,1,2,7,7,8,9,9,14,14,15],[4,5]),([1,1,2,7,7,8,9,9,14,15,15],[5,5]),([1,1,2,7,7,9,9,9,14,14,15],[4,5]),([1,1,2,7,7,9,9,9,14,15,15],[4,5]),([1,1,2,7,8,8,9,9,14,14,15],[5,5]),([1,1,2,7,8,9,9,9,14,14,15],[4,5]),([1,2,2,7,7,7,8,9,14,15,15],[4,5]),([1,2,2,7,7,7,8,9,15,15,15],[5,5]),([1,2,2,7,7,7,9,9,14,15,15],[4,5]),([1,2,2,7,7,7,9,9,15,15,15],[4,5]),([1,2,2,7,7,8,8,9,14,15,15],[5,5]),([1,2,2,7,7,8,9,9,14,14,15],[4,5]),([1,2,2,7,7,8,9,9,14,15,15],[4,5])]⟩
theorem node10_ok : checkNode node10=true := by decide +kernel
def node34 : Node := ⟨2,([0,0,0,0,1,1,7,8,8,8,8],[6,6]),[([1,2,2,2,8,8,50,56,56,56,57],[5,6,6])]⟩
theorem node34_ok : checkNode node34=true := by decide +kernel
def node58 : Node := ⟨2,([0,0,0,1,1,7,7,7,8,8,8],[6,5]),[([0,0,1,7,7,50,50,50,56,56,56],[6,6,5]),([0,1,1,7,7,50,50,50,56,56,56],[5,6,5]),([0,1,1,7,7,50,50,50,56,56,56],[6,6,5])]⟩
theorem node58_ok : checkNode node58=true := by decide +kernel
def node82 : Node := ⟨2,([0,0,0,2,2,2,2,8,8,8,8],[4,6]),[]⟩
theorem node82_ok : checkNode node82=true := by decide +kernel
def node106 : Node := ⟨2,([1,1,1,2,2,2,7,7,7,7,8],[4,6]),[]⟩
theorem node106_ok : checkNode node106=true := by decide +kernel
def node130 : Node := ⟨2,([1,1,2,2,3,3,3,7,7,7,8],[5,6]),[]⟩
theorem node130_ok : checkNode node130=true := by decide +kernel
def node154 : Node := ⟨2,([1,1,2,7,9,9,9,14,14,14,15],[4,4]),[]⟩
theorem node154_ok : checkNode node154=true := by decide +kernel
def node178 : Node := ⟨2,([1,2,2,3,3,3,7,7,7,8,8],[5,5]),[]⟩
theorem node178_ok : checkNode node178=true := by decide +kernel
def node202 : Node := ⟨2,([2,3,3,3,8,8,8,9,14,14,14],[5,4]),[]⟩
theorem node202_ok : checkNode node202=true := by decide +kernel
def node226 : Node := ⟨3,([0,1,1,7,7,7,7,49,50,50,50],[6,6,6]),[]⟩
theorem node226_ok : checkNode node226=true := by decide +kernel
def node250 : Node := ⟨3,([0,7,7,8,8,8,49,49,50,50,50],[5,5,6]),[]⟩
theorem node250_ok : checkNode node250=true := by decide +kernel
def node274 : Node := ⟨3,([1,2,2,2,8,50,50,50,56,56,56],[5,6,5]),[]⟩
theorem node274_ok : checkNode node274=true := by decide +kernel
def node298 : Node := ⟨3,([7,7,8,8,14,14,14,50,50,50,56],[6,5,6]),[]⟩
theorem node298_ok : checkNode node298=true := by decide +kernel
def node322 : Node := ⟨3,([7,8,14,14,14,50,50,50,56,56,57],[6,5,6]),[]⟩
theorem node322_ok : checkNode node322=true := by decide +kernel
def shard10 : List Node := [node10,node34,node58,node82,node106,node130,node154,node178,node202,node226,node250,node274,node298,node322]
theorem shard10_ok : shard10.all checkNode=true := by
  simp only [shard10,List.all_cons,List.all_nil,node10_ok,node34_ok,node58_ok,node82_ok,node106_ok,node130_ok,node154_ok,node178_ok,node202_ok,node226_ok,node250_ok,node274_ok,node298_ok,node322_ok,Bool.and_self]
#print axioms shard10_ok
end Erdos539Eleven
