/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import NineCertBase
namespace Erdos539Nine
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def node10 : Node := ⟨1,([0,0,0,1,1,2,2,3,3],[4]),[([1,1,2,7,7,12,12,18,18],[4,4]),([1,2,2,7,7,12,13,18,18],[4,4])]⟩
theorem node10_ok : checkNode node10=true := by decide +kernel
def node34 : Node := ⟨2,([0,0,0,1,1,6,6,6,7],[5,5]),[]⟩
theorem node34_ok : checkNode node34=true := by decide +kernel
def node58 : Node := ⟨2,([0,0,1,1,6,6,6,7,7],[5,5]),[]⟩
theorem node58_ok : checkNode node58=true := by decide +kernel
def node82 : Node := ⟨2,([0,1,1,1,2,2,6,6,7],[4,5]),[]⟩
theorem node82_ok : checkNode node82=true := by decide +kernel
def node106 : Node := ⟨2,([0,1,1,7,7,7,12,12,12],[5,3]),[]⟩
theorem node106_ok : checkNode node106=true := by decide +kernel
def node130 : Node := ⟨2,([1,1,1,2,6,7,8,8,8],[4,5]),[]⟩
theorem node130_ok : checkNode node130=true := by decide +kernel
def node154 : Node := ⟨2,([1,1,2,6,6,7,7,8,8],[4,5]),[]⟩
theorem node154_ok : checkNode node154=true := by decide +kernel
def node178 : Node := ⟨2,([1,2,2,2,6,6,7,7,7],[4,5]),[]⟩
theorem node178_ok : checkNode node178=true := by decide +kernel
def node202 : Node := ⟨2,([1,2,2,6,7,7,8,12,12],[3,4]),[]⟩
theorem node202_ok : checkNode node202=true := by decide +kernel
def node226 : Node := ⟨2,([1,6,6,6,7,12,13,13,13],[5,4]),[]⟩
theorem node226_ok : checkNode node226=true := by decide +kernel
def node250 : Node := ⟨2,([2,3,3,4,4,6,6,7,7],[3,5]),[]⟩
theorem node250_ok : checkNode node250=true := by decide +kernel
def node274 : Node := ⟨2,([3,3,4,6,6,7,7,8,8],[3,5]),[]⟩
theorem node274_ok : checkNode node274=true := by decide +kernel
def node298 : Node := ⟨3,([0,1,6,6,7,7,36,36,36],[5,5,5]),[]⟩
theorem node298_ok : checkNode node298=true := by decide +kernel
def shard10 : List Node := [node10,node34,node58,node82,node106,node130,node154,node178,node202,node226,node250,node274,node298]
theorem shard10_ok : shard10.all checkNode=true := by
  simp only [shard10,List.all_cons,List.all_nil,node10_ok,node34_ok,node58_ok,node82_ok,node106_ok,node130_ok,node154_ok,node178_ok,node202_ok,node226_ok,node250_ok,node274_ok,node298_ok,Bool.and_self]
#print axioms shard10_ok
end Erdos539Nine
