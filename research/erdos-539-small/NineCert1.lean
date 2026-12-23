/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import NineCertBase
namespace Erdos539Nine
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def node1 : Node := ⟨1,([0,0,0,0,0,0,1,1,1],[5]),[([0,0,0,0,1,1,6,6,7],[5,5]),([0,0,0,0,1,1,6,7,7],[5,5]),([0,0,0,0,1,1,7,7,7],[5,5]),([0,0,0,1,1,1,6,6,6],[5,5]),([0,0,0,1,1,1,6,6,7],[5,5]),([0,0,0,1,1,1,6,7,7],[5,5]),([0,0,0,1,1,1,7,7,7],[5,5]),([0,0,0,1,1,1,8,8,8],[3,5]),([0,0,0,1,1,2,6,7,7],[4,5]),([0,0,0,1,2,2,7,7,7],[4,5]),([0,0,0,2,2,2,7,7,7],[3,5]),([0,0,1,1,1,1,6,6,6],[5,5]),([0,0,1,1,1,1,6,6,7],[5,5]),([0,0,1,1,1,1,6,7,7],[5,5]),([0,0,1,1,1,1,8,8,8],[4,5]),([0,0,1,1,1,2,6,6,7],[4,5]),([0,0,1,1,2,2,6,7,7],[4,5]),([0,0,1,2,2,2,6,7,7],[3,5]),([0,0,1,2,2,2,7,7,7],[4,5]),([0,1,1,1,1,1,6,6,6],[5,5]),([0,1,1,1,1,2,6,6,6],[4,5]),([0,1,1,1,2,2,6,6,7],[4,5]),([0,1,1,2,2,2,6,6,7],[3,5]),([0,1,1,2,2,2,6,7,7],[4,5]),([0,1,2,2,2,2,6,6,6],[4,5]),([1,1,1,1,2,2,6,6,6],[4,5]),([1,1,1,2,2,2,6,6,6],[3,5]),([1,1,1,2,2,2,6,6,6],[5,5]),([1,1,1,2,2,2,6,6,7],[4,5]),([1,1,1,2,2,2,6,7,8],[4,5]),([1,1,2,2,2,2,6,7,7],[4,5]),([1,1,2,2,3,3,6,6,6],[4,5]),([1,1,2,2,3,3,6,6,7],[4,5]),([1,2,2,2,3,3,6,6,7],[4,5]),([1,2,2,3,3,3,6,6,7],[4,5]),([1,2,2,3,3,4,6,6,7],[3,5]),([1,2,2,3,4,4,6,6,7],[3,5]),([1,2,3,3,4,4,6,6,7],[3,5]),([2,2,3,3,4,4,6,6,7],[3,5]),([2,2,3,3,4,4,6,7,7],[3,5])]⟩
theorem node1_ok : checkNode node1=true := by decide +kernel
def node25 : Node := ⟨2,([0,0,0,0,1,6,7,7,7],[5,5]),[([0,1,1,1,6,36,42,42,42],[5,5,5])]⟩
theorem node25_ok : checkNode node25=true := by decide +kernel
def node49 : Node := ⟨2,([0,0,1,1,1,1,8,8,8],[4,5]),[]⟩
theorem node49_ok : checkNode node49=true := by decide +kernel
def node73 : Node := ⟨2,([0,0,1,6,7,7,12,12,12],[5,3]),[]⟩
theorem node73_ok : checkNode node73=true := by decide +kernel
def node97 : Node := ⟨2,([0,1,1,2,6,6,7,7,12],[4,4]),[]⟩
theorem node97_ok : checkNode node97=true := by decide +kernel
def node121 : Node := ⟨2,([1,1,1,2,2,6,6,6,7],[4,5]),[]⟩
theorem node121_ok : checkNode node121=true := by decide +kernel
def node145 : Node := ⟨2,([1,1,2,2,6,7,7,8,12],[4,4]),[]⟩
theorem node145_ok : checkNode node145=true := by decide +kernel
def node169 : Node := ⟨2,([1,1,2,6,8,8,12,13,13],[4,3]),[]⟩
theorem node169_ok : checkNode node169=true := by decide +kernel
def node193 : Node := ⟨2,([1,2,2,6,6,7,7,7,8],[4,5]),[]⟩
theorem node193_ok : checkNode node193=true := by decide +kernel
def node217 : Node := ⟨2,([1,2,6,6,8,8,12,13,13],[3,4]),[]⟩
theorem node217_ok : checkNode node217=true := by decide +kernel
def node241 : Node := ⟨2,([2,2,3,3,6,6,6,7,7],[4,5]),[]⟩
theorem node241_ok : checkNode node241=true := by decide +kernel
def node265 : Node := ⟨2,([2,7,7,7,8,12,12,12,13],[4,4]),[]⟩
theorem node265_ok : checkNode node265=true := by decide +kernel
def node289 : Node := ⟨3,([0,1,1,1,6,36,42,42,42],[5,5,5]),[]⟩
theorem node289_ok : checkNode node289=true := by decide +kernel
def shard1 : List Node := [node1,node25,node49,node73,node97,node121,node145,node169,node193,node217,node241,node265,node289]
theorem shard1_ok : shard1.all checkNode=true := by
  simp only [shard1,List.all_cons,List.all_nil,node1_ok,node25_ok,node49_ok,node73_ok,node97_ok,node121_ok,node145_ok,node169_ok,node193_ok,node217_ok,node241_ok,node265_ok,node289_ok,Bool.and_self]
#print axioms shard1_ok
end Erdos539Nine
