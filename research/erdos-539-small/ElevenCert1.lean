/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ElevenCertBase
namespace Erdos539Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def node1 : Node := ⟨1,([0,0,0,0,0,0,0,1,1,1,1],[6]),[([0,0,0,0,0,0,1,7,8,8,8],[6,6]),([0,0,0,0,0,1,1,7,8,8,8],[5,6]),([0,0,0,0,0,1,1,7,8,8,8],[6,6]),([0,0,0,0,1,1,1,7,8,8,8],[5,6]),([0,0,0,0,1,1,1,7,8,8,8],[6,6]),([0,0,0,0,1,1,1,8,8,8,8],[6,6]),([0,0,0,0,1,1,1,9,9,9,9],[4,6]),([0,0,0,0,2,2,2,8,8,8,8],[4,6]),([0,0,0,1,1,1,1,7,7,7,7],[6,6]),([0,0,0,1,1,1,1,7,8,8,8],[6,6]),([0,0,0,1,1,1,1,9,9,9,9],[4,6]),([0,0,0,1,2,2,2,7,8,8,8],[4,6]),([0,0,0,1,2,2,2,8,8,8,8],[5,6]),([0,0,0,2,2,2,2,7,8,8,8],[4,6]),([0,0,0,2,2,2,2,8,8,8,8],[4,6]),([0,0,1,1,1,1,1,7,7,7,7],[5,6]),([0,0,1,1,1,1,1,7,7,7,7],[6,6]),([0,1,1,1,1,1,1,7,7,7,7],[5,6]),([0,1,1,1,1,1,1,7,7,7,7],[6,6]),([0,1,2,2,2,2,2,7,7,7,7],[5,6]),([1,1,1,1,2,2,2,7,7,7,7],[4,6]),([1,1,1,1,2,2,2,7,7,7,8],[5,6]),([1,1,1,2,2,2,2,7,7,7,7],[4,6]),([1,1,1,2,2,2,2,7,7,7,8],[4,6]),([1,1,2,2,3,3,3,7,7,7,8],[5,6]),([1,2,2,2,3,3,3,7,7,7,8],[5,6])]⟩
theorem node1_ok : checkNode node1=true := by decide +kernel
def node25 : Node := ⟨2,([0,0,0,0,1,1,1,8,8,8,8],[6,6]),[([1,2,2,2,8,8,8,56,56,56,57],[5,6,6])]⟩
theorem node25_ok : checkNode node25=true := by decide +kernel
def node49 : Node := ⟨2,([0,0,0,1,1,1,7,7,8,8,8],[5,5]),[([0,0,1,8,8,8,49,49,56,56,56],[6,5,5]),([0,1,1,8,8,8,49,49,56,56,56],[5,5,5]),([0,1,1,8,8,8,49,49,56,56,56],[6,5,5])]⟩
theorem node49_ok : checkNode node49=true := by decide +kernel
def node73 : Node := ⟨2,([0,0,0,1,7,7,8,8,8,8,8],[6,6]),[]⟩
theorem node73_ok : checkNode node73=true := by decide +kernel
def node97 : Node := ⟨2,([0,1,1,1,1,7,14,14,14,14,14],[6,5]),[]⟩
theorem node97_ok : checkNode node97=true := by decide +kernel
def node121 : Node := ⟨2,([1,1,2,2,2,2,7,7,7,7,8],[4,6]),[]⟩
theorem node121_ok : checkNode node121=true := by decide +kernel
def node145 : Node := ⟨2,([1,1,2,7,7,8,9,9,14,15,15],[5,5]),[]⟩
theorem node145_ok : checkNode node145=true := by decide +kernel
def node169 : Node := ⟨2,([1,2,2,2,7,7,7,9,15,15,15],[4,4]),[]⟩
theorem node169_ok : checkNode node169=true := by decide +kernel
def node193 : Node := ⟨2,([2,2,2,3,3,3,7,7,7,8,8],[5,6]),[]⟩
theorem node193_ok : checkNode node193=true := by decide +kernel
def node217 : Node := ⟨3,([0,1,1,1,1,7,7,49,56,56,56],[6,5,6]),[]⟩
theorem node217_ok : checkNode node217=true := by decide +kernel
def node241 : Node := ⟨3,([0,1,7,7,7,7,49,50,50,50,50],[6,6,5]),[]⟩
theorem node241_ok : checkNode node241=true := by decide +kernel
def node265 : Node := ⟨3,([1,2,2,2,8,8,8,63,63,63,64],[5,4,6]),[]⟩
theorem node265_ok : checkNode node265=true := by decide +kernel
def node289 : Node := ⟨3,([1,7,7,7,8,8,8,49,49,49,49],[6,6,6]),[]⟩
theorem node289_ok : checkNode node289=true := by decide +kernel
def node313 : Node := ⟨3,([7,8,8,14,14,14,50,50,50,56,57],[5,5,5]),[]⟩
theorem node313_ok : checkNode node313=true := by decide +kernel
def shard1 : List Node := [node1,node25,node49,node73,node97,node121,node145,node169,node193,node217,node241,node265,node289,node313]
theorem shard1_ok : shard1.all checkNode=true := by
  simp only [shard1,List.all_cons,List.all_nil,node1_ok,node25_ok,node49_ok,node73_ok,node97_ok,node121_ok,node145_ok,node169_ok,node193_ok,node217_ok,node241_ok,node265_ok,node289_ok,node313_ok,Bool.and_self]
#print axioms shard1_ok
end Erdos539Eleven
