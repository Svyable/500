/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ElevenCertBase
namespace Erdos539Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def node13 : Node := ⟨1,([0,0,0,1,1,2,2,2,3,3,3],[5]),[]⟩
theorem node13_ok : checkNode node13=true := by decide +kernel
def node37 : Node := ⟨2,([0,0,0,0,1,7,7,8,8,8,8],[5,5]),[([1,2,2,2,8,50,50,56,56,56,57],[5,5,5])]⟩
theorem node37_ok : checkNode node37=true := by decide +kernel
def node61 : Node := ⟨2,([0,0,0,1,1,7,7,8,8,8,8],[5,6]),[]⟩
theorem node61_ok : checkNode node61=true := by decide +kernel
def node85 : Node := ⟨2,([0,0,1,1,1,1,1,7,7,7,7],[5,6]),[([0,1,7,7,8,8,8,49,49,49,49],[6,5,6]),([0,1,7,8,8,8,8,49,49,49,49],[5,5,6]),([0,1,7,8,8,8,8,49,49,49,49],[6,5,6])]⟩
theorem node85_ok : checkNode node85=true := by decide +kernel
def node109 : Node := ⟨2,([1,1,1,2,7,7,7,7,9,9,9],[4,6]),[]⟩
theorem node109_ok : checkNode node109=true := by decide +kernel
def node133 : Node := ⟨2,([1,1,2,2,7,7,8,9,14,15,15],[5,4]),[]⟩
theorem node133_ok : checkNode node133=true := by decide +kernel
def node157 : Node := ⟨2,([1,2,2,2,2,2,7,7,7,7,7],[5,6]),[]⟩
theorem node157_ok : checkNode node157=true := by decide +kernel
def node181 : Node := ⟨2,([1,2,2,7,7,7,8,9,15,15,15],[5,5]),[]⟩
theorem node181_ok : checkNode node181=true := by decide +kernel
def node205 : Node := ⟨2,([2,3,3,3,8,9,9,14,14,14,15],[5,4]),[]⟩
theorem node205_ok : checkNode node205=true := by decide +kernel
def node229 : Node := ⟨3,([0,1,1,7,7,50,50,50,56,56,56],[6,5,5]),[]⟩
theorem node229_ok : checkNode node229=true := by decide +kernel
def node253 : Node := ⟨3,([1,1,1,2,2,2,8,50,56,56,56],[5,6,6]),[]⟩
theorem node253_ok : checkNode node253=true := by decide +kernel
def node277 : Node := ⟨3,([1,2,2,2,8,50,50,56,56,56,57],[5,5,6]),[]⟩
theorem node277_ok : checkNode node277=true := by decide +kernel
def node301 : Node := ⟨3,([7,7,8,14,14,14,50,50,50,56,57],[5,5,5]),[]⟩
theorem node301_ok : checkNode node301=true := by decide +kernel
def node325 : Node := ⟨3,([7,8,14,14,14,50,50,50,56,57,57],[6,5,5]),[]⟩
theorem node325_ok : checkNode node325=true := by decide +kernel
def shard13 : List Node := [node13,node37,node61,node85,node109,node133,node157,node181,node205,node229,node253,node277,node301,node325]
theorem shard13_ok : shard13.all checkNode=true := by
  simp only [shard13,List.all_cons,List.all_nil,node13_ok,node37_ok,node61_ok,node85_ok,node109_ok,node133_ok,node157_ok,node181_ok,node205_ok,node229_ok,node253_ok,node277_ok,node301_ok,node325_ok,Bool.and_self]
#print axioms shard13_ok
end Erdos539Eleven
