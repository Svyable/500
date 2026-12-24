/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import NineCertBase
namespace Erdos539Nine
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def node13 : Node := ⟨1,([0,0,1,1,2,2,2,3,3],[4]),[([1,2,7,7,12,12,13,18,18],[4,4])]⟩
theorem node13_ok : checkNode node13=true := by decide +kernel
def node37 : Node := ⟨2,([0,0,0,1,1,7,7,7,7],[5,5]),[]⟩
theorem node37_ok : checkNode node37=true := by decide +kernel
def node61 : Node := ⟨2,([0,0,1,1,6,6,7,7,12],[5,4]),[]⟩
theorem node61_ok : checkNode node61=true := by decide +kernel
def node85 : Node := ⟨2,([0,1,1,1,6,6,6,6,7],[5,5]),[]⟩
theorem node85_ok : checkNode node85=true := by decide +kernel
def node109 : Node := ⟨2,([0,1,2,2,2,6,7,7,7],[4,5]),[]⟩
theorem node109_ok : checkNode node109=true := by decide +kernel
def node133 : Node := ⟨2,([1,1,2,2,2,6,6,6,7],[5,5]),[]⟩
theorem node133_ok : checkNode node133=true := by decide +kernel
def node157 : Node := ⟨2,([1,1,2,6,6,7,12,12,13],[4,3]),[]⟩
theorem node157_ok : checkNode node157=true := by decide +kernel
def node181 : Node := ⟨2,([1,2,2,2,6,7,7,7,8],[4,5]),[]⟩
theorem node181_ok : checkNode node181=true := by decide +kernel
def node205 : Node := ⟨2,([1,2,2,6,7,8,8,13,13],[4,4]),[]⟩
theorem node205_ok : checkNode node205=true := by decide +kernel
def node229 : Node := ⟨2,([1,6,6,7,7,12,12,13,13],[5,4]),[]⟩
theorem node229_ok : checkNode node229=true := by decide +kernel
def node253 : Node := ⟨2,([2,3,3,4,6,6,7,7,8],[3,5]),[]⟩
theorem node253_ok : checkNode node253=true := by decide +kernel
def node277 : Node := ⟨2,([3,4,4,6,6,7,8,8,9],[3,5]),[]⟩
theorem node277_ok : checkNode node277=true := by decide +kernel
def node301 : Node := ⟨3,([1,6,6,6,7,7,36,36,36],[5,5,5]),[]⟩
theorem node301_ok : checkNode node301=true := by decide +kernel
def shard13 : List Node := [node13,node37,node61,node85,node109,node133,node157,node181,node205,node229,node253,node277,node301]
theorem shard13_ok : shard13.all checkNode=true := by
  simp only [shard13,List.all_cons,List.all_nil,node13_ok,node37_ok,node61_ok,node85_ok,node109_ok,node133_ok,node157_ok,node181_ok,node205_ok,node229_ok,node253_ok,node277_ok,node301_ok,Bool.and_self]
#print axioms shard13_ok
end Erdos539Nine
