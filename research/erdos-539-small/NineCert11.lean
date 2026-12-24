/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import NineCertBase
namespace Erdos539Nine
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def node11 : Node := ⟨1,([0,0,1,1,1,1,2,2,2],[4]),[([0,1,6,6,7,7,12,12,12],[5,4]),([0,1,6,7,7,7,12,12,12],[5,4]),([1,2,6,6,7,7,12,12,13],[4,4]),([1,2,6,6,7,8,12,13,13],[4,4]),([1,2,6,6,8,8,12,13,13],[3,4]),([1,2,6,7,7,7,12,12,12],[4,4]),([1,2,6,7,7,8,12,12,13],[4,4]),([1,2,6,7,8,8,12,12,13],[3,4]),([1,2,6,7,8,8,12,13,13],[4,4]),([1,2,7,7,8,8,12,12,13],[4,4])]⟩
theorem node11_ok : checkNode node11=true := by decide +kernel
def node35 : Node := ⟨2,([0,0,0,1,1,6,6,7,7],[5,5]),[]⟩
theorem node35_ok : checkNode node35=true := by decide +kernel
def node59 : Node := ⟨2,([0,0,1,1,6,6,6,7,12],[5,4]),[]⟩
theorem node59_ok : checkNode node59=true := by decide +kernel
def node83 : Node := ⟨2,([0,1,1,1,2,6,6,6,7],[4,5]),[]⟩
theorem node83_ok : checkNode node83=true := by decide +kernel
def node107 : Node := ⟨2,([0,1,2,2,2,2,6,6,6],[4,5]),[]⟩
theorem node107_ok : checkNode node107=true := by decide +kernel
def node131 : Node := ⟨2,([1,1,2,2,2,2,6,7,7],[4,5]),[]⟩
theorem node131_ok : checkNode node131=true := by decide +kernel
def node155 : Node := ⟨2,([1,1,2,6,6,7,7,12,12],[4,4]),[]⟩
theorem node155_ok : checkNode node155=true := by decide +kernel
def node179 : Node := ⟨2,([1,2,2,2,6,6,7,7,12],[3,4]),[]⟩
theorem node179_ok : checkNode node179=true := by decide +kernel
def node203 : Node := ⟨2,([1,2,2,6,7,7,8,12,13],[4,4]),[]⟩
theorem node203_ok : checkNode node203=true := by decide +kernel
def node227 : Node := ⟨2,([1,6,6,7,7,12,12,12,12],[5,4]),[]⟩
theorem node227_ok : checkNode node227=true := by decide +kernel
def node251 : Node := ⟨2,([2,3,3,4,4,6,6,7,8],[3,5]),[]⟩
theorem node251_ok : checkNode node251=true := by decide +kernel
def node275 : Node := ⟨2,([3,4,4,6,6,7,7,8,8],[3,5]),[]⟩
theorem node275_ok : checkNode node275=true := by decide +kernel
def node299 : Node := ⟨3,([0,1,6,7,7,7,36,36,36],[5,5,5]),[]⟩
theorem node299_ok : checkNode node299=true := by decide +kernel
def shard11 : List Node := [node11,node35,node59,node83,node107,node131,node155,node179,node203,node227,node251,node275,node299]
theorem shard11_ok : shard11.all checkNode=true := by
  simp only [shard11,List.all_cons,List.all_nil,node11_ok,node35_ok,node59_ok,node83_ok,node107_ok,node131_ok,node155_ok,node179_ok,node203_ok,node227_ok,node251_ok,node275_ok,node299_ok,Bool.and_self]
#print axioms shard11_ok
end Erdos539Nine
