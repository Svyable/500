/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import NineCertBase
namespace Erdos539Nine
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def node16 : Node := ⟨1,([0,0,1,1,2,2,3,4,4],[3]),[]⟩
theorem node16_ok : checkNode node16=true := by decide +kernel
def node40 : Node := ⟨2,([0,0,0,1,6,6,6,7,7],[5,5]),[]⟩
theorem node40_ok : checkNode node40=true := by decide +kernel
def node64 : Node := ⟨2,([0,0,1,2,2,2,6,7,7],[3,5]),[]⟩
theorem node64_ok : checkNode node64=true := by decide +kernel
def node88 : Node := ⟨2,([0,1,1,1,6,6,6,7,12],[5,4]),[]⟩
theorem node88_ok : checkNode node88=true := by decide +kernel
def node112 : Node := ⟨2,([0,1,6,6,7,7,12,12,12],[5,4]),[]⟩
theorem node112_ok : checkNode node112=true := by decide +kernel
def node136 : Node := ⟨2,([1,1,2,2,3,3,6,6,6],[4,5]),[]⟩
theorem node136_ok : checkNode node136=true := by decide +kernel
def node160 : Node := ⟨2,([1,1,2,6,6,8,12,13,13],[4,3]),[]⟩
theorem node160_ok : checkNode node160=true := by decide +kernel
def node184 : Node := ⟨2,([1,2,2,2,7,12,12,12,13],[5,4]),[]⟩
theorem node184_ok : checkNode node184=true := by decide +kernel
def node208 : Node := ⟨2,([1,2,2,7,7,7,12,12,12],[4,3]),[]⟩
theorem node208_ok : checkNode node208=true := by decide +kernel
def node232 : Node := ⟨2,([1,6,7,7,7,12,12,12,12],[5,4]),[]⟩
theorem node232_ok : checkNode node232=true := by decide +kernel
def node256 : Node := ⟨2,([2,3,3,6,6,7,7,8,8],[4,5]),[]⟩
theorem node256_ok : checkNode node256=true := by decide +kernel
def node280 : Node := ⟨2,([3,8,8,9,9,12,12,13,13],[4,4]),[]⟩
theorem node280_ok : checkNode node280=true := by decide +kernel
def node304 : Node := ⟨3,([1,6,6,7,7,7,36,36,36],[5,5,5]),[]⟩
theorem node304_ok : checkNode node304=true := by decide +kernel
def shard16 : List Node := [node16,node40,node64,node88,node112,node136,node160,node184,node208,node232,node256,node280,node304]
theorem shard16_ok : shard16.all checkNode=true := by
  simp only [shard16,List.all_cons,List.all_nil,node16_ok,node40_ok,node64_ok,node88_ok,node112_ok,node136_ok,node160_ok,node184_ok,node208_ok,node232_ok,node256_ok,node280_ok,node304_ok,Bool.and_self]
#print axioms shard16_ok
end Erdos539Nine
