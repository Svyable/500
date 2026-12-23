/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ElevenCertBase
namespace Erdos539Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def node16 : Node := ⟨2,([0,0,0,0,0,1,1,7,8,8,8],[6,6]),[([0,1,1,1,1,7,7,49,56,56,56],[6,6,6]),([1,1,2,2,2,8,8,50,56,56,56],[5,6,6])]⟩
theorem node16_ok : checkNode node16=true := by decide +kernel
def node40 : Node := ⟨2,([0,0,0,0,1,7,7,8,8,8,8],[6,6]),[([1,2,2,2,8,50,50,56,56,56,57],[5,6,6])]⟩
theorem node40_ok : checkNode node40=true := by decide +kernel
def node64 : Node := ⟨2,([0,0,0,1,1,7,8,8,8,8,8],[6,5]),[]⟩
theorem node64_ok : checkNode node64=true := by decide +kernel
def node88 : Node := ⟨2,([0,0,1,1,1,1,7,7,7,7,7],[6,6]),[([0,1,7,7,7,7,49,49,50,50,50],[6,6,6]),([0,1,7,7,7,7,49,50,50,50,50],[5,6,6]),([0,1,7,7,7,7,49,50,50,50,50],[6,6,6])]⟩
theorem node88_ok : checkNode node88=true := by decide +kernel
def node112 : Node := ⟨2,([1,1,1,2,7,7,9,9,14,15,15],[5,4]),[]⟩
theorem node112_ok : checkNode node112=true := by decide +kernel
def node136 : Node := ⟨2,([1,1,2,2,7,7,9,14,14,15,15],[4,4]),[]⟩
theorem node136_ok : checkNode node136=true := by decide +kernel
def node160 : Node := ⟨2,([1,2,2,2,2,7,7,7,8,8,8],[4,5]),[]⟩
theorem node160_ok : checkNode node160=true := by decide +kernel
def node184 : Node := ⟨2,([1,2,2,7,7,7,9,14,15,15,15],[4,4]),[]⟩
theorem node184_ok : checkNode node184=true := by decide +kernel
def node208 : Node := ⟨3,([0,0,1,1,7,50,50,50,56,56,56],[6,6,5]),[]⟩
theorem node208_ok : checkNode node208=true := by decide +kernel
def node232 : Node := ⟨3,([0,1,1,7,8,8,8,49,49,49,49],[6,6,6]),[]⟩
theorem node232_ok : checkNode node232=true := by decide +kernel
def node256 : Node := ⟨3,([1,1,2,2,2,8,50,50,56,56,56],[5,6,5]),[]⟩
theorem node256_ok : checkNode node256=true := by decide +kernel
def node280 : Node := ⟨3,([1,2,2,2,8,50,56,56,56,57,57],[5,5,5]),[]⟩
theorem node280_ok : checkNode node280=true := by decide +kernel
def node304 : Node := ⟨3,([7,7,8,14,14,14,50,50,50,56,57],[6,5,6]),[]⟩
theorem node304_ok : checkNode node304=true := by decide +kernel
def shard16 : List Node := [node16,node40,node64,node88,node112,node136,node160,node184,node208,node232,node256,node280,node304]
theorem shard16_ok : shard16.all checkNode=true := by
  simp only [shard16,List.all_cons,List.all_nil,node16_ok,node40_ok,node64_ok,node88_ok,node112_ok,node136_ok,node160_ok,node184_ok,node208_ok,node232_ok,node256_ok,node280_ok,node304_ok,Bool.and_self]
#print axioms shard16_ok
end Erdos539Eleven
