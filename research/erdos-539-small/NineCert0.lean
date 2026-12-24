/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import NineCertBase
namespace Erdos539Nine
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def node0 : Node := ⟨0,([0,0,0,0,0,0,0,0,0],[]),[([0,0,0,0,0,0,1,1,1],[5]),([0,0,0,0,0,1,1,1,1],[5]),([0,0,0,0,1,1,1,1,1],[5]),([0,0,0,0,1,1,1,1,2],[4]),([0,0,0,0,1,2,2,2,2],[4]),([0,0,0,1,1,1,1,1,1],[5]),([0,0,0,1,1,1,1,2,2],[4]),([0,0,0,1,1,1,2,2,2],[3]),([0,0,0,1,1,1,2,2,2],[5]),([0,0,0,1,1,2,2,3,3],[4]),([0,0,1,1,1,1,2,2,2],[4]),([0,0,1,1,1,2,2,3,3],[4]),([0,0,1,1,2,2,2,3,3],[4]),([0,0,1,1,2,2,3,3,3],[4]),([0,0,1,1,2,2,3,3,4],[3]),([0,0,1,1,2,2,3,4,4],[3]),([0,0,1,1,2,3,3,4,4],[3]),([0,0,1,2,2,3,3,4,4],[3]),([0,1,1,1,1,2,2,2,2],[4]),([0,1,1,2,2,3,3,4,4],[3])]⟩
theorem node0_ok : checkNode node0=true := by decide +kernel
def node24 : Node := ⟨2,([0,0,0,0,1,6,6,7,7],[5,5]),[([0,1,1,1,6,36,36,42,42],[5,5,5])]⟩
theorem node24_ok : checkNode node24=true := by decide +kernel
def node48 : Node := ⟨2,([0,0,1,1,1,1,6,7,7],[5,5]),[]⟩
theorem node48_ok : checkNode node48=true := by decide +kernel
def node72 : Node := ⟨2,([0,0,1,6,7,7,7,12,12],[5,4]),[]⟩
theorem node72_ok : checkNode node72=true := by decide +kernel
def node96 : Node := ⟨2,([0,1,1,2,6,6,6,7,7],[4,5]),[]⟩
theorem node96_ok : checkNode node96=true := by decide +kernel
def node120 : Node := ⟨2,([1,1,1,2,2,2,6,7,8],[4,5]),[]⟩
theorem node120_ok : checkNode node120=true := by decide +kernel
def node144 : Node := ⟨2,([1,1,2,2,6,7,7,8,8],[4,5]),[]⟩
theorem node144_ok : checkNode node144=true := by decide +kernel
def node168 : Node := ⟨2,([1,1,2,6,8,8,12,12,13],[3,3]),[]⟩
theorem node168_ok : checkNode node168=true := by decide +kernel
def node192 : Node := ⟨2,([1,2,2,6,6,6,7,7,8],[3,5]),[]⟩
theorem node192_ok : checkNode node192=true := by decide +kernel
def node216 : Node := ⟨2,([1,2,6,6,7,8,12,13,13],[4,4]),[]⟩
theorem node216_ok : checkNode node216=true := by decide +kernel
def node240 : Node := ⟨2,([2,2,3,3,4,6,6,7,7],[3,5]),[]⟩
theorem node240_ok : checkNode node240=true := by decide +kernel
def node264 : Node := ⟨2,([2,6,7,8,8,12,12,13,13],[3,4]),[]⟩
theorem node264_ok : checkNode node264=true := by decide +kernel
def node288 : Node := ⟨3,([0,1,1,1,6,36,36,42,42],[5,5,5]),[]⟩
theorem node288_ok : checkNode node288=true := by decide +kernel
def shard0 : List Node := [node0,node24,node48,node72,node96,node120,node144,node168,node192,node216,node240,node264,node288]
theorem shard0_ok : shard0.all checkNode=true := by
  simp only [shard0,List.all_cons,List.all_nil,node0_ok,node24_ok,node48_ok,node72_ok,node96_ok,node120_ok,node144_ok,node168_ok,node192_ok,node216_ok,node240_ok,node264_ok,node288_ok,Bool.and_self]
#print axioms shard0_ok
end Erdos539Nine
