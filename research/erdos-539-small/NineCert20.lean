/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import NineCertBase
namespace Erdos539Nine
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def node20 : Node := ⟨1,([0,1,1,2,2,3,3,4,4],[3]),[]⟩
theorem node20_ok : checkNode node20=true := by decide +kernel
def node44 : Node := ⟨2,([0,0,0,1,6,7,7,7,12],[5,4]),[]⟩
theorem node44_ok : checkNode node44=true := by decide +kernel
def node68 : Node := ⟨2,([0,0,1,6,6,6,6,7,7],[5,5]),[]⟩
theorem node68_ok : checkNode node68=true := by decide +kernel
def node92 : Node := ⟨2,([0,1,1,1,6,12,12,12,12],[5,4]),[]⟩
theorem node92_ok : checkNode node92=true := by decide +kernel
def node116 : Node := ⟨2,([1,1,1,1,2,6,6,6,6],[4,5]),[]⟩
theorem node116_ok : checkNode node116=true := by decide +kernel
def node140 : Node := ⟨2,([1,1,2,2,6,6,7,7,8],[4,5]),[]⟩
theorem node140_ok : checkNode node140=true := by decide +kernel
def node164 : Node := ⟨2,([1,1,2,6,7,7,12,12,12],[4,5]),[]⟩
theorem node164_ok : checkNode node164=true := by decide +kernel
def node188 : Node := ⟨2,([1,2,2,3,3,6,6,6,7],[4,5]),[]⟩
theorem node188_ok : checkNode node188=true := by decide +kernel
def node212 : Node := ⟨2,([1,2,2,7,7,12,13,18,18],[4,4]),[]⟩
theorem node212_ok : checkNode node212=true := by decide +kernel
def node236 : Node := ⟨2,([2,2,2,3,3,6,6,7,7],[4,5]),[]⟩
theorem node236_ok : checkNode node236=true := by decide +kernel
def node260 : Node := ⟨2,([2,3,3,7,8,8,12,12,13],[4,5]),[]⟩
theorem node260_ok : checkNode node260=true := by decide +kernel
def node284 : Node := ⟨3,([0,0,1,7,7,7,36,36,36],[5,5,5]),[]⟩
theorem node284_ok : checkNode node284=true := by decide +kernel
def shard20 : List Node := [node20,node44,node68,node92,node116,node140,node164,node188,node212,node236,node260,node284]
theorem shard20_ok : shard20.all checkNode=true := by
  simp only [shard20,List.all_cons,List.all_nil,node20_ok,node44_ok,node68_ok,node92_ok,node116_ok,node140_ok,node164_ok,node188_ok,node212_ok,node236_ok,node260_ok,node284_ok,Bool.and_self]
#print axioms shard20_ok
end Erdos539Nine
