/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Generated witnessed t3 rejection trees; untrusted until kernel checked. -/
module
public import C9ThreeRejectTree
public import C9NineThreeFrames
@[expose] public section
namespace C9Collision
open C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def reqs3_159 : List ThreeReq := [((6,15),(9,12))]
def tree3_159 : ThreeRejectTree :=
  (.collision (1,10))
theorem reqs3_ok_159 : reqs3_159.all (threeReqValid C9NineThree.f159)=true := by decide +kernel
theorem tree3_ok_159 : checkThreeTree C9NineThree.f159 (C9NineThree.data C9NineThree.f159)
    reqs3_159 tree3_159 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f159)))
    (start (C9NineThree.data C9NineThree.f159))=true := by decide +kernel
#print axioms reqs3_ok_159
#print axioms tree3_ok_159
def reqs3_160 : List ThreeReq := [((6,15),(9,12))]
def tree3_160 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.localFail 3)) (.collision (5,6))) (.fork (.leaf (.arcFail (6,8))) (.collision (5,6)))) (.collision (5,6))) (.collision (6,7))) (.collision (0,1))) (.collision (8,0)))) (.collision (0,1))) (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.leaf (.arcFail (4,6))) (.collision (5,6)))) (.collision (4,5))) (.collision (2,3))) (.collision (0,1))) (.collision (2,3))))
  (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (8,0)))) (.collision (0,1))))))) (.collision (6,7))) (.collision (0,1))) (.collision (6,7))) (.collision (5,6)))) (.skip (.skip (.skip (.fork (.fork (.skip (.demand ((6,15),(9,12)))) (.collision (0,1))) (.collision (0,1))))))) (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (0,1)))))))) (.collision (0,1)))) (.collision (5,6)))) (.collision (5,6))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))))
theorem reqs3_ok_160 : reqs3_160.all (threeReqValid C9NineThree.f160)=true := by decide +kernel
theorem tree3_ok_160 : checkThreeTree C9NineThree.f160 (C9NineThree.data C9NineThree.f160)
    reqs3_160 tree3_160 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f160)))
    (start (C9NineThree.data C9NineThree.f160))=true := by decide +kernel
#print axioms reqs3_ok_160
#print axioms tree3_ok_160
def reqs3_161 : List ThreeReq := []
def tree3_161 : ThreeRejectTree :=
  (.collision (2,3))
theorem reqs3_ok_161 : reqs3_161.all (threeReqValid C9NineThree.f161)=true := by decide +kernel
theorem tree3_ok_161 : checkThreeTree C9NineThree.f161 (C9NineThree.data C9NineThree.f161)
    reqs3_161 tree3_161 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f161)))
    (start (C9NineThree.data C9NineThree.f161))=true := by decide +kernel
#print axioms reqs3_ok_161
#print axioms tree3_ok_161
def reqs3_162 : List ThreeReq := [((6,15),(9,12))]
def tree3_162 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.localFail 3)) (.collision (7,8))) (.fork (.leaf (.localFail 3)) (.collision (6,7)))) (.fork (.skip (.leaf (.arcFail (6,7)))) (.collision (5,6)))) (.collision (2,3))) (.fork (.skip (.fork (.skip (.leaf (.arcFail (5,7)))) (.skip (.leaf (.arcFail (5,7)))))) (.collision (2,3)))) (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (5,6))) (.collision
  (7,8))) (.collision (3,4))) (.collision (3,4))) (.collision (2,3))) (.collision (3,4)))) (.collision (1,2))) (.collision (0,1)))) (.collision (2,3))) (.collision (2,3)))) (.collision (0,1))) (.collision (2,3))) (.collision (0,1))) (.collision (2,3))) (.skip (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (7,8))) (.collision (0,1))) (.collision (2,3))) (.collision (0,1))))) (.skip (.skip (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.leaf (.localFail 3)) (.collision (6,7))) (.collision (3,4))) (.collision (0,1))) (.collision (2,3))) (.collision (3,4)))) (.collision (0,1))) (.collision (0,1)))) (.collision (2,3))) (.collision (0,1))))
  (.collision (0,1))) (.collision (2,3))) (.collision (0,1))))))) (.collision (0,1))) (.collision (0,1))) (.collision (2,3))) (.collision (2,3))) (.collision (0,1)))) (.collision (0,1))))))) (.collision (1,2))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1)))
theorem reqs3_ok_162 : reqs3_162.all (threeReqValid C9NineThree.f162)=true := by decide +kernel
theorem tree3_ok_162 : checkThreeTree C9NineThree.f162 (C9NineThree.data C9NineThree.f162)
    reqs3_162 tree3_162 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f162)))
    (start (C9NineThree.data C9NineThree.f162))=true := by decide +kernel
#print axioms reqs3_ok_162
#print axioms tree3_ok_162
def reqs3_163 : List ThreeReq := [((6,15),(9,12))]
def tree3_163 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (2,3))) (.collision (5,6))) (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.localFail 4)) (.collision (6,7))) (.fork (.leaf (.arcFail (6,8))) (.collision (5,6)))) (.collision (5,6))) (.collision (3,4))) (.collision (2,3))) (.collision (2,3))) (.fork (.fork (.fork (.fork (.skip (.fork (.leaf (.arcFail (4,8))) (.collision (6,7)))) (.collision (5,6))) (.collision (0,1))) (.collision (2,3)))
  (.collision (2,3)))) (.collision (2,3)))) (.collision (2,3))) (.collision (3,4))) (.collision (2,3))) (.collision (3,4)))) (.collision (0,1)))) (.collision (2,3))) (.collision (3,4))) (.collision (2,3))) (.collision (2,3))))))))))) (.collision (6,7)))) (.collision (5,6))) (.collision (2,3))) (.collision (1,2))) (.collision (2,3)))))
theorem reqs3_ok_163 : reqs3_163.all (threeReqValid C9NineThree.f163)=true := by decide +kernel
theorem tree3_ok_163 : checkThreeTree C9NineThree.f163 (C9NineThree.data C9NineThree.f163)
    reqs3_163 tree3_163 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f163)))
    (start (C9NineThree.data C9NineThree.f163))=true := by decide +kernel
#print axioms reqs3_ok_163
#print axioms tree3_ok_163
def reqs3_164 : List ThreeReq := [((6,15),(9,12))]
def tree3_164 : ThreeRejectTree :=
  (.collision (2,11))
theorem reqs3_ok_164 : reqs3_164.all (threeReqValid C9NineThree.f164)=true := by decide +kernel
theorem tree3_ok_164 : checkThreeTree C9NineThree.f164 (C9NineThree.data C9NineThree.f164)
    reqs3_164 tree3_164 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f164)))
    (start (C9NineThree.data C9NineThree.f164))=true := by decide +kernel
#print axioms reqs3_ok_164
#print axioms tree3_ok_164
def threeShard10 : List C9NineThree.Frame := [C9NineThree.f159,C9NineThree.f160,C9NineThree.f161,C9NineThree.f162,C9NineThree.f163,C9NineThree.f164]
theorem certThreeShard10 (f : C9NineThree.Frame) (h : f∈threeShard10) :
    ∃ reqs c,reqs.all (threeReqValid f)=true ∧
      checkThreeTree f (C9NineThree.data f) reqs c
        (unorderedPairs (List.range (C9NineThree.P f))) (start (C9NineThree.data f))=true := by
  simp only [threeShard10,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h
  · subst f; exact ⟨reqs3_159,tree3_159,reqs3_ok_159,tree3_ok_159⟩
  · subst f; exact ⟨reqs3_160,tree3_160,reqs3_ok_160,tree3_ok_160⟩
  · subst f; exact ⟨reqs3_161,tree3_161,reqs3_ok_161,tree3_ok_161⟩
  · subst f; exact ⟨reqs3_162,tree3_162,reqs3_ok_162,tree3_ok_162⟩
  · subst f; exact ⟨reqs3_163,tree3_163,reqs3_ok_163,tree3_ok_163⟩
  · subst f; exact ⟨reqs3_164,tree3_164,reqs3_ok_164,tree3_ok_164⟩
#print axioms certThreeShard10
end C9Collision
