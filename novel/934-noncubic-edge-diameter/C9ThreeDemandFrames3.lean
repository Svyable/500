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
def reqs3_66 : List ThreeReq := [((2,11),(7,16)),((8,17),(11,14))]
def tree3_66 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_66 : reqs3_66.all (threeReqValid C9NineThree.f66)=true := by decide +kernel
theorem tree3_ok_66 : checkThreeTree C9NineThree.f66 (C9NineThree.data C9NineThree.f66)
    reqs3_66 tree3_66 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f66)))
    (start (C9NineThree.data C9NineThree.f66))=true := by decide +kernel
#print axioms reqs3_ok_66
#print axioms tree3_ok_66
def reqs3_67 : List ThreeReq := [((3,12),(7,16)),((8,17),(11,14))]
def tree3_67 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_67 : reqs3_67.all (threeReqValid C9NineThree.f67)=true := by decide +kernel
theorem tree3_ok_67 : checkThreeTree C9NineThree.f67 (C9NineThree.data C9NineThree.f67)
    reqs3_67 tree3_67 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f67)))
    (start (C9NineThree.data C9NineThree.f67))=true := by decide +kernel
#print axioms reqs3_ok_67
#print axioms tree3_ok_67
def reqs3_68 : List ThreeReq := [((2,11),(7,16)),((8,17),(11,14))]
def tree3_68 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_68 : reqs3_68.all (threeReqValid C9NineThree.f68)=true := by decide +kernel
theorem tree3_ok_68 : checkThreeTree C9NineThree.f68 (C9NineThree.data C9NineThree.f68)
    reqs3_68 tree3_68 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f68)))
    (start (C9NineThree.data C9NineThree.f68))=true := by decide +kernel
#print axioms reqs3_ok_68
#print axioms tree3_ok_68
def reqs3_69 : List ThreeReq := []
def tree3_69 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.localFail 3)) (.collision (8,0))) (.collision (0,1))) (.collision (9,15))) (.fork (.fork (.fork (.leaf (.arcFail (5,8))) (.collision (7,8))) (.collision (0,1))) (.collision (9,15)))) (.fork (.fork (.fork (.fork (.leaf (.arcFail (5,7))) (.collision (7,8))) (.collision (0,1))) (.collision (5,6))) (.fork (.fork (.skip (.leaf (.arcFail (5,7)))) (.collision (0,1))) (.collision (5,6)))))
  (.collision (9,15))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.localFail 3)) (.collision (2,3))) (.collision (0,1))) (.collision (2,3))) (.fork (.fork (.fork (.leaf (.arcFail (5,8))) (.collision (2,3))) (.collision (0,1))) (.collision (2,3)))) (.collision (2,3))) (.collision (9,15))) (.collision (0,1))))) (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (4,5))) (.collision (8,0))) (.collision (0,1))) (.collision (9,15))) (.collision (3,4))) (.collision (3,4))) (.collision (3,4))) (.collision (0,1))) (.collision (2,3))))) (.collision (0,1)))) (.collision (0,1))) (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork
  (.fork (.fork (.fork (.leaf (.arcFail (3,5))) (.collision (8,0))) (.collision (0,1))) (.collision (9,15))) (.fork (.fork (.fork (.leaf (.localFail 4)) (.collision (6,7))) (.collision (0,1))) (.collision (6,7))))) (.collision (5,6))) (.collision (0,1))) (.collision (1,2)))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1)))) (.collision (8,0))) (.collision (0,1))) (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.leaf (.arcFail (2,5))) (.collision (8,0))) (.collision (0,1))) (.collision (5,6)))) (.collision (3,4))) (.collision (3,4))) (.collision (0,1))) (.collision (3,4)))) (.collision (3,4))) (.collision
  (0,1)))) (.collision (0,1))) (.collision (3,4))) (.collision (0,1))))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))))
theorem reqs3_ok_69 : reqs3_69.all (threeReqValid C9NineThree.f69)=true := by decide +kernel
theorem tree3_ok_69 : checkThreeTree C9NineThree.f69 (C9NineThree.data C9NineThree.f69)
    reqs3_69 tree3_69 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f69)))
    (start (C9NineThree.data C9NineThree.f69))=true := by decide +kernel
#print axioms reqs3_ok_69
#print axioms tree3_ok_69
def reqs3_70 : List ThreeReq := []
def tree3_70 : ThreeRejectTree :=
  (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.localFail 3)) (.leaf (.arcFail (7,8)))) (.collision (0,9))) (.collision (9,15))) (.fork (.fork (.fork (.leaf (.arcFail (5,8))) (.collision (6,7))) (.collision (6,7))) (.collision (6,7)))) (.fork (.fork (.fork (.fork (.leaf (.arcFail (5,7))) (.collision (6,7))) (.collision (6,7))) (.collision (5,6))) (.collision (6,7)))) (.collision (9,15))) (.collision (0,9))) (.collision (2,3)))) (.collision
  (2,3))) (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,8))) (.collision (0,1))) (.collision (0,1))) (.collision (8,0))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,8))) (.collision (0,1))) (.collision (0,1))) (.collision (5,6))) (.collision (0,1)))) (.collision (9,15))) (.collision (0,1))) (.collision (1,2)))) (.collision (2,3)))) (.collision (1,2))) (.collision (0,9)))) (.collision (1,2)))) (.collision (2,3))) (.collision (0,9))) (.collision (3,4))) (.collision (2,3))) (.collision (0,1))))) (.collision (2,3))) (.collision (2,3))) (.collision (1,2))) (.collision (0,1)))) (.collision (8,0))) (.collision (1,2))) (.collision (0,9)))) (.collision (1,2)))) (.collision (0,1))) (.collision
  (0,1)))
theorem reqs3_ok_70 : reqs3_70.all (threeReqValid C9NineThree.f70)=true := by decide +kernel
theorem tree3_ok_70 : checkThreeTree C9NineThree.f70 (C9NineThree.data C9NineThree.f70)
    reqs3_70 tree3_70 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f70)))
    (start (C9NineThree.data C9NineThree.f70))=true := by decide +kernel
#print axioms reqs3_ok_70
#print axioms tree3_ok_70
def reqs3_71 : List ThreeReq := []
def tree3_71 : ThreeRejectTree :=
  (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.leaf (.localFail 3)) (.collision (7,16))) (.collision (0,9))) (.collision (6,7)))) (.skip (.fork (.fork (.fork (.leaf (.arcFail (5,7))) (.collision (6,7))) (.collision (6,7))) (.collision (5,6))))) (.fork (.skip (.fork (.fork (.fork (.leaf (.arcFail (5,6))) (.collision (6,7))) (.collision (5,6))) (.collision (5,6)))) (.collision (5,6)))) (.collision (0,9))) (.collision (2,3)))) (.collision (2,3)))
  (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.leaf (.arcFail (3,5))) (.collision (7,16))) (.collision (0,9))) (.collision (6,7)))) (.collision (1,2))) (.collision (5,6))) (.collision (0,9))) (.collision (1,2)))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1)))) (.collision (6,7))) (.collision (5,6)))) (.collision (2,3))) (.collision (0,1))) (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.leaf (.localFail 3))) (.collision (0,1)))
  (.collision (5,6)))) (.collision (6,7))) (.collision (5,6))) (.collision (0,1))) (.collision (1,2)))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1)))) (.collision (6,7))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))) (.collision (5,6))) (.collision (2,3))) (.collision (1,2)))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.skip (.skip (.skip (.fork (.skip (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.leaf (.arcFail (0,5))) (.collision (7,16)))
  (.collision (5,6))) (.collision (5,6)))) (.collision (1,2))) (.collision (3,4))) (.collision (3,4))) (.collision (1,2)))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1)))) (.collision (2,3))) (.collision (3,4)))) (.collision (2,3))) (.collision (0,1))) (.collision (1,2)))) (.collision (1,2)))) (.collision (1,2)))) (.collision (1,2))))))) (.collision (0,1)))) (.collision (0,1))))
theorem reqs3_ok_71 : reqs3_71.all (threeReqValid C9NineThree.f71)=true := by decide +kernel
theorem tree3_ok_71 : checkThreeTree C9NineThree.f71 (C9NineThree.data C9NineThree.f71)
    reqs3_71 tree3_71 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f71)))
    (start (C9NineThree.data C9NineThree.f71))=true := by decide +kernel
#print axioms reqs3_ok_71
#print axioms tree3_ok_71
def reqs3_72 : List ThreeReq := []
def tree3_72 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_72 : reqs3_72.all (threeReqValid C9NineThree.f72)=true := by decide +kernel
theorem tree3_ok_72 : checkThreeTree C9NineThree.f72 (C9NineThree.data C9NineThree.f72)
    reqs3_72 tree3_72 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f72)))
    (start (C9NineThree.data C9NineThree.f72))=true := by decide +kernel
#print axioms reqs3_ok_72
#print axioms tree3_ok_72
def reqs3_73 : List ThreeReq := []
def tree3_73 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_73 : reqs3_73.all (threeReqValid C9NineThree.f73)=true := by decide +kernel
theorem tree3_ok_73 : checkThreeTree C9NineThree.f73 (C9NineThree.data C9NineThree.f73)
    reqs3_73 tree3_73 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f73)))
    (start (C9NineThree.data C9NineThree.f73))=true := by decide +kernel
#print axioms reqs3_ok_73
#print axioms tree3_ok_73
def reqs3_74 : List ThreeReq := []
def tree3_74 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_74 : reqs3_74.all (threeReqValid C9NineThree.f74)=true := by decide +kernel
theorem tree3_ok_74 : checkThreeTree C9NineThree.f74 (C9NineThree.data C9NineThree.f74)
    reqs3_74 tree3_74 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f74)))
    (start (C9NineThree.data C9NineThree.f74))=true := by decide +kernel
#print axioms reqs3_ok_74
#print axioms tree3_ok_74
def reqs3_75 : List ThreeReq := []
def tree3_75 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_75 : reqs3_75.all (threeReqValid C9NineThree.f75)=true := by decide +kernel
theorem tree3_ok_75 : checkThreeTree C9NineThree.f75 (C9NineThree.data C9NineThree.f75)
    reqs3_75 tree3_75 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f75)))
    (start (C9NineThree.data C9NineThree.f75))=true := by decide +kernel
#print axioms reqs3_ok_75
#print axioms tree3_ok_75
def reqs3_76 : List ThreeReq := []
def tree3_76 : ThreeRejectTree :=
  (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.leaf (.localFail 3)) (.collision (6,7))) (.fork (.leaf (.arcFail (6,8))) (.collision (5,6)))) (.collision (6,7))) (.collision (8,0)))) (.skip (.fork (.fork (.fork (.fork (.leaf (.arcFail (5,6))) (.collision (6,7))) (.collision (3,4))) (.collision (3,4))) (.collision (3,4))))) (.collision (7,8))) (.collision (6,7))) (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.leaf
  (.arcFail (4,6))) (.collision (6,7))) (.collision (6,7))) (.collision (5,6))) (.collision (8,0)))) (.collision (2,3))) (.collision (6,7))) (.collision (5,6)))) (.collision (2,3))) (.collision (8,0))) (.collision (0,9)))) (.collision (0,9))) (.collision (2,11)))) (.collision (6,7))) (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.leaf (.arcFail (2,6))) (.collision (5,6)))) (.collision (3,4))) (.collision (3,4)))) (.collision (3,4))) (.collision (6,7))) (.collision (5,6))) (.collision (3,4))) (.collision (2,3))) (.collision (7,8))) (.collision (5,6)))) (.collision (3,4))) (.collision (2,11)))))) (.collision (2,3))) (.collision (2,3))) (.collision (0,1)))) (.collision (5,6)))
  (.collision (5,6))) (.collision (2,3)))) (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.leaf (.localFail 3)) (.collision (6,7))) (.collision (7,8))) (.collision (5,6))) (.collision (7,8)))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))))) (.collision (5,6))) (.collision (3,4))) (.collision (2,3))) (.collision (1,2))))))))))) (.collision (7,8))) (.collision (5,6)))) (.collision (2,3))) (.collision (1,2)))) (.collision (0,1))) (.collision (3,4)))
theorem reqs3_ok_76 : reqs3_76.all (threeReqValid C9NineThree.f76)=true := by decide +kernel
theorem tree3_ok_76 : checkThreeTree C9NineThree.f76 (C9NineThree.data C9NineThree.f76)
    reqs3_76 tree3_76 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f76)))
    (start (C9NineThree.data C9NineThree.f76))=true := by decide +kernel
#print axioms reqs3_ok_76
#print axioms tree3_ok_76
def threeShard3 : List C9NineThree.Frame := [C9NineThree.f66,C9NineThree.f67,C9NineThree.f68,C9NineThree.f69,C9NineThree.f70,C9NineThree.f71,C9NineThree.f72,C9NineThree.f73,C9NineThree.f74,C9NineThree.f75,C9NineThree.f76]
theorem certThreeShard3 (f : C9NineThree.Frame) (h : f∈threeShard3) :
    ∃ reqs c,reqs.all (threeReqValid f)=true ∧
      checkThreeTree f (C9NineThree.data f) reqs c
        (unorderedPairs (List.range (C9NineThree.P f))) (start (C9NineThree.data f))=true := by
  simp only [threeShard3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h
  · subst f; exact ⟨reqs3_66,tree3_66,reqs3_ok_66,tree3_ok_66⟩
  · subst f; exact ⟨reqs3_67,tree3_67,reqs3_ok_67,tree3_ok_67⟩
  · subst f; exact ⟨reqs3_68,tree3_68,reqs3_ok_68,tree3_ok_68⟩
  · subst f; exact ⟨reqs3_69,tree3_69,reqs3_ok_69,tree3_ok_69⟩
  · subst f; exact ⟨reqs3_70,tree3_70,reqs3_ok_70,tree3_ok_70⟩
  · subst f; exact ⟨reqs3_71,tree3_71,reqs3_ok_71,tree3_ok_71⟩
  · subst f; exact ⟨reqs3_72,tree3_72,reqs3_ok_72,tree3_ok_72⟩
  · subst f; exact ⟨reqs3_73,tree3_73,reqs3_ok_73,tree3_ok_73⟩
  · subst f; exact ⟨reqs3_74,tree3_74,reqs3_ok_74,tree3_ok_74⟩
  · subst f; exact ⟨reqs3_75,tree3_75,reqs3_ok_75,tree3_ok_75⟩
  · subst f; exact ⟨reqs3_76,tree3_76,reqs3_ok_76,tree3_ok_76⟩
#print axioms certThreeShard3
end C9Collision
