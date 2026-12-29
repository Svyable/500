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
def reqs3_359 : List ThreeReq := [((3,12),(7,16)),((9,13),(11,15))]
def tree3_359 : ThreeRejectTree :=
  (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (7,16))))) (.collision (6,7))) (.collision (4,5)))) (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (0,1))))))))) (.collision (0,9))) (.collision (2,3))) (.collision (6,7)))) (.collision (5,6))) (.collision (2,3))) (.collision (1,2))) (.collision (0,9)))) (.collision (2,3)))
theorem reqs3_ok_359 : reqs3_359.all (threeReqValid C9NineThree.f359)=true := by decide +kernel
theorem tree3_ok_359 : checkThreeTree C9NineThree.f359 (C9NineThree.data C9NineThree.f359)
    reqs3_359 tree3_359 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f359)))
    (start (C9NineThree.data C9NineThree.f359))=true := by decide +kernel
#print axioms reqs3_ok_359
#print axioms tree3_ok_359
def reqs3_360 : List ThreeReq := [((3,12),(7,16)),((9,13),(11,15))]
def tree3_360 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.leaf (.arcFail (5,8))) (.collision (6,7))) (.skip (.leaf (.arcFail (5,8))))) (.collision (4,5)))) (.collision (2,3))) (.collision (3,4))) (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.skip (.skip (.leaf (.localFail 5)))) (.collision (1,2)))) (.collision (2,3))) (.collision (3,4)))) (.collision (0,1)))) (.skip (.fork (.fork (.skip (.fork (.fork
  (.demand ((3,12),(7,16))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2))) (.collision (0,1))))) (.collision (0,9)))) (.collision (9,13))) (.collision (3,4))) (.collision (9,13))) (.collision (20,17))) (.collision (4,13))) (.collision (3,4)))) (.collision (0,1)))) (.skip (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (7,8))) (.collision (4,13))) (.collision (3,4))) (.collision (8,0)))) (.collision (6,7))) (.collision (3,4)))) (.collision (0,1))))) (.collision (11,15))) (.collision (3,4)))) (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))
  (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))))))))) (.collision (3,4)))))) (.skip (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (5,6))) (.collision (0,1))) (.collision (3,4))) (.collision (0,1))) (.collision (5,6))) (.collision (3,4))) (.collision (3,4)))) (.collision (0,1)))) (.collision (6,7))) (.collision (2,3))) (.collision (1,2)))) (.collision (0,1))) (.collision (0,1))))))) (.collision (2,3))) (.collision (1,2))) (.collision (0,9))) (.collision (2,3))) (.collision (2,3)))
theorem reqs3_ok_360 : reqs3_360.all (threeReqValid C9NineThree.f360)=true := by decide +kernel
theorem tree3_ok_360 : checkThreeTree C9NineThree.f360 (C9NineThree.data C9NineThree.f360)
    reqs3_360 tree3_360 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f360)))
    (start (C9NineThree.data C9NineThree.f360))=true := by decide +kernel
#print axioms reqs3_ok_360
#print axioms tree3_ok_360
def reqs3_361 : List ThreeReq := [((3,12),(7,16)),((9,13),(11,15))]
def tree3_361 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.demand ((9,13),(11,15))) (.fork (.fork (.leaf (.arcFail (5,8))) (.collision (5,6))) (.collision (3,4))))) (.fork (.demand ((3,12),(7,16))) (.collision (11,15)))) (.fork (.fork (.demand ((3,12),(7,16))) (.collision (3,4))) (.collision (2,3)))) (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.demand ((9,13),(11,15))) (.collision (5,6)))) (.fork (.demand ((3,12),(7,16))) (.collision (1,2)))) (.fork (.fork (.demand ((3,12),(7,16))) (.collision
  (2,3))) (.collision (2,3))))) (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.demand ((9,13),(11,15))) (.collision (1,2)))) (.collision (1,2))) (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (1,2)))) (.collision (1,2)))) (.fork (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.demand ((9,13),(11,15))) (.collision (4,5)))) (.fork (.demand ((3,12),(7,16))) (.collision (2,3)))) (.collision (2,3))) (.collision (1,10))) (.collision (1,2)))) (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.demand
  ((9,13),(11,15))) (.skip (.skip (.leaf (.localFail 5)))))) (.fork (.demand ((3,12),(7,16))) (.collision (6,7)))) (.fork (.fork (.demand ((3,12),(7,16))) (.collision (3,4))) (.collision (2,3)))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.demand ((9,13),(11,15))) (.collision (1,2)))) (.collision (1,2))) (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (1,2)))) (.collision (0,1)))) (.fork (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.demand ((9,13),(11,15))) (.collision (0,1)))) (.fork (.demand ((3,12),(7,16))) (.collision (2,3)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.collision (1,2))) (.collision (1,2))) (.collision
  (1,2))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.skip (.fork (.fork (.leaf (.arcFail (5,8))) (.collision (5,6))) (.skip (.leaf (.arcFail (5,8))))))) (.collision (11,15))) (.fork (.fork (.demand ((3,12),(7,16))) (.collision (3,4))) (.collision (2,3)))) (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.collision (1,2))) (.collision (1,2))) (.fork (.fork (.demand ((3,12),(7,16))) (.collision (1,2))) (.collision (1,2))))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.skip (.fork (.fork (.leaf (.arcFail (4,6))) (.collision (5,6))) (.collision (0,1))))) (.collision (1,2))) (.collision (0,1))) (.collision
  (0,1))) (.collision (0,1)))) (.collision (1,2))) (.collision (6,7))))) (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.demand ((9,13),(11,15))) (.fork (.fork (.leaf (.arcFail (3,5))) (.collision (2,3))) (.collision (2,3))))) (.skip (.demand ((3,12),(7,16)))))) (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (1,2))) (.collision (1,2))))) (.collision (1,2))) (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.demand ((9,13),(11,15))) (.collision (0,1)))) (.collision (1,2)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.demand ((3,12),(7,16)))) (.collision (3,4)))) (.collision (0,1))) (.collision (1,2)))
  (.collision (0,1))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((3,12),(7,16))) (.skip (.fork (.skip (.leaf .capacityFail)) (.collision (2,3))))))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))))) (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.demand ((9,13),(11,15))) (.fork (.fork (.leaf (.arcFail (3,4))) (.collision (4,5))) (.collision (3,4))))) (.collision (1,2))) (.fork (.fork (.demand ((3,12),(7,16))) (.collision (3,4))) (.collision (1,2)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (6,7))) (.collision (5,6)))
  (.collision (4,5))))) (.collision (0,1))) (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (6,7)))) (.skip (.fork (.demand ((9,13),(11,15))) (.collision (2,3))))) (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (2,3)))) (.collision (2,3)))) (.collision (6,7))) (.collision (6,7))) (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (4,5)))) (.collision (2,3))) (.collision (2,3))) (.collision (0,1))) (.collision (1,2)))) (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (2,3)))) (.collision (1,2))) (.collision (1,2)))) (.collision
  (1,2))) (.collision (1,2)))) (.collision (6,7))) (.collision (6,7)))) (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (6,7)))) (.collision (2,3)))) (.collision (1,2))) (.collision (1,2))) (.fork (.fork (.skip (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (0,1)))) (.collision (1,2)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (6,7))))) (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (6,7)))) (.collision (1,2))) (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (2,3)))) (.collision (1,2)))) (.collision (0,1))) (.collision (0,1)))) (.collision
  (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))))) (.collision (5,6))) (.collision (4,5))))) (.collision (0,1)))) (.collision (6,15))) (.collision (3,4)))) (.collision (1,2))) (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.demand ((9,13),(11,15))) (.fork (.fork (.leaf (.arcFail (1,3))) (.collision (2,3))) (.collision (2,3))))) (.fork (.demand ((3,12),(7,16))) (.collision (2,3)))) (.collision (3,4))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision
  (0,1))) (.collision (0,1))))))))))))))) (.skip (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.skip (.skip (.fork (.leaf (.arcFail (5,8))) (.collision (2,3)))))) (.collision (2,3))) (.collision (2,3))) (.collision (5,6))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.collision (3,4))) (.collision (2,3))) (.collision (2,3))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2)))) (.collision (5,6)))) (.collision (3,4))) (.collision
  (0,1))) (.collision (5,6))) (.collision (4,5))) (.collision (3,4))))) (.collision (0,1))) (.collision (6,7))) (.collision (2,3))) (.collision (2,3)))) (.collision (0,1))) (.collision (0,1))))))) (.collision (2,3))) (.collision (1,2))) (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.leaf (.arcFail (5,8))) (.collision (5,6))) (.collision (3,4))) (.collision (5,6)))) (.collision (1,2))) (.collision (3,4))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))))) (.collision
  (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.collision (6,7))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))))))))) (.collision (1,2))) (.collision (1,2)))
theorem reqs3_ok_361 : reqs3_361.all (threeReqValid C9NineThree.f361)=true := by decide +kernel
theorem tree3_ok_361 : checkThreeTree C9NineThree.f361 (C9NineThree.data C9NineThree.f361)
    reqs3_361 tree3_361 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f361)))
    (start (C9NineThree.data C9NineThree.f361))=true := by decide +kernel
#print axioms reqs3_ok_361
#print axioms tree3_ok_361
def reqs3_362 : List ThreeReq := [((3,12),(7,16)),((9,13),(11,15))]
def tree3_362 : ThreeRejectTree :=
  (.collision (6,15))
theorem reqs3_ok_362 : reqs3_362.all (threeReqValid C9NineThree.f362)=true := by decide +kernel
theorem tree3_ok_362 : checkThreeTree C9NineThree.f362 (C9NineThree.data C9NineThree.f362)
    reqs3_362 tree3_362 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f362)))
    (start (C9NineThree.data C9NineThree.f362))=true := by decide +kernel
#print axioms reqs3_ok_362
#print axioms tree3_ok_362
def reqs3_363 : List ThreeReq := [((9,13),(11,15))]
def tree3_363 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.fork (.demand ((9,13),(11,15))) (.collision (2,3)))) (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.fork (.demand ((9,13),(11,15))) (.collision (2,3))))) (.collision (1,2)))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.fork (.demand ((9,13),(11,15))) (.collision (2,3)))) (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.collision (0,1)))) (.collision
  (1,2)))) (.collision (2,3)))) (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.leaf (.localFail 5)) (.collision (6,15))) (.fork (.leaf (.arcFail (6,8))) (.collision (5,6)))) (.collision (1,2))) (.fork (.fork (.fork (.leaf (.arcFail (5,8))) (.collision (6,7))) (.collision (4,5))) (.collision (1,2))))) (.skip (.fork (.fork (.fork (.fork (.leaf (.arcFail (5,6))) (.collision (6,15))) (.collision (3,4))) (.collision (1,2))) (.collision (3,4))))) (.fork (.skip (.fork (.fork (.skip (.fork (.leaf (.arcFail (4,8))) (.collision (1,2)))) (.collision (1,2))) (.fork (.skip (.skip (.leaf .capacityFail))) (.collision (1,2))))) (.skip (.fork (.fork (.skip (.fork
  (.leaf (.arcFail (4,8))) (.collision (1,2)))) (.collision (1,2))) (.collision (3,4)))))) (.collision (1,2)))) (.collision (1,2))) (.fork (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.leaf (.arcFail (3,8)))) (.collision (6,7))) (.collision (1,2))))) (.skip (.skip (.fork (.fork (.skip (.leaf (.arcFail (3,8)))) (.collision (3,4))) (.collision (1,2)))))) (.collision (0,1))) (.collision (0,1)))) (.collision (1,2))))) (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (2,3)))) (.skip (.fork (.demand ((9,13),(11,15))) (.collision (2,3))))) (.collision (1,2)))) (.collision (1,2))) (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (2,3))))
  (.collision (0,1))) (.collision (1,2)))) (.collision (0,1)))) (.collision (1,2))))) (.collision (1,2)))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (1,2))) (.collision (2,3)))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (1,2))) (.collision (2,3)))) (.collision (2,3)))) (.collision (1,2))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2)))))
theorem reqs3_ok_363 : reqs3_363.all (threeReqValid C9NineThree.f363)=true := by decide +kernel
theorem tree3_ok_363 : checkThreeTree C9NineThree.f363 (C9NineThree.data C9NineThree.f363)
    reqs3_363 tree3_363 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f363)))
    (start (C9NineThree.data C9NineThree.f363))=true := by decide +kernel
#print axioms reqs3_ok_363
#print axioms tree3_ok_363
def reqs3_364 : List ThreeReq := [((3,12),(8,17)),((9,13),(11,15))]
def tree3_364 : ThreeRejectTree :=
  (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.skip (.fork (.fork (.demand ((3,12),(8,17))) (.collision (2,3))) (.collision (0,1))))) (.collision (6,15))) (.skip (.skip (.skip (.fork (.fork (.demand ((3,12),(8,17))) (.collision (2,3))) (.collision (0,1)))))))) (.collision (1,2))) (.collision (8,0))) (.collision (2,3))) (.collision (8,17)))) (.collision (8,17))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1)))) (.collision (1,2)))
theorem reqs3_ok_364 : reqs3_364.all (threeReqValid C9NineThree.f364)=true := by decide +kernel
theorem tree3_ok_364 : checkThreeTree C9NineThree.f364 (C9NineThree.data C9NineThree.f364)
    reqs3_364 tree3_364 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f364)))
    (start (C9NineThree.data C9NineThree.f364))=true := by decide +kernel
#print axioms reqs3_ok_364
#print axioms tree3_ok_364
def reqs3_365 : List ThreeReq := [((3,12),(8,17)),((9,13),(11,15))]
def tree3_365 : ThreeRejectTree :=
  (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(8,17))) (.collision (3,4)))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3)))) (.collision (2,3)))) (.collision (1,2))) (.collision (2,3))) (.collision (2,3))))
theorem reqs3_ok_365 : reqs3_365.all (threeReqValid C9NineThree.f365)=true := by decide +kernel
theorem tree3_ok_365 : checkThreeTree C9NineThree.f365 (C9NineThree.data C9NineThree.f365)
    reqs3_365 tree3_365 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f365)))
    (start (C9NineThree.data C9NineThree.f365))=true := by decide +kernel
#print axioms reqs3_ok_365
#print axioms tree3_ok_365
def threeShard23 : List C9NineThree.Frame := [C9NineThree.f359,C9NineThree.f360,C9NineThree.f361,C9NineThree.f362,C9NineThree.f363,C9NineThree.f364,C9NineThree.f365]
theorem certThreeShard23 (f : C9NineThree.Frame) (h : f∈threeShard23) :
    ∃ reqs c,reqs.all (threeReqValid f)=true ∧
      checkThreeTree f (C9NineThree.data f) reqs c
        (unorderedPairs (List.range (C9NineThree.P f))) (start (C9NineThree.data f))=true := by
  simp only [threeShard23,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h
  · subst f; exact ⟨reqs3_359,tree3_359,reqs3_ok_359,tree3_ok_359⟩
  · subst f; exact ⟨reqs3_360,tree3_360,reqs3_ok_360,tree3_ok_360⟩
  · subst f; exact ⟨reqs3_361,tree3_361,reqs3_ok_361,tree3_ok_361⟩
  · subst f; exact ⟨reqs3_362,tree3_362,reqs3_ok_362,tree3_ok_362⟩
  · subst f; exact ⟨reqs3_363,tree3_363,reqs3_ok_363,tree3_ok_363⟩
  · subst f; exact ⟨reqs3_364,tree3_364,reqs3_ok_364,tree3_ok_364⟩
  · subst f; exact ⟨reqs3_365,tree3_365,reqs3_ok_365,tree3_ok_365⟩
#print axioms certThreeShard23
end C9Collision
