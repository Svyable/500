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
def reqs3_0 : List ThreeReq := [((1,10),(6,15)),((3,12),(7,16)),((7,16),(10,13))]
def tree3_0 : ThreeRejectTree :=
  (.collision (2,3))
theorem reqs3_ok_0 : reqs3_0.all (threeReqValid C9NineThree.f0)=true := by decide +kernel
theorem tree3_ok_0 : checkThreeTree C9NineThree.f0 (C9NineThree.data C9NineThree.f0)
    reqs3_0 tree3_0 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f0)))
    (start (C9NineThree.data C9NineThree.f0))=true := by decide +kernel
#print axioms reqs3_ok_0
#print axioms tree3_ok_0
def reqs3_1 : List ThreeReq := [((3,12),(7,16))]
def tree3_1 : ThreeRejectTree :=
  (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.localFail 3)) (.collision (8,0))) (.collision (0,1))) (.collision (5,6))) (.collision (0,1))) (.collision (4,5))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (3,4))) (.collision (0,1))))
  (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))
theorem reqs3_ok_1 : reqs3_1.all (threeReqValid C9NineThree.f1)=true := by decide +kernel
theorem tree3_ok_1 : checkThreeTree C9NineThree.f1 (C9NineThree.data C9NineThree.f1)
    reqs3_1 tree3_1 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f1)))
    (start (C9NineThree.data C9NineThree.f1))=true := by decide +kernel
#print axioms reqs3_ok_1
#print axioms tree3_ok_1
def reqs3_2 : List ThreeReq := [((3,12),(7,16))]
def tree3_2 : ThreeRejectTree :=
  (.collision (0,1))
theorem reqs3_ok_2 : reqs3_2.all (threeReqValid C9NineThree.f2)=true := by decide +kernel
theorem tree3_ok_2 : checkThreeTree C9NineThree.f2 (C9NineThree.data C9NineThree.f2)
    reqs3_2 tree3_2 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f2)))
    (start (C9NineThree.data C9NineThree.f2))=true := by decide +kernel
#print axioms reqs3_ok_2
#print axioms tree3_ok_2
def reqs3_3 : List ThreeReq := [((3,12),(7,16))]
def tree3_3 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (2,3)))) (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (0,1))))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (1,2))) (.collision (1,2)))) (.collision (0,1))))) (.collision (0,9))) (.collision (1,2)))) (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (2,3)))) (.collision (8,0))) (.collision (7,8)))) (.collision
  (4,5))) (.collision (1,2))))) (.collision (3,4))) (.collision (3,4))) (.collision (2,3))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (1,2)))) (.collision (0,1))) (.collision (1,2)))) (.collision (0,1))) (.collision (0,1)))) (.collision (7,8))) (.collision (3,4))) (.collision (3,4))) (.collision (2,3))) (.collision (0,1))))) (.collision (1,2))) (.collision (2,3))) (.collision (1,2))) (.collision (0,1)))))) (.collision (1,2))) (.collision (2,3))) (.collision (1,2))) (.collision (0,1)))))
theorem reqs3_ok_3 : reqs3_3.all (threeReqValid C9NineThree.f3)=true := by decide +kernel
theorem tree3_ok_3 : checkThreeTree C9NineThree.f3 (C9NineThree.data C9NineThree.f3)
    reqs3_3 tree3_3 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f3)))
    (start (C9NineThree.data C9NineThree.f3))=true := by decide +kernel
#print axioms reqs3_ok_3
#print axioms tree3_ok_3
def reqs3_4 : List ThreeReq := [((3,12),(7,16))]
def tree3_4 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_4 : reqs3_4.all (threeReqValid C9NineThree.f4)=true := by decide +kernel
theorem tree3_ok_4 : checkThreeTree C9NineThree.f4 (C9NineThree.data C9NineThree.f4)
    reqs3_4 tree3_4 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f4)))
    (start (C9NineThree.data C9NineThree.f4))=true := by decide +kernel
#print axioms reqs3_ok_4
#print axioms tree3_ok_4
def reqs3_5 : List ThreeReq := [((2,11),(7,16))]
def tree3_5 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_5 : reqs3_5.all (threeReqValid C9NineThree.f5)=true := by decide +kernel
theorem tree3_ok_5 : checkThreeTree C9NineThree.f5 (C9NineThree.data C9NineThree.f5)
    reqs3_5 tree3_5 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f5)))
    (start (C9NineThree.data C9NineThree.f5))=true := by decide +kernel
#print axioms reqs3_ok_5
#print axioms tree3_ok_5
def reqs3_6 : List ThreeReq := [((3,12),(7,16))]
def tree3_6 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (8,0))) (.collision (0,1)))) (.collision (3,12))) (.collision (0,1)))) (.collision (0,1))) (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (8,0))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))) (.collision (7,8))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision
  (0,1))))) (.collision (0,1))) (.collision (0,1))) (.skip (.skip (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (0,1)))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (7,8))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))))))) (.collision (0,1))) (.collision (0,1)))))
theorem reqs3_ok_6 : reqs3_6.all (threeReqValid C9NineThree.f6)=true := by decide +kernel
theorem tree3_ok_6 : checkThreeTree C9NineThree.f6 (C9NineThree.data C9NineThree.f6)
    reqs3_6 tree3_6 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f6)))
    (start (C9NineThree.data C9NineThree.f6))=true := by decide +kernel
#print axioms reqs3_ok_6
#print axioms tree3_ok_6
def reqs3_7 : List ThreeReq := [((3,12),(7,16))]
def tree3_7 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_7 : reqs3_7.all (threeReqValid C9NineThree.f7)=true := by decide +kernel
theorem tree3_ok_7 : checkThreeTree C9NineThree.f7 (C9NineThree.data C9NineThree.f7)
    reqs3_7 tree3_7 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f7)))
    (start (C9NineThree.data C9NineThree.f7))=true := by decide +kernel
#print axioms reqs3_ok_7
#print axioms tree3_ok_7
def reqs3_8 : List ThreeReq := []
def tree3_8 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_8 : reqs3_8.all (threeReqValid C9NineThree.f8)=true := by decide +kernel
theorem tree3_ok_8 : checkThreeTree C9NineThree.f8 (C9NineThree.data C9NineThree.f8)
    reqs3_8 tree3_8 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f8)))
    (start (C9NineThree.data C9NineThree.f8))=true := by decide +kernel
#print axioms reqs3_ok_8
#print axioms tree3_ok_8
def reqs3_9 : List ThreeReq := [((3,12),(7,16))]
def tree3_9 : ThreeRejectTree :=
  (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (3,4)))) (.skip (.skip (.demand ((3,12),(7,16))))))) (.collision (7,8))) (.collision (5,6))) (.collision (4,5))) (.collision (2,3)))) (.collision (0,1)))))
theorem reqs3_ok_9 : reqs3_9.all (threeReqValid C9NineThree.f9)=true := by decide +kernel
theorem tree3_ok_9 : checkThreeTree C9NineThree.f9 (C9NineThree.data C9NineThree.f9)
    reqs3_9 tree3_9 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f9)))
    (start (C9NineThree.data C9NineThree.f9))=true := by decide +kernel
#print axioms reqs3_ok_9
#print axioms tree3_ok_9
def reqs3_10 : List ThreeReq := [((3,12),(7,16))]
def tree3_10 : ThreeRejectTree :=
  (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.localFail 2)) (.collision (8,0))) (.fork (.leaf (.arcFail (7,9))) (.collision (7,8)))) (.fork (.skip (.leaf (.localFail 2))) (.collision (6,7)))) (.collision (0,9))) (.collision (0,9))) (.collision (0,9)))) (.skip (.fork (.skip (.fork (.skip (.fork (.skip (.leaf (.arcFail
  (5,8)))) (.skip (.leaf (.arcFail (5,8)))))) (.collision (0,9)))) (.collision (0,9))))) (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (5,7))) (.collision (8,0))) (.fork (.leaf (.arcFail (7,9))) (.collision (6,7)))) (.collision (5,6))) (.collision (0,9))) (.collision (5,6))) (.collision (4,5)))) (.collision (3,12)))) (.collision (5,14))) (.collision (8,0)))) (.fork (.demand ((3,12),(7,16))) (.collision (0,9))))) (.collision (3,12))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,9))) (.collision (7,8))) (.skip (.leaf (.arcFail (3,9))))) (.fork (.skip (.leaf (.arcFail (3,9))))
  (.collision (6,7)))) (.collision (8,0))) (.collision (0,9))) (.collision (0,9)))) (.skip (.fork (.skip (.fork (.skip (.fork (.skip (.leaf (.arcFail (3,9)))) (.skip (.leaf (.arcFail (3,9)))))) (.collision (8,0)))) (.collision (0,9))))) (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,9))) (.collision (7,8))) (.skip (.leaf (.arcFail (3,9))))) (.collision (5,6))) (.collision (8,0))) (.collision (5,6))) (.collision (4,5)))) (.collision (3,12)))) (.collision (5,14))) (.collision (8,0)))) (.fork (.demand ((3,12),(7,16))) (.collision (0,9))))) (.collision (3,12))))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork
  (.fork (.fork (.fork (.leaf (.arcFail (3,7))) (.collision (8,0))) (.fork (.leaf (.arcFail (7,9))) (.collision (6,7)))) (.skip (.skip (.leaf (.arcFail (3,7)))))) (.collision (0,9))) (.collision (0,9))) (.collision (0,9)))) (.skip (.fork (.skip (.fork (.skip (.fork (.skip (.leaf (.arcFail (3,7)))) (.skip (.leaf (.arcFail (5,8)))))) (.collision (0,9)))) (.collision (4,5))))) (.fork (.skip (.skip (.fork (.fork (.skip (.skip (.fork (.leaf (.arcFail (3,7))) (.collision (8,0))))) (.collision (0,9))) (.collision (4,5))))) (.collision (3,4)))) (.collision (5,14))) (.collision (8,0)))) (.collision (3,12)))) (.collision (3,12))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork
  (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.leaf (.arcFail (3,9))) (.collision (7,8)))) (.collision (6,7))) (.collision (0,1))) (.collision (0,9))) (.collision (0,1)))) (.skip (.fork (.skip (.fork (.skip (.skip (.skip (.leaf (.arcFail (3,9)))))) (.collision (0,1)))) (.collision (0,1))))) (.fork (.skip (.skip (.fork (.fork (.skip (.skip (.fork (.leaf (.arcFail (3,9))) (.collision (7,8))))) (.collision (0,1))) (.collision (4,5))))) (.collision (3,4)))) (.collision (5,14))) (.collision (0,1)))) (.collision (0,1)))) (.collision (3,12)))))) (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (0,9)))) (.collision (3,12))) (.collision (0,9)))) (.collision (9,14))))
  (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,5))) (.collision (8,0))) (.fork (.leaf (.arcFail (3,5))) (.collision (7,8)))) (.fork (.skip (.leaf (.arcFail (3,5)))) (.collision (6,7)))) (.collision (0,9))) (.collision (0,9))) (.collision (0,9)))) (.collision (2,3))) (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,5))) (.collision (8,0))) (.fork (.leaf (.arcFail (3,5))) (.collision (5,6)))) (.collision (5,6))) (.collision (0,9))) (.collision (4,5))) (.collision (4,5)))))) (.collision (4,5))) (.collision (8,0)))) (.fork (.demand
  ((3,12),(7,16))) (.collision (0,9))))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,5))) (.collision (7,8))) (.skip (.leaf (.arcFail (3,5))))) (.fork (.skip (.leaf (.arcFail (3,5)))) (.collision (6,7)))) (.collision (8,0))) (.collision (0,9))) (.collision (0,9)))) (.collision (2,3))) (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.leaf (.arcFail (3,9))) (.collision (2,3)))) (.collision (3,4))) (.collision (4,5))) (.collision (3,4))) (.collision (3,4)))))) (.collision (3,4))) (.collision (2,3)))) (.fork (.demand ((3,12),(7,16))) (.collision (0,9))))) (.collision (2,3))))) (.skip (.skip
  (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,5))) (.collision (8,0))) (.fork (.leaf (.arcFail (3,5))) (.collision (6,7)))) (.collision (2,3))) (.collision (0,9))) (.collision (0,9))) (.collision (4,5)))) (.collision (2,3)))) (.collision (2,3))) (.collision (8,0)))) (.collision (1,2)))) (.collision (2,3)))))) (.collision (9,14)))) (.collision (3,12))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (0,1)))) (.collision (3,12))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.fork (.fork (.skip (.fork (.fork (.skip
  (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (0,1)))) (.collision (2,3))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.fork (.demand ((3,12),(7,16))) (.collision (0,1))))) (.collision (3,12))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (0,1)))) (.collision (3,12))))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (0,1)))) (.collision (3,12))) (.collision (0,1))))) (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision
  (0,1)))) (.collision (3,12))) (.collision (0,1)))) (.collision (0,1)))) (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.fork (.demand ((3,12),(7,16))) (.collision (0,1))))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (0,1)))) (.collision (2,3))))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (0,1)))) (.collision (1,2)))))) (.collision (9,14)))) (.collision (3,12))) (.collision (0,1))))) (.collision (0,9))) (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork
  (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (2,5))) (.collision (8,0))) (.fork (.leaf (.arcFail (2,5))) (.collision (7,8)))) (.fork (.skip (.leaf (.arcFail (2,5)))) (.collision (5,6)))) (.collision (0,9))) (.collision (0,9))) (.collision (0,9)))) (.collision (3,12)))) (.collision (4,5))) (.collision (8,0)))) (.fork (.demand ((3,12),(7,16))) (.collision (0,9))))) (.collision (3,4))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (2,5))) (.collision (7,8))) (.skip (.leaf (.arcFail (2,5))))) (.fork (.skip (.leaf (.arcFail (2,5)))) (.collision (5,6)))) (.collision (8,0))) (.collision
  (0,9))) (.collision (0,9)))) (.collision (3,12)))) (.collision (4,5))) (.collision (2,3)))) (.fork (.demand ((3,12),(7,16))) (.collision (0,9))))) (.collision (3,4))))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (2,5))) (.collision (8,0))) (.fork (.leaf (.arcFail (2,5))) (.collision (6,7)))) (.skip (.skip (.leaf (.arcFail (2,5)))))) (.collision (0,9))) (.collision (0,9))) (.collision (5,6)))) (.collision (3,12)))) (.collision (4,5))) (.collision (8,0)))) (.collision (1,2)))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork (.skip (.fork (.fork
  (.fork (.fork (.skip (.fork (.leaf (.arcFail (2,5))) (.collision (7,8)))) (.collision (1,2))) (.collision (0,1))) (.collision (0,9))) (.collision (0,1)))) (.collision (3,12)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1)))))) (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (0,9)))) (.collision (2,3))) (.collision (0,9)))) (.collision (9,14)))) (.fork (.fork (.skip (.fork (.skip (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (1,2))))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2)))) (.collision (3,12))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16)))
  (.collision (8,0))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.fork (.demand ((3,12),(7,16))) (.collision (0,1))))) (.collision (3,4))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))) (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (0,1)))) (.collision
  (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (1,2))) (.collision (3,12)))))) (.collision (0,9)))) (.collision (0,9))) (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (2,3))) (.collision (8,0))) (.collision (0,1))) (.fork (.skip (.leaf (.arcFail (2,3)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,9))) (.collision (0,1)))) (.skip (.fork (.skip (.fork (.skip (.fork (.skip (.leaf (.arcFail (2,3)))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))))) (.fork (.skip
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (2,3))) (.collision (8,0))) (.collision (0,1))) (.collision (5,6))) (.collision (0,1))) (.collision (5,6))) (.collision (0,1)))) (.collision (3,12)))) (.collision (5,14))) (.collision (0,1)))) (.collision (0,1)))) (.collision (3,12))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))))) (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (7,8))) (.fork (.demand ((3,12),(7,16))) (.collision (7,8))))) (.collision (3,12))) (.fork (.skip
  (.fork (.fork (.demand ((3,12),(7,16))) (.collision (7,8))) (.fork (.demand ((3,12),(7,16))) (.collision (7,8))))) (.collision (3,12))))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (7,8))) (.collision (3,12)))) (.collision (3,12))) (.collision (7,8))))) (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (7,8))) (.collision (0,9)))) (.collision (3,12))) (.collision (8,0)))) (.collision (9,14)))) (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (3,4))) (.fork (.demand ((3,12),(7,16))) (.collision (2,3))))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (3,4))) (.fork (.demand ((3,12),(7,16))) (.collision (2,3)))))
  (.collision (2,3))))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (1,2)))) (.collision (2,3)))))) (.collision (4,5)))) (.collision (3,12))) (.collision (8,0))) (.collision (7,8)))) (.collision (0,9))) (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (7,8))) (.fork (.demand ((3,12),(7,16))) (.collision (3,4))))) (.collision (3,4))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (7,8))) (.fork (.demand ((3,12),(7,16))) (.collision (3,4))))) (.collision (3,4))))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (7,8))) (.collision (1,2)))) (.collision (2,3)))
  (.collision (7,8))))) (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (3,4))) (.collision (0,9)))) (.collision (2,3))) (.collision (8,0)))) (.collision (5,6)))) (.fork (.fork (.skip (.fork (.skip (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (1,2))))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2)))) (.collision (3,12))) (.collision (8,0))))) (.collision (4,5)))) (.collision (0,9))) (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (7,8))) (.collision (0,1)))) (.collision (3,12))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision
  (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1)))))) (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.leaf (.localFail 2)) (.collision (7,8)))) (.collision (5,6))) (.collision (8,0))) (.collision (5,6))) (.collision (4,5)))) (.skip (.fork (.skip (.fork (.skip (.skip (.skip (.leaf (.arcFail (5,8)))))) (.collision (4,5)))) (.collision (3,4)))))) (.collision (4,5))) (.collision (7,8)))) (.collision (0,9)))) (.collision (3,12))) (.fork (.skip
  (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.leaf (.arcFail (3,9))) (.collision (7,8)))) (.collision (5,6))) (.collision (0,1))) (.collision (5,6))) (.collision (0,1)))) (.skip (.fork (.skip (.fork (.skip (.skip (.skip (.leaf (.arcFail (3,9)))))) (.collision (0,1)))) (.collision (0,1)))))) (.collision (4,5))) (.collision (0,1)))) (.collision (0,1)))) (.collision (3,12))))) (.skip (.skip (.fork (.skip (.skip (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork (.skip (.skip (.fork (.fork (.skip (.skip (.fork (.leaf (.localFail 2)) (.collision (7,8))))) (.collision (0,1))) (.collision (4,5))))) (.collision (3,4))))
  (.collision (4,5))) (.collision (0,1)))))) (.collision (3,4)))))) (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (0,1)))) (.collision (3,4))) (.collision (0,1)))) (.collision (0,1)))) (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.leaf (.arcFail (3,5))) (.collision (7,8)))) (.collision (5,6))) (.collision (8,0))) (.collision (4,5))) (.collision (4,5)))) (.collision (2,3)))) (.collision (3,4))) (.collision (7,8)))) (.collision (3,4)))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork (.skip
  (.fork (.fork (.fork (.fork (.skip (.fork (.leaf (.arcFail (3,5))) (.collision (7,8)))) (.collision (3,4))) (.collision (0,1))) (.collision (3,4))) (.collision (0,1)))) (.collision (2,3)))) (.collision (3,4))) (.collision (0,1)))) (.collision (0,1)))) (.collision (2,3)))))) (.collision (3,4)))) (.collision (3,12))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (0,1)))) (.collision (3,12))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (0,1)))) (.collision (2,3))) (.collision (0,1))))) (.collision (0,1))))
  (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.leaf (.arcFail (2,5))) (.collision (7,8)))) (.collision (5,6))) (.collision (5,6))) (.collision (4,5))) (.collision (4,5)))) (.collision (3,4)))) (.collision (4,5))) (.collision (7,8)))) (.collision (3,4)))) (.collision (3,4))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.leaf (.arcFail (2,5))) (.collision (7,8)))) (.collision (5,6)))
  (.collision (0,1))) (.collision (4,5))) (.collision (0,1)))) (.collision (3,4)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))))) (.collision (6,15))) (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.fork (.skip (.skip (.fork (.skip (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (0,1))))) (.collision (0,1))))) (.collision (0,1)))) (.collision (3,12))) (.collision (0,1))) (.collision (5,6)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))))) (.collision (0,9)))) (.collision (0,9))) (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork
  (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.localFail 2)) (.collision (7,8))) (.fork (.leaf (.arcFail (7,9))) (.collision (7,8)))) (.fork (.skip (.leaf (.localFail 2))) (.collision (6,7)))) (.collision (8,0))) (.collision (0,9))) (.collision (0,9)))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (5,7))) (.collision (7,8))) (.fork (.leaf (.arcFail (7,9))) (.collision (6,7)))) (.collision (5,6))) (.collision (8,0))) (.collision (4,5))) (.collision (4,5))))
  (.collision (2,3)))) (.collision (5,14))) (.collision (8,0)))) (.fork (.demand ((3,12),(7,16))) (.collision (2,3))))) (.collision (2,3))))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (0,1)))) (.collision (2,3)))))) (.collision (0,9)))) (.collision (2,3))) (.collision (0,1))) (.fork (.fork (.skip (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (0,1)))) (.collision (2,3))))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3)))
  (.collision (2,3)))) (.collision (2,3))))) (.collision (1,2))) (.collision (2,3)))) (.collision (1,2))) (.collision (0,1))) (.skip (.fork (.skip (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))))))))) (.collision (0,1))) (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (8,0))) (.fork (.demand ((3,12),(7,16))) (.collision (7,8))))) (.collision
  (3,12))))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (8,0))) (.collision (0,1)))) (.collision (3,12)))))) (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (8,0))) (.collision (0,1)))) (.collision (3,12))))) (.collision (0,1)))) (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (8,0))) (.fork (.demand ((3,12),(7,16))) (.collision (7,8))))) (.collision (2,3))))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (8,0))) (.collision (0,1)))) (.collision (1,2)))))) (.collision (9,14)))) (.collision (3,12))) (.collision (0,1))) (.collision (8,0)))) (.collision (0,1))) (.fork (.skip (.fork (.fork (.fork
  (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (8,0))) (.fork (.demand ((3,12),(7,16))) (.collision (7,8))))) (.collision (3,4))))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (8,0))) (.collision (0,1)))) (.collision (0,1)))))) (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (8,0))) (.collision (0,1)))) (.collision (0,1))))) (.collision (0,1)))) (.collision (1,2))) (.collision (3,12))) (.collision (0,1))) (.collision (8,0)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (7,8))) (.collision (7,8))) (.collision (8,0)))) (.collision (8,0))) (.collision (8,0))) (.collision (0,1))))) (.skip (.skip (.fork
  (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.leaf (.localFail 2)) (.collision (7,8))) (.collision (6,7)))) (.collision (0,9))) (.collision (5,6))) (.collision (5,6)))) (.skip (.fork (.skip (.fork (.skip (.fork (.skip (.leaf (.arcFail (5,8)))) (.collision (5,6)))) (.collision (5,6)))) (.collision (4,5))))) (.collision (5,6))) (.collision (5,6))) (.collision (7,8)))) (.collision (3,12)))) (.collision (3,12))) (.fork (.skip (.fork (.fork
  (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.leaf (.arcFail (3,9))) (.collision (6,7))))) (.collision (0,1))) (.collision (5,6))) (.collision (0,1)))) (.skip (.fork (.skip (.fork (.skip (.skip (.skip (.leaf (.arcFail (3,9)))))) (.collision (0,1)))) (.collision (0,1))))) (.collision (5,6))) (.collision (5,6))) (.collision (0,1)))) (.collision (0,1)))) (.collision (3,12)))))) (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (0,1)))) (.collision (3,12))) (.collision (0,1)))))) (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork (.skip
  (.fork (.fork (.fork (.skip (.fork (.fork (.leaf (.arcFail (3,5))) (.collision (7,8))) (.collision (6,7)))) (.collision (0,9))) (.collision (5,6))) (.collision (5,6)))) (.collision (2,3)))) (.collision (2,3))) (.collision (7,8)))) (.collision (1,2)))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.leaf (.arcFail (3,5))) (.collision (2,3))))) (.collision (0,1))) (.collision (5,6))) (.collision (0,1)))) (.collision (2,3)))) (.collision (2,3))) (.collision (0,1)))) (.collision (0,1)))) (.collision (1,2)))))) (.collision (9,14)))) (.collision (3,12))) (.collision (0,1))) (.collision (10,15)))) (.collision (0,1))) (.fork (.skip (.fork
  (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.leaf (.arcFail (2,5))) (.collision (7,8))) (.collision (5,6)))) (.collision (5,6))) (.collision (5,6))) (.collision (5,6)))) (.collision (5,6)))) (.collision (4,5))) (.collision (7,8)))) (.collision (1,2)))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.leaf (.arcFail (2,5))) (.collision (6,7))))) (.collision (0,1))) (.collision (5,6))) (.collision (0,1)))) (.collision (5,6)))) (.collision (0,1))) (.collision
  (0,1)))) (.collision (0,1)))) (.collision (0,1)))))) (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))) (.collision (5,6)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (6,7))) (.collision (5,6))) (.collision (5,6)))) (.collision (0,9))) (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (0,1)))) (.collision (2,3)))))) (.collision (0,1)))) (.collision (0,1))) (.collision
  (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1)))))))))) (.collision (0,1)))))) (.collision (0,9))) (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.localFail 2)) (.collision (7,8))) (.fork (.leaf (.arcFail (7,9))) (.collision (6,7)))) (.fork (.skip (.leaf (.localFail 2))) (.collision (5,6)))) (.collision (0,9))) (.collision (0,9))) (.collision
  (0,9))))) (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.leaf (.arcFail (5,7))) (.collision (7,8))) (.collision (4,5)))) (.collision (4,5))) (.collision (3,4))) (.collision (3,4)))))) (.collision (3,4))) (.collision (8,0)))) (.fork (.demand ((3,12),(7,16))) (.collision (0,9))))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,9))) (.collision (7,8))) (.skip (.leaf (.arcFail (3,9))))) (.fork (.skip (.leaf (.arcFail (3,9)))) (.collision (5,6)))) (.collision (8,0))) (.collision (0,9))) (.collision (0,9))))) (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork
  (.leaf (.arcFail (3,9))) (.collision (2,3))) (.collision (4,5)))) (.collision (4,5))) (.collision (3,4))) (.collision (3,4)))))) (.collision (3,4))) (.collision (2,3)))) (.fork (.demand ((3,12),(7,16))) (.collision (0,9))))) (.collision (2,3))))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,7))) (.collision (7,8))) (.fork (.leaf (.arcFail (7,9))) (.collision (6,7)))) (.collision (2,3))) (.collision (0,9))) (.collision (0,9))) (.collision (4,5)))))) (.collision (2,3))) (.collision (8,0)))) (.collision (1,2)))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.skip
  (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.leaf (.arcFail (3,9))) (.collision (2,3)))) (.collision (1,2))) (.collision (0,1))) (.collision (0,9))) (.collision (0,1)))))) (.collision (2,3))) (.collision (0,1)))) (.collision (0,1)))) (.collision (1,2)))))) (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (3,4)))) (.collision (2,3))) (.collision (0,9)))) (.collision (9,14))))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (0,1)))) (.collision (2,3))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.fork (.fork (.skip (.fork (.fork
  (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.fork (.demand ((3,12),(7,16))) (.collision (0,1))))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (0,1)))) (.collision (2,3))))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (0,1)))) (.collision (1,2))) (.collision (0,1))))) (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (0,1)))) (.collision (2,3))) (.collision (0,1)))) (.collision (0,1))))) (.collision (2,3))) (.collision (0,1))))) (.collision (0,9))) (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork
  (.skip (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (1,2))))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2))) (.collision (0,1))))) (.collision (0,1)))) (.collision (0,9))) (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (0,1)))) (.collision (1,2))) (.collision (0,1))))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))))) (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork
  (.demand ((3,12),(7,16))) (.collision (3,4))) (.fork (.demand ((3,12),(7,16))) (.collision (2,3))))) (.collision (2,3))) (.collision (7,8)))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (1,2)))) (.collision (2,3))) (.collision (7,8))))) (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (3,4)))) (.collision (2,3))) (.collision (7,8)))) (.collision (4,5))))) (.collision (2,3))) (.collision (7,8))) (.collision (7,8)))) (.collision (0,9))) (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.skip (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (1,2))))) (.collision (1,2)))) (.collision (1,2)))
  (.collision (1,2)))) (.collision (1,2))) (.collision (0,1))))) (.collision (0,1)))) (.collision (0,9))) (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (0,1)))) (.collision (1,2))) (.collision (0,1))))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1)))))) (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork
  (.leaf (.localFail 2)) (.collision (7,8)))) (.collision (3,4))) (.collision (4,5))) (.collision (3,4))) (.collision (3,4)))))) (.collision (3,4))) (.collision (3,4)))) (.collision (3,4)))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.leaf (.arcFail (3,9))) (.collision (6,7)))) (.collision (3,4))) (.collision (0,1))) (.collision (3,4))) (.collision (0,1)))))) (.collision (3,4))) (.collision (0,1)))) (.collision (0,1)))) (.collision (2,3))))) (.collision (3,4))) (.collision (3,4)))) (.collision (2,3))) (.collision (0,1))) (.collision (5,6)))) (.collision (0,1))) (.collision (3,4))) (.collision (0,1))) (.collision (0,1)))))) (.collision (3,4)))) (.collision
  (2,3))) (.collision (2,3))) (.collision (0,1)))))))) (.collision (0,9)))) (.collision (0,1))) (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (7,8))) (.fork (.demand ((3,12),(7,16))) (.collision (2,3))))) (.collision (2,3))) (.collision (7,8)))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (0,1)))) (.collision (2,3))) (.collision (0,1))))) (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16)))
  (.collision (2,3))) (.collision (0,1)))) (.collision (2,3))) (.collision (0,1)))) (.collision (0,1)))) (.collision (2,3))) (.collision (2,3))) (.collision (0,1))) (.collision (7,8)))) (.collision (0,1))) (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (2,3)))) (.collision (2,3))) (.collision (7,8)))) (.collision (1,2))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))) (.collision (7,8)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))))))))))))))))))
theorem reqs3_ok_10 : reqs3_10.all (threeReqValid C9NineThree.f10)=true := by decide +kernel
theorem tree3_ok_10 : checkThreeTree C9NineThree.f10 (C9NineThree.data C9NineThree.f10)
    reqs3_10 tree3_10 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f10)))
    (start (C9NineThree.data C9NineThree.f10))=true := by decide +kernel
#print axioms reqs3_ok_10
#print axioms tree3_ok_10
def reqs3_11 : List ThreeReq := [((3,12),(7,16))]
def tree3_11 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_11 : reqs3_11.all (threeReqValid C9NineThree.f11)=true := by decide +kernel
theorem tree3_ok_11 : checkThreeTree C9NineThree.f11 (C9NineThree.data C9NineThree.f11)
    reqs3_11 tree3_11 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f11)))
    (start (C9NineThree.data C9NineThree.f11))=true := by decide +kernel
#print axioms reqs3_ok_11
#print axioms tree3_ok_11
def reqs3_12 : List ThreeReq := [((3,12),(7,16))]
def tree3_12 : ThreeRejectTree :=
  (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (8,0)))) (.collision (3,12)))) (.collision (0,1))) (.fork (.skip (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (8,0)))) (.collision (2,3)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (8,0)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision
  (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (6,7))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (7,8)))) (.collision (2,3)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))
  (.collision (0,1))) (.collision (0,1)))) (.collision (5,6))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_12 : reqs3_12.all (threeReqValid C9NineThree.f12)=true := by decide +kernel
theorem tree3_ok_12 : checkThreeTree C9NineThree.f12 (C9NineThree.data C9NineThree.f12)
    reqs3_12 tree3_12 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f12)))
    (start (C9NineThree.data C9NineThree.f12))=true := by decide +kernel
#print axioms reqs3_ok_12
#print axioms tree3_ok_12
def reqs3_13 : List ThreeReq := [((3,12),(7,16))]
def tree3_13 : ThreeRejectTree :=
  (.collision (0,1))
theorem reqs3_ok_13 : reqs3_13.all (threeReqValid C9NineThree.f13)=true := by decide +kernel
theorem tree3_ok_13 : checkThreeTree C9NineThree.f13 (C9NineThree.data C9NineThree.f13)
    reqs3_13 tree3_13 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f13)))
    (start (C9NineThree.data C9NineThree.f13))=true := by decide +kernel
#print axioms reqs3_ok_13
#print axioms tree3_ok_13
def reqs3_14 : List ThreeReq := [((3,12),(7,16)),((4,13),(10,16))]
def tree3_14 : ThreeRejectTree :=
  (.collision (0,1))
theorem reqs3_ok_14 : reqs3_14.all (threeReqValid C9NineThree.f14)=true := by decide +kernel
theorem tree3_ok_14 : checkThreeTree C9NineThree.f14 (C9NineThree.data C9NineThree.f14)
    reqs3_14 tree3_14 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f14)))
    (start (C9NineThree.data C9NineThree.f14))=true := by decide +kernel
#print axioms reqs3_ok_14
#print axioms tree3_ok_14
def reqs3_15 : List ThreeReq := [((3,12),(7,16)),((4,13),(10,16))]
def tree3_15 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_15 : reqs3_15.all (threeReqValid C9NineThree.f15)=true := by decide +kernel
theorem tree3_ok_15 : checkThreeTree C9NineThree.f15 (C9NineThree.data C9NineThree.f15)
    reqs3_15 tree3_15 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f15)))
    (start (C9NineThree.data C9NineThree.f15))=true := by decide +kernel
#print axioms reqs3_ok_15
#print axioms tree3_ok_15
def reqs3_16 : List ThreeReq := [((3,12),(7,16)),((4,13),(10,16))]
def tree3_16 : ThreeRejectTree :=
  (.collision (0,1))
theorem reqs3_ok_16 : reqs3_16.all (threeReqValid C9NineThree.f16)=true := by decide +kernel
theorem tree3_ok_16 : checkThreeTree C9NineThree.f16 (C9NineThree.data C9NineThree.f16)
    reqs3_16 tree3_16 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f16)))
    (start (C9NineThree.data C9NineThree.f16))=true := by decide +kernel
#print axioms reqs3_ok_16
#print axioms tree3_ok_16
def reqs3_17 : List ThreeReq := [((3,12),(7,16)),((4,13),(10,16))]
def tree3_17 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_17 : reqs3_17.all (threeReqValid C9NineThree.f17)=true := by decide +kernel
theorem tree3_ok_17 : checkThreeTree C9NineThree.f17 (C9NineThree.data C9NineThree.f17)
    reqs3_17 tree3_17 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f17)))
    (start (C9NineThree.data C9NineThree.f17))=true := by decide +kernel
#print axioms reqs3_ok_17
#print axioms tree3_ok_17
def reqs3_18 : List ThreeReq := [((3,12),(7,16)),((4,13),(10,16))]
def tree3_18 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_18 : reqs3_18.all (threeReqValid C9NineThree.f18)=true := by decide +kernel
theorem tree3_ok_18 : checkThreeTree C9NineThree.f18 (C9NineThree.data C9NineThree.f18)
    reqs3_18 tree3_18 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f18)))
    (start (C9NineThree.data C9NineThree.f18))=true := by decide +kernel
#print axioms reqs3_ok_18
#print axioms tree3_ok_18
def reqs3_19 : List ThreeReq := [((3,12),(7,16))]
def tree3_19 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_19 : reqs3_19.all (threeReqValid C9NineThree.f19)=true := by decide +kernel
theorem tree3_ok_19 : checkThreeTree C9NineThree.f19 (C9NineThree.data C9NineThree.f19)
    reqs3_19 tree3_19 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f19)))
    (start (C9NineThree.data C9NineThree.f19))=true := by decide +kernel
#print axioms reqs3_ok_19
#print axioms tree3_ok_19
def reqs3_20 : List ThreeReq := [((3,12),(7,16)),((4,13),(10,16))]
def tree3_20 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_20 : reqs3_20.all (threeReqValid C9NineThree.f20)=true := by decide +kernel
theorem tree3_ok_20 : checkThreeTree C9NineThree.f20 (C9NineThree.data C9NineThree.f20)
    reqs3_20 tree3_20 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f20)))
    (start (C9NineThree.data C9NineThree.f20))=true := by decide +kernel
#print axioms reqs3_ok_20
#print axioms tree3_ok_20
def reqs3_21 : List ThreeReq := [((3,12),(7,16))]
def tree3_21 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_21 : reqs3_21.all (threeReqValid C9NineThree.f21)=true := by decide +kernel
theorem tree3_ok_21 : checkThreeTree C9NineThree.f21 (C9NineThree.data C9NineThree.f21)
    reqs3_21 tree3_21 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f21)))
    (start (C9NineThree.data C9NineThree.f21))=true := by decide +kernel
#print axioms reqs3_ok_21
#print axioms tree3_ok_21
def threeShard0 : List C9NineThree.Frame := [C9NineThree.f0,C9NineThree.f1,C9NineThree.f2,C9NineThree.f3,C9NineThree.f4,C9NineThree.f5,C9NineThree.f6,C9NineThree.f7,C9NineThree.f8,C9NineThree.f9,C9NineThree.f10,C9NineThree.f11,C9NineThree.f12,C9NineThree.f13,C9NineThree.f14,C9NineThree.f15,C9NineThree.f16,C9NineThree.f17,C9NineThree.f18,C9NineThree.f19,C9NineThree.f20,C9NineThree.f21]
theorem certThreeShard0 (f : C9NineThree.Frame) (h : f∈threeShard0) :
    ∃ reqs c,reqs.all (threeReqValid f)=true ∧
      checkThreeTree f (C9NineThree.data f) reqs c
        (unorderedPairs (List.range (C9NineThree.P f))) (start (C9NineThree.data f))=true := by
  simp only [threeShard0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst f; exact ⟨reqs3_0,tree3_0,reqs3_ok_0,tree3_ok_0⟩
  · subst f; exact ⟨reqs3_1,tree3_1,reqs3_ok_1,tree3_ok_1⟩
  · subst f; exact ⟨reqs3_2,tree3_2,reqs3_ok_2,tree3_ok_2⟩
  · subst f; exact ⟨reqs3_3,tree3_3,reqs3_ok_3,tree3_ok_3⟩
  · subst f; exact ⟨reqs3_4,tree3_4,reqs3_ok_4,tree3_ok_4⟩
  · subst f; exact ⟨reqs3_5,tree3_5,reqs3_ok_5,tree3_ok_5⟩
  · subst f; exact ⟨reqs3_6,tree3_6,reqs3_ok_6,tree3_ok_6⟩
  · subst f; exact ⟨reqs3_7,tree3_7,reqs3_ok_7,tree3_ok_7⟩
  · subst f; exact ⟨reqs3_8,tree3_8,reqs3_ok_8,tree3_ok_8⟩
  · subst f; exact ⟨reqs3_9,tree3_9,reqs3_ok_9,tree3_ok_9⟩
  · subst f; exact ⟨reqs3_10,tree3_10,reqs3_ok_10,tree3_ok_10⟩
  · subst f; exact ⟨reqs3_11,tree3_11,reqs3_ok_11,tree3_ok_11⟩
  · subst f; exact ⟨reqs3_12,tree3_12,reqs3_ok_12,tree3_ok_12⟩
  · subst f; exact ⟨reqs3_13,tree3_13,reqs3_ok_13,tree3_ok_13⟩
  · subst f; exact ⟨reqs3_14,tree3_14,reqs3_ok_14,tree3_ok_14⟩
  · subst f; exact ⟨reqs3_15,tree3_15,reqs3_ok_15,tree3_ok_15⟩
  · subst f; exact ⟨reqs3_16,tree3_16,reqs3_ok_16,tree3_ok_16⟩
  · subst f; exact ⟨reqs3_17,tree3_17,reqs3_ok_17,tree3_ok_17⟩
  · subst f; exact ⟨reqs3_18,tree3_18,reqs3_ok_18,tree3_ok_18⟩
  · subst f; exact ⟨reqs3_19,tree3_19,reqs3_ok_19,tree3_ok_19⟩
  · subst f; exact ⟨reqs3_20,tree3_20,reqs3_ok_20,tree3_ok_20⟩
  · subst f; exact ⟨reqs3_21,tree3_21,reqs3_ok_21,tree3_ok_21⟩
#print axioms certThreeShard0
end C9Collision
