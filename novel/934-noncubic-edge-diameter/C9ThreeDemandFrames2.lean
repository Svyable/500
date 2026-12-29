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
def reqs3_44 : List ThreeReq := [((3,12),(7,16))]
def tree3_44 : ThreeRejectTree :=
  (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.leaf (.localFail 3)) (.collision (7,8))) (.collision (0,9))) (.collision (5,6)))) (.collision (3,4))) (.collision (4,5))) (.collision (8,0))))) (.collision (3,4))) (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (0,9)))) (.collision (3,4)))) (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (0,9)))) (.collision (3,4))) (.collision (0,1)))) (.collision (0,9))) (.fork (.fork
  (.skip (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.leaf (.arcFail (3,5))) (.collision (7,8))) (.collision (8,0))) (.collision (5,6)))) (.collision (2,3))) (.collision (3,4))) (.collision (2,3))))) (.collision (2,3)))) (.skip (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (0,1)))) (.collision (0,1))))) (.collision (0,1)))) (.collision (0,9))) (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (7,8)))) (.collision (2,3))) (.collision (0,1))) (.collision (7,8))) (.collision (0,1))) (.collision (8,0))) (.collision (0,1))))) (.collision (5,6))) (.collision (3,4))) (.collision (2,3))) (.collision (0,1))) (.fork (.fork (.fork (.fork
  (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.leaf (.localFail 3)) (.collision (2,3))) (.collision (4,5))) (.collision (4,5)))) (.collision (2,3))) (.collision (3,4))) (.collision (2,3))))) (.collision (2,3))) (.collision (0,1))) (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (0,1)))) (.collision (2,3))) (.collision (0,1)))) (.collision (0,1))) (.fork (.fork (.skip (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (2,3)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))))) (.collision (4,5))) (.collision (2,3))) (.collision (1,2))) (.collision (0,1))))) (.collision (4,5)))
  (.collision (3,4))) (.collision (2,3))))) (.skip (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (8,0)))) (.collision (3,4)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (3,4))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.collision (3,4))) (.collision (0,1)))))) (.collision (6,7))) (.collision (4,5))) (.collision (4,5))) (.collision (2,3))))))
theorem reqs3_ok_44 : reqs3_44.all (threeReqValid C9NineThree.f44)=true := by decide +kernel
theorem tree3_ok_44 : checkThreeTree C9NineThree.f44 (C9NineThree.data C9NineThree.f44)
    reqs3_44 tree3_44 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f44)))
    (start (C9NineThree.data C9NineThree.f44))=true := by decide +kernel
#print axioms reqs3_ok_44
#print axioms tree3_ok_44
def reqs3_45 : List ThreeReq := [((2,11),(7,16))]
def tree3_45 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_45 : reqs3_45.all (threeReqValid C9NineThree.f45)=true := by decide +kernel
theorem tree3_ok_45 : checkThreeTree C9NineThree.f45 (C9NineThree.data C9NineThree.f45)
    reqs3_45 tree3_45 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f45)))
    (start (C9NineThree.data C9NineThree.f45))=true := by decide +kernel
#print axioms reqs3_ok_45
#print axioms tree3_ok_45
def reqs3_46 : List ThreeReq := [((2,11),(6,15)),((3,12),(7,16))]
def tree3_46 : ThreeRejectTree :=
  (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,7))) (.collision (8,0))) (.fork (.leaf (.localFail 2)) (.collision (6,7)))) (.skip (.skip (.leaf (.arcFail (3,7)))))) (.collision (0,9))) (.collision (0,9))) (.collision (5,14)))) (.collision (3,12))) (.fork (.skip (.skip (.fork (.fork (.skip (.skip
  (.fork (.leaf (.arcFail (3,7))) (.collision (7,8))))) (.collision (4,5))) (.collision (4,5))))) (.collision (3,4)))) (.collision (0,9))) (.collision (8,0)))) (.collision (3,12)))) (.collision (3,12))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.leaf (.localFail 2)) (.collision (7,8)))) (.collision (6,7))) (.collision (8,0))) (.collision (0,9))) (.collision (5,14)))) (.collision (3,4))) (.collision (4,13))) (.collision (0,9))) (.collision (2,3)))) (.collision (3,12)))) (.collision (3,4)))))) (.fork (.demand ((2,11),(6,15))) (.collision (9,14)))) (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork
  (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,7))) (.collision (3,4))) (.collision (4,13))) (.collision (3,12))) (.collision (3,4))) (.collision (3,4))) (.collision (4,5)))) (.collision (2,3)))) (.collision (3,4))) (.collision (3,4)))) (.collision (2,3)))) (.collision (2,3)))))) (.collision (3,4)))) (.collision (3,12))) (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (3,12)))) (.collision (0,9))) (.collision (0,1))))) (.collision (0,9))) (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (2,3)))) (.collision
  (2,3)))))) (.collision (3,4)))) (.collision (0,9)))) (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (3,12)))) (.collision (3,12))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (3,12)))) (.collision (3,4)))))) (.fork (.demand ((2,11),(6,15))) (.collision (9,14)))) (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (2,3)))) (.collision (2,3)))))) (.collision (3,4)))) (.collision (3,12))) (.collision (8,0))))) (.collision (0,9))) (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip
  (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (2,5))) (.collision (8,0))) (.fork (.leaf (.arcFail (2,5))) (.collision (6,7)))) (.skip (.skip (.leaf (.arcFail (2,5)))))) (.collision (8,0))) (.collision (0,9))) (.collision (5,14)))) (.collision (3,4))) (.skip (.skip (.skip (.fork (.fork (.skip (.skip (.fork (.leaf (.arcFail (3,7))) (.collision (3,4))))) (.collision (3,4))) (.collision (3,4))))))) (.collision (4,5))) (.collision (8,0)))) (.collision (3,12)))) (.collision (3,4))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork
  (.fork (.fork (.skip (.fork (.leaf (.arcFail (2,5))) (.collision (7,8)))) (.collision (6,7))) (.collision (8,0))) (.collision (8,0))) (.collision (5,14)))) (.collision (3,4))) (.collision (3,4))) (.collision (3,4))) (.collision (2,3)))) (.collision (2,3)))) (.collision (2,3)))))) (.fork (.demand ((2,11),(6,15))) (.collision (9,14)))) (.fork (.fork (.demand ((2,11),(6,15))) (.collision (3,4))) (.collision (2,3)))) (.collision (3,12)))) (.skip (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (3,12)))) (.collision (3,4))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (2,3)))) (.collision (0,1)))))) (.fork (.demand ((2,11),(6,15)))
  (.collision (9,14)))) (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (0,1)))) (.collision (3,12)))))) (.collision (0,9)))) (.collision (0,9))) (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (2,3))) (.collision (8,0))) (.fork (.leaf (.arcFail (2,3))) (.collision (6,7)))) (.collision (21,11))) (.collision (0,1))) (.collision (0,9))) (.collision (5,14)))) (.collision (3,12))) (.fork (.skip (.skip (.fork (.fork (.skip (.skip (.fork (.leaf (.arcFail (2,3))) (.collision
  (7,8))))) (.collision (0,1))) (.collision (4,5))))) (.collision (2,3)))) (.collision (0,9))) (.collision (0,1)))) (.collision (1,2)))) (.collision (3,12)))))) (.collision (0,1))) (.skip (.skip (.demand ((2,11),(6,15)))))) (.collision (0,1))) (.collision (0,1))) (.skip (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))))) (.collision (0,1))) (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))))))) (.collision (0,1)))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand
  ((3,12),(7,16))) (.collision (8,0))) (.collision (3,12)))) (.collision (3,4)))))) (.fork (.demand ((2,11),(6,15))) (.collision (9,14)))) (.fork (.fork (.demand ((2,11),(6,15))) (.collision (3,4))) (.collision (3,4)))) (.collision (3,12))) (.collision (0,1))) (.collision (8,0)))) (.collision (8,0))) (.collision (8,0))) (.collision (8,0))) (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))))) (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand
  ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.leaf (.localFail 2)) (.collision (7,8))) (.collision (6,7)))) (.collision (0,9))) (.collision (5,6))) (.collision (5,6)))) (.collision (3,12))) (.collision (5,6))) (.collision (5,6))) (.collision (7,8)))) (.collision (3,12)))) (.collision (3,12))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.leaf (.arcFail (3,9))) (.collision (6,7))))) (.collision (8,0))) (.collision (5,6))) (.collision (5,6)))) (.collision (3,4))) (.collision (5,6))) (.collision (5,6))) (.collision (2,3)))) (.collision (3,12)))) (.collision (3,4)))))) (.skip (.skip (.fork
  (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (3,12)))) (.collision (3,4))) (.collision (0,9)))))) (.fork (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.leaf (.arcFail (3,5))) (.collision (7,8))) (.collision (6,7)))) (.collision (0,9))) (.collision (5,6))) (.collision (4,5)))) (.collision (2,3)))) (.collision (3,4))) (.collision (3,4)))) (.collision (2,3)))) (.collision (2,3)))))) (.collision (3,4)))) (.collision (3,12))) (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (3,12)))) (.collision (0,9)))
  (.collision (0,1))))) (.collision (0,9))) (.fork (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (2,3)))) (.collision (2,3)))))) (.collision (3,4)))) (.collision (0,9)))) (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (3,12)))) (.collision (3,12))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (3,12)))) (.collision (3,4)))))) (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (3,12)))) (.collision (3,4))) (.collision (0,9)))))) (.fork (.skip (.skip (.skip (.fork (.skip (.fork (.fork
  (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (2,3)))) (.collision (2,3)))))) (.collision (3,4)))) (.collision (3,12))) (.collision (7,8))))) (.collision (0,9))) (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.leaf (.arcFail (2,5))) (.collision (7,8))) (.collision (6,7)))) (.collision (8,0))) (.collision (5,6))) (.collision (5,6)))) (.collision (3,4))) (.collision (5,6))) (.collision (4,5))) (.collision (7,8)))) (.collision (3,12)))) (.collision (3,4))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork
  (.fork (.fork (.skip (.skip (.fork (.leaf (.arcFail (2,5))) (.collision (6,7))))) (.collision (8,0))) (.collision (5,6))) (.collision (5,6)))) (.collision (3,4))) (.collision (3,4))) (.collision (3,4))) (.collision (2,3)))) (.collision (2,3)))) (.collision (2,3)))))) (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (2,3)))) (.collision (2,3))) (.collision (0,9)))))) (.fork (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (1,2)))))))) (.collision (1,2)))) (.collision (3,12)))) (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (3,12))))
  (.collision (3,4))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (2,3)))) (.collision (0,1)))))) (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (2,3)))) (.collision (0,1))) (.collision (0,1)))))) (.collision (1,2))) (.collision (3,12)))))) (.collision (5,6)))) (.collision (0,9))) (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.leaf (.arcFail (2,3))) (.collision (7,8))) (.collision (6,7)))) (.collision (0,9))) (.collision (5,6))) (.collision
  (5,6)))) (.collision (3,12))) (.collision (5,6))) (.collision (5,6))) (.collision (7,8)))) (.collision (2,3)))) (.collision (3,12))) (.collision (0,1))))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2)))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))))))) (.collision (0,9))) (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,7))) (.collision (3,4))) (.collision (7,8))) (.collision (6,7))) (.collision (3,4)))
  (.collision (3,4))) (.collision (4,5)))))) (.collision (3,4))) (.collision (3,4)))) (.collision (2,3)))) (.collision (2,3))) (.collision (3,4))))) (.collision (3,4)))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (8,0))) (.collision (2,3)))) (.collision (2,3))) (.collision (0,1))))) (.collision (3,4)))) (.collision (2,3)))) (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (2,3)))) (.collision (2,3))) (.collision (3,4))))) (.collision (3,4)))) (.collision (2,3))) (.collision (7,8))))) (.collision (0,9))) (.collision (3,4))) (.collision (3,4))) (.fork
  (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2)))) (.collision (0,1)))) (.collision (0,1))))))))) (.collision (0,9)))) (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (1,2))) (.collision (7,8))) (.fork (.leaf (.arcFail (1,2))) (.collision (6,7)))) (.collision (6,7))) (.collision
  (0,1))) (.collision (0,9))) (.collision (5,14)))) (.collision (3,12))) (.fork (.skip (.skip (.fork (.fork (.skip (.skip (.fork (.leaf (.arcFail (1,2))) (.collision (7,8))))) (.collision (0,1))) (.collision (4,5))))) (.collision (2,3)))) (.collision (0,9))) (.collision (0,1)))) (.collision (1,2)))) (.collision (3,12))) (.collision (0,1))))) (.collision (0,1))) (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))))))))))) (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork
  (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (8,0))) (.collision (3,12)))) (.collision (8,0)))))) (.collision (0,9))) (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (8,0))) (.collision (2,3)))) (.collision (2,3)))))) (.collision (3,4)))) (.collision (0,9)))) (.collision (8,0)))) (.collision (0,1))) (.collision (8,0))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (7,8))) (.collision (5,6)))) (.collision (8,0))) (.collision (0,1))))) (.collision (0,9))) (.fork (.skip
  (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (7,8))) (.collision (2,3)))) (.collision (2,3)))))) (.collision (3,4)))) (.collision (0,9)))) (.collision (6,7)))) (.collision (0,1))) (.collision (8,0))) (.collision (0,1))) (.collision (0,1)))))) (.collision (8,0))) (.collision (8,0))) (.collision (8,0)))) (.collision (0,1)))) (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (3,12)))) (.collision (3,12))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (6,7)))
  (.collision (3,12)))) (.collision (3,4)))))) (.fork (.demand ((2,11),(6,15))) (.collision (5,6)))) (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (2,3)))) (.collision (2,3)))))) (.collision (3,4)))) (.collision (3,12))) (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (3,12)))) (.collision (8,0))) (.collision (0,1))))) (.collision (0,1))) (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (2,3)))) (.collision (2,3)))))) (.collision (0,1)))) (.collision (0,1)))))) (.collision (0,9))) (.fork
  (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (3,12)))) (.collision (3,4))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (2,3)))) (.collision (0,1)))))) (.fork (.demand ((2,11),(6,15))) (.collision (5,6)))) (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (0,1)))) (.collision (3,12)))))) (.collision (0,1)))) (.collision (0,9))) (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1)))
  (.collision (0,1)))) (.collision (7,8)))) (.collision (5,6))) (.collision (5,6))) (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (6,7))) (.collision (2,3)))) (.collision (2,3))) (.collision (3,4))))) (.collision (3,4)))) (.collision (2,3))) (.collision (7,8))))) (.collision (0,9))) (.collision (3,4))) (.collision (3,4))) (.fork (.skip (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1)))) (.collision (0,1))))))))) (.collision (0,9)))) (.collision
  (0,1)))))) (.collision (0,9))) (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,7))) (.collision (7,8))) (.collision (4,5))) (.collision (5,6))) (.collision (4,5))) (.collision (4,5))) (.collision (4,5)))) (.collision (3,4)))) (.collision (3,4))) (.collision (3,4)))) (.collision (3,4)))) (.collision (3,4))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork
  (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.leaf (.localFail 2)) (.collision (3,4)))) (.collision (5,6))) (.collision (3,4))) (.collision (3,4))) (.collision (4,5)))) (.collision (3,4)))) (.collision (3,4))) (.collision (2,3)))) (.collision (2,3)))) (.collision (2,3)))))) (.collision (4,5))) (.collision (3,4))) (.collision (3,4))) (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (8,0))) (.collision (3,4)))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand
  ((3,12),(7,16))) (.collision (0,9))) (.collision (3,4)))) (.collision (3,4))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (2,3)))) (.collision (0,1)))))) (.collision (4,5))) (.collision (3,4))) (.collision (3,4))) (.collision (0,1))))) (.collision (0,9)))) (.collision (0,9))) (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1)))) (.collision (8,0)))) (.collision (5,6))) (.collision (4,5))) (.collision (3,4))) (.collision (2,3)))) (.collision (0,1)))))))) (.collision (0,9))) (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.skip (.fork
  (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.localFail 2)) (.collision (8,0))) (.fork (.leaf (.arcFail (7,9))) (.collision (6,7)))) (.fork (.skip (.leaf (.arcFail (7,8)))) (.collision (6,7)))) (.collision (0,9))) (.collision (0,9))) (.collision (5,14)))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.leaf (.arcFail (5,7))) (.collision (7,8)))) (.collision (5,6))) (.collision (4,5))) (.collision (4,5)))
  (.collision (4,5)))) (.collision (2,3)))) (.collision (0,9))) (.collision (2,3)))) (.fork (.demand ((3,12),(7,16))) (.collision (9,12))))) (.collision (2,3))) (.collision (0,1))))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.fork (.demand ((3,12),(7,16))) (.collision (0,1))))) (.collision (2,3))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.fork (.skip (.fork (.skip (.fork (.skip (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.fork (.demand ((3,12),(7,16)))
  (.collision (2,3))))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.fork (.demand ((3,12),(7,16))) (.collision (2,3))))) (.collision (2,3)))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))))) (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand
  ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.leaf (.localFail 2)) (.collision (6,7))) (.collision (6,7)))) (.collision (0,9))) (.collision (5,6))) (.collision (5,6)))) (.collision (2,3))) (.collision (2,3))) (.collision (5,6))) (.collision (2,3)))) (.collision (1,2)))) (.collision (2,3))) (.collision (0,1))))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2)))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))))))) (.collision (0,9))) (.collision (2,3))) (.collision (1,2)))) (.collision (0,1))))))))))) (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.fork
  (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.localFail 2)) (.collision (6,7))) (.collision (6,7))) (.collision (5,6))) (.collision (0,1))) (.collision (5,6))) (.collision (5,6)))) (.collision (2,3))) (.collision (5,6))) (.collision (5,6))) (.collision (0,1)))) (.fork (.demand ((3,12),(7,16))) (.collision (5,6))))) (.collision (2,3))) (.collision (0,1)))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision
  (0,1))))))))))))))))))))
theorem reqs3_ok_46 : reqs3_46.all (threeReqValid C9NineThree.f46)=true := by decide +kernel
theorem tree3_ok_46 : checkThreeTree C9NineThree.f46 (C9NineThree.data C9NineThree.f46)
    reqs3_46 tree3_46 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f46)))
    (start (C9NineThree.data C9NineThree.f46))=true := by decide +kernel
#print axioms reqs3_ok_46
#print axioms tree3_ok_46
def reqs3_47 : List ThreeReq := [((2,11),(6,15)),((3,12),(7,16))]
def tree3_47 : ThreeRejectTree :=
  (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.collision (8,0))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.skip (.fork (.fork (.skip (.fork (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (7,8))) (.collision (2,3)))) (.collision (2,3))) (.collision (7,8)))) (.collision (0,1))) (.collision (8,0))) (.collision (0,1))))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))) (.collision (8,0))) (.collision (2,3))) (.collision (2,3))) (.collision (0,1)))) (.collision (7,8)))) (.collision (0,1)))
  (.collision (3,4))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_47 : reqs3_47.all (threeReqValid C9NineThree.f47)=true := by decide +kernel
theorem tree3_ok_47 : checkThreeTree C9NineThree.f47 (C9NineThree.data C9NineThree.f47)
    reqs3_47 tree3_47 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f47)))
    (start (C9NineThree.data C9NineThree.f47))=true := by decide +kernel
#print axioms reqs3_ok_47
#print axioms tree3_ok_47
def reqs3_48 : List ThreeReq := [((2,11),(6,15)),((3,12),(7,16))]
def tree3_48 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_48 : reqs3_48.all (threeReqValid C9NineThree.f48)=true := by decide +kernel
theorem tree3_ok_48 : checkThreeTree C9NineThree.f48 (C9NineThree.data C9NineThree.f48)
    reqs3_48 tree3_48 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f48)))
    (start (C9NineThree.data C9NineThree.f48))=true := by decide +kernel
#print axioms reqs3_ok_48
#print axioms tree3_ok_48
def reqs3_49 : List ThreeReq := [((2,11),(6,15))]
def tree3_49 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_49 : reqs3_49.all (threeReqValid C9NineThree.f49)=true := by decide +kernel
theorem tree3_ok_49 : checkThreeTree C9NineThree.f49 (C9NineThree.data C9NineThree.f49)
    reqs3_49 tree3_49 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f49)))
    (start (C9NineThree.data C9NineThree.f49))=true := by decide +kernel
#print axioms reqs3_ok_49
#print axioms tree3_ok_49
def reqs3_50 : List ThreeReq := [((2,11),(6,15)),((3,12),(7,16))]
def tree3_50 : ThreeRejectTree :=
  (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (3,4)))) (.collision (7,8))) (.collision (7,8))) (.collision (5,6))) (.collision (4,5))) (.collision (2,3)))) (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.demand ((3,12),(7,16))) (.collision (2,3)))))))))))) (.collision (4,5)))) (.collision (4,5))) (.collision (3,4))) (.skip (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (2,3)))) (.collision (0,1))) (.collision (2,3))) (.collision (5,6))) (.collision (2,3))) (.collision (1,2)))) (.collision (0,1))))))))))
  (.collision (3,4))) (.collision (5,6)))
theorem reqs3_ok_50 : reqs3_50.all (threeReqValid C9NineThree.f50)=true := by decide +kernel
theorem tree3_ok_50 : checkThreeTree C9NineThree.f50 (C9NineThree.data C9NineThree.f50)
    reqs3_50 tree3_50 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f50)))
    (start (C9NineThree.data C9NineThree.f50))=true := by decide +kernel
#print axioms reqs3_ok_50
#print axioms tree3_ok_50
def reqs3_51 : List ThreeReq := [((2,11),(6,15)),((3,12),(7,16))]
def tree3_51 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_51 : reqs3_51.all (threeReqValid C9NineThree.f51)=true := by decide +kernel
theorem tree3_ok_51 : checkThreeTree C9NineThree.f51 (C9NineThree.data C9NineThree.f51)
    reqs3_51 tree3_51 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f51)))
    (start (C9NineThree.data C9NineThree.f51))=true := by decide +kernel
#print axioms reqs3_ok_51
#print axioms tree3_ok_51
def reqs3_52 : List ThreeReq := [((2,11),(6,15)),((3,12),(7,16))]
def tree3_52 : ThreeRejectTree :=
  (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((2,11),(6,15))) (.collision (7,8))))) (.collision (4,5))) (.collision (3,4))) (.collision (3,4)))) (.collision (0,1))) (.collision (5,6))) (.collision (5,6))) (.collision (4,5))) (.collision (4,5))) (.collision (8,0))) (.skip (.skip (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (8,0)))) (.collision (2,3)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))
  (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (5,6))) (.collision (0,1)))) (.collision (0,1)))))) (.collision (0,1))) (.collision (2,3))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))))))))) (.collision (0,1)))
theorem reqs3_ok_52 : reqs3_52.all (threeReqValid C9NineThree.f52)=true := by decide +kernel
theorem tree3_ok_52 : checkThreeTree C9NineThree.f52 (C9NineThree.data C9NineThree.f52)
    reqs3_52 tree3_52 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f52)))
    (start (C9NineThree.data C9NineThree.f52))=true := by decide +kernel
#print axioms reqs3_ok_52
#print axioms tree3_ok_52
def reqs3_53 : List ThreeReq := [((2,11),(6,15)),((3,12),(7,16))]
def tree3_53 : ThreeRejectTree :=
  (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))
theorem reqs3_ok_53 : reqs3_53.all (threeReqValid C9NineThree.f53)=true := by decide +kernel
theorem tree3_ok_53 : checkThreeTree C9NineThree.f53 (C9NineThree.data C9NineThree.f53)
    reqs3_53 tree3_53 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f53)))
    (start (C9NineThree.data C9NineThree.f53))=true := by decide +kernel
#print axioms reqs3_ok_53
#print axioms tree3_ok_53
def reqs3_54 : List ThreeReq := [((2,11),(6,15)),((3,12),(7,16))]
def tree3_54 : ThreeRejectTree :=
  (.collision (0,1))
theorem reqs3_ok_54 : reqs3_54.all (threeReqValid C9NineThree.f54)=true := by decide +kernel
theorem tree3_ok_54 : checkThreeTree C9NineThree.f54 (C9NineThree.data C9NineThree.f54)
    reqs3_54 tree3_54 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f54)))
    (start (C9NineThree.data C9NineThree.f54))=true := by decide +kernel
#print axioms reqs3_ok_54
#print axioms tree3_ok_54
def reqs3_55 : List ThreeReq := [((2,11),(6,15)),((3,12),(7,16))]
def tree3_55 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1)))))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1)))))
theorem reqs3_ok_55 : reqs3_55.all (threeReqValid C9NineThree.f55)=true := by decide +kernel
theorem tree3_ok_55 : checkThreeTree C9NineThree.f55 (C9NineThree.data C9NineThree.f55)
    reqs3_55 tree3_55 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f55)))
    (start (C9NineThree.data C9NineThree.f55))=true := by decide +kernel
#print axioms reqs3_ok_55
#print axioms tree3_ok_55
def reqs3_56 : List ThreeReq := [((3,12),(7,16))]
def tree3_56 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_56 : reqs3_56.all (threeReqValid C9NineThree.f56)=true := by decide +kernel
theorem tree3_ok_56 : checkThreeTree C9NineThree.f56 (C9NineThree.data C9NineThree.f56)
    reqs3_56 tree3_56 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f56)))
    (start (C9NineThree.data C9NineThree.f56))=true := by decide +kernel
#print axioms reqs3_ok_56
#print axioms tree3_ok_56
def reqs3_57 : List ThreeReq := [((2,11),(7,16))]
def tree3_57 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_57 : reqs3_57.all (threeReqValid C9NineThree.f57)=true := by decide +kernel
theorem tree3_ok_57 : checkThreeTree C9NineThree.f57 (C9NineThree.data C9NineThree.f57)
    reqs3_57 tree3_57 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f57)))
    (start (C9NineThree.data C9NineThree.f57))=true := by decide +kernel
#print axioms reqs3_ok_57
#print axioms tree3_ok_57
def reqs3_58 : List ThreeReq := [((2,11),(6,15)),((3,12),(7,16))]
def tree3_58 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.skip (.skip (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))))))) (.collision (0,1))) (.collision (0,1)))))
theorem reqs3_ok_58 : reqs3_58.all (threeReqValid C9NineThree.f58)=true := by decide +kernel
theorem tree3_ok_58 : checkThreeTree C9NineThree.f58 (C9NineThree.data C9NineThree.f58)
    reqs3_58 tree3_58 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f58)))
    (start (C9NineThree.data C9NineThree.f58))=true := by decide +kernel
#print axioms reqs3_ok_58
#print axioms tree3_ok_58
def reqs3_59 : List ThreeReq := [((2,11),(6,15)),((3,12),(7,16))]
def tree3_59 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_59 : reqs3_59.all (threeReqValid C9NineThree.f59)=true := by decide +kernel
theorem tree3_ok_59 : checkThreeTree C9NineThree.f59 (C9NineThree.data C9NineThree.f59)
    reqs3_59 tree3_59 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f59)))
    (start (C9NineThree.data C9NineThree.f59))=true := by decide +kernel
#print axioms reqs3_ok_59
#print axioms tree3_ok_59
def reqs3_60 : List ThreeReq := [((2,11),(6,15))]
def tree3_60 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_60 : reqs3_60.all (threeReqValid C9NineThree.f60)=true := by decide +kernel
theorem tree3_ok_60 : checkThreeTree C9NineThree.f60 (C9NineThree.data C9NineThree.f60)
    reqs3_60 tree3_60 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f60)))
    (start (C9NineThree.data C9NineThree.f60))=true := by decide +kernel
#print axioms reqs3_ok_60
#print axioms tree3_ok_60
def reqs3_61 : List ThreeReq := [((2,11),(6,15)),((3,12),(7,16))]
def tree3_61 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_61 : reqs3_61.all (threeReqValid C9NineThree.f61)=true := by decide +kernel
theorem tree3_ok_61 : checkThreeTree C9NineThree.f61 (C9NineThree.data C9NineThree.f61)
    reqs3_61 tree3_61 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f61)))
    (start (C9NineThree.data C9NineThree.f61))=true := by decide +kernel
#print axioms reqs3_ok_61
#print axioms tree3_ok_61
def reqs3_62 : List ThreeReq := [((2,11),(6,15)),((3,12),(7,16))]
def tree3_62 : ThreeRejectTree :=
  (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (3,4)))) (.skip (.skip (.demand ((3,12),(7,16))))))) (.collision (7,8))) (.collision (5,6))) (.collision (5,6))) (.collision (2,3)))) (.collision (0,1)))))
theorem reqs3_ok_62 : reqs3_62.all (threeReqValid C9NineThree.f62)=true := by decide +kernel
theorem tree3_ok_62 : checkThreeTree C9NineThree.f62 (C9NineThree.data C9NineThree.f62)
    reqs3_62 tree3_62 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f62)))
    (start (C9NineThree.data C9NineThree.f62))=true := by decide +kernel
#print axioms reqs3_ok_62
#print axioms tree3_ok_62
def reqs3_63 : List ThreeReq := [((2,11),(6,15)),((3,12),(7,16))]
def tree3_63 : ThreeRejectTree :=
  (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (0,9)))) (.collision (0,9))) (.collision (3,12))) (.collision (0,9))))) (.fork (.demand ((2,11),(6,15))) (.collision (9,15)))) (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (0,9)))) (.collision (3,4))) (.collision (2,3)))))) (.skip (.demand ((2,11),(6,15)))))) (.collision (9,12))) (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15)))
  (.collision (0,1))) (.collision (0,1))) (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (0,1)))) (.collision (0,1))) (.collision (3,12))) (.collision (0,1))))) (.fork (.demand ((2,11),(6,15))) (.collision (0,1)))) (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (0,1)))) (.collision (0,1))) (.collision (2,3)))))) (.skip (.demand ((2,11),(6,15)))))) (.collision (9,12))) (.collision (0,1)))) (.collision (0,9)))) (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip
  (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (0,9)))) (.collision (0,9))) (.collision (2,3))) (.collision (0,9))))) (.fork (.demand ((2,11),(6,15))) (.collision (9,15)))) (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (1,2)))) (.collision (9,12))) (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))) (.fork (.demand ((2,11),(6,15))) (.collision (0,1)))) (.collision (1,2))) (.collision (9,12))))) (.collision (0,9))))) (.collision (0,9)))
  (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((2,11),(6,15))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (1,2))) (.collision (0,1))))) (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (7,8)))) (.collision (0,9))) (.collision (3,12))) (.collision (7,8))))) (.fork (.demand ((2,11),(6,15))) (.collision (9,15)))) (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (2,3)))) (.collision (3,4))) (.collision
  (2,3)))))) (.skip (.demand ((2,11),(6,15)))))) (.collision (9,12))) (.collision (8,0))) (.collision (7,8))) (.collision (0,9)))) (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (7,8)))) (.collision (0,9))) (.collision (2,3))) (.collision (7,8))))) (.fork (.demand ((2,11),(6,15))) (.collision (5,6)))) (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (1,2)))) (.collision (9,12))) (.collision (8,0)))) (.collision (5,6))))) (.collision (0,9))) (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((2,11),(6,15))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision
  (0,1))) (.collision (0,1)))) (.collision (1,2))) (.collision (0,1)))))) (.collision (0,9))) (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (0,9)))) (.collision (0,1))) (.collision (3,4))) (.collision (0,1))))) (.fork (.demand ((2,11),(6,15))) (.collision (0,1)))) (.skip (.fork (.demand ((2,11),(6,15))) (.collision (3,4))))) (.collision (9,12))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1))) (.skip (.fork (.demand ((2,11),(6,15))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision
  (5,14))) (.collision (0,1))) (.collision (0,1)))))))) (.collision (0,9))) (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,9))) (.skip (.demand ((2,11),(6,15)))))) (.collision (2,3))) (.collision (0,1))) (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.collision (2,3))) (.collision (1,2)))) (.collision (1,2))) (.collision (0,1))) (.skip (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision
  (0,1)))) (.collision (0,1))))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1)))))))))) (.collision (0,1))) (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (8,0)))) (.collision (0,1))) (.collision (3,12)))))) (.fork (.demand ((2,11),(6,15))) (.collision (0,1)))) (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (8,0)))) (.collision (0,1))) (.collision (2,3)))))) (.skip (.demand ((2,11),(6,15)))))) (.collision (9,12))) (.collision (0,1))) (.collision (8,0))) (.collision (0,1))))
  (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (8,0)))) (.collision (0,1))) (.collision (0,1)))))) (.fork (.demand ((2,11),(6,15))) (.collision (0,1)))) (.collision (1,2))) (.collision (9,12))) (.collision (0,1))) (.collision (8,0))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1)))) (.collision (7,8))) (.collision (7,8))) (.collision (8,0)))) (.collision (8,0))) (.collision (8,0))) (.collision (0,1))))) (.collision (0,9))) (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand
  ((2,11),(6,15))) (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (0,9)))) (.collision (0,1))) (.collision (3,12))) (.collision (0,1)))))) (.skip (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (2,3)))) (.collision (0,1))) (.collision (1,2)))))))) (.collision (9,12))) (.collision (0,1))) (.fork (.fork (.fork (.skip (.fork (.demand ((2,11),(6,15))) (.collision (0,1)))) (.skip (.fork (.demand ((2,11),(6,15))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (0,9))))
  (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))) (.collision (5,6))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((2,11),(6,15))) (.collision (6,7)))) (.skip (.fork (.demand ((2,11),(6,15))) (.collision (5,6))))) (.collision (9,12))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (5,6))) (.collision (0,1))) (.collision (0,1))))) (.collision (5,6))) (.collision (4,5)))) (.collision (3,4))) (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.demand
  ((2,11),(6,15))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1)))))))))) (.collision (0,1))))))) (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (0,9)))) (.collision (3,4))) (.collision (2,3))) (.collision (0,9))))) (.fork (.demand ((2,11),(6,15))) (.collision (9,15))))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.fork
  (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (0,1)))) (.collision (0,1))) (.collision (2,3))) (.collision (0,1))))) (.fork (.demand ((2,11),(6,15))) (.collision (0,1))))) (.collision (2,3))) (.collision (0,1)))) (.collision (0,9)))) (.skip (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1))))) (.collision (0,9))) (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((2,11),(6,15))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))))) (.skip
  (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.collision (7,16))) (.fork (.demand ((2,11),(6,15))) (.collision (5,6))))) (.collision (2,3))) (.collision (7,8))) (.collision (7,8))) (.collision (0,9)))) (.skip (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1))))) (.collision (0,9))) (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((2,11),(6,15))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1)))))) (.collision (0,9))) (.collision (3,4)))) (.collision (2,3)))
  (.collision (2,3))) (.collision (0,1)))))))) (.collision (0,9)))) (.collision (0,1))) (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (2,3)))) (.collision (0,1))) (.collision (2,3))) (.collision (0,1))))) (.fork (.demand ((2,11),(6,15))) (.collision (0,1)))) (.collision (2,3))) (.collision (2,3))) (.collision (0,1))) (.collision (7,8))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (2,3)))
  (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))) (.collision (7,8))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))))))))))))))))))))
theorem reqs3_ok_63 : reqs3_63.all (threeReqValid C9NineThree.f63)=true := by decide +kernel
theorem tree3_ok_63 : checkThreeTree C9NineThree.f63 (C9NineThree.data C9NineThree.f63)
    reqs3_63 tree3_63 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f63)))
    (start (C9NineThree.data C9NineThree.f63))=true := by decide +kernel
#print axioms reqs3_ok_63
#print axioms tree3_ok_63
def reqs3_64 : List ThreeReq := [((2,11),(6,15)),((3,12),(7,16))]
def tree3_64 : ThreeRejectTree :=
  (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.skip (.skip (.fork (.demand ((3,12),(7,16))) (.collision (5,6)))))) (.collision (5,6)))) (.collision (0,9))) (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.demand ((3,12),(7,16))) (.collision (0,1)))))))))) (.collision (0,1))) (.collision (4,5))) (.collision (6,7))) (.collision (5,6))) (.collision (5,6))) (.collision (0,9)))) (.collision (0,1)))) (.collision (5,6)))
theorem reqs3_ok_64 : reqs3_64.all (threeReqValid C9NineThree.f64)=true := by decide +kernel
theorem tree3_ok_64 : checkThreeTree C9NineThree.f64 (C9NineThree.data C9NineThree.f64)
    reqs3_64 tree3_64 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f64)))
    (start (C9NineThree.data C9NineThree.f64))=true := by decide +kernel
#print axioms reqs3_ok_64
#print axioms tree3_ok_64
def reqs3_65 : List ThreeReq := [((2,11),(6,15)),((3,12),(7,16))]
def tree3_65 : ThreeRejectTree :=
  (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.fork (.demand ((2,11),(6,15))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (7,8))) (.collision (0,1)))) (.collision (0,1))) (.collision
  (0,1))) (.collision (0,1))))) (.collision (0,1))) (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((2,11),(6,15))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (5,6))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_65 : reqs3_65.all (threeReqValid C9NineThree.f65)=true := by decide +kernel
theorem tree3_ok_65 : checkThreeTree C9NineThree.f65 (C9NineThree.data C9NineThree.f65)
    reqs3_65 tree3_65 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f65)))
    (start (C9NineThree.data C9NineThree.f65))=true := by decide +kernel
#print axioms reqs3_ok_65
#print axioms tree3_ok_65
def threeShard2 : List C9NineThree.Frame := [C9NineThree.f44,C9NineThree.f45,C9NineThree.f46,C9NineThree.f47,C9NineThree.f48,C9NineThree.f49,C9NineThree.f50,C9NineThree.f51,C9NineThree.f52,C9NineThree.f53,C9NineThree.f54,C9NineThree.f55,C9NineThree.f56,C9NineThree.f57,C9NineThree.f58,C9NineThree.f59,C9NineThree.f60,C9NineThree.f61,C9NineThree.f62,C9NineThree.f63,C9NineThree.f64,C9NineThree.f65]
theorem certThreeShard2 (f : C9NineThree.Frame) (h : f∈threeShard2) :
    ∃ reqs c,reqs.all (threeReqValid f)=true ∧
      checkThreeTree f (C9NineThree.data f) reqs c
        (unorderedPairs (List.range (C9NineThree.P f))) (start (C9NineThree.data f))=true := by
  simp only [threeShard2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst f; exact ⟨reqs3_44,tree3_44,reqs3_ok_44,tree3_ok_44⟩
  · subst f; exact ⟨reqs3_45,tree3_45,reqs3_ok_45,tree3_ok_45⟩
  · subst f; exact ⟨reqs3_46,tree3_46,reqs3_ok_46,tree3_ok_46⟩
  · subst f; exact ⟨reqs3_47,tree3_47,reqs3_ok_47,tree3_ok_47⟩
  · subst f; exact ⟨reqs3_48,tree3_48,reqs3_ok_48,tree3_ok_48⟩
  · subst f; exact ⟨reqs3_49,tree3_49,reqs3_ok_49,tree3_ok_49⟩
  · subst f; exact ⟨reqs3_50,tree3_50,reqs3_ok_50,tree3_ok_50⟩
  · subst f; exact ⟨reqs3_51,tree3_51,reqs3_ok_51,tree3_ok_51⟩
  · subst f; exact ⟨reqs3_52,tree3_52,reqs3_ok_52,tree3_ok_52⟩
  · subst f; exact ⟨reqs3_53,tree3_53,reqs3_ok_53,tree3_ok_53⟩
  · subst f; exact ⟨reqs3_54,tree3_54,reqs3_ok_54,tree3_ok_54⟩
  · subst f; exact ⟨reqs3_55,tree3_55,reqs3_ok_55,tree3_ok_55⟩
  · subst f; exact ⟨reqs3_56,tree3_56,reqs3_ok_56,tree3_ok_56⟩
  · subst f; exact ⟨reqs3_57,tree3_57,reqs3_ok_57,tree3_ok_57⟩
  · subst f; exact ⟨reqs3_58,tree3_58,reqs3_ok_58,tree3_ok_58⟩
  · subst f; exact ⟨reqs3_59,tree3_59,reqs3_ok_59,tree3_ok_59⟩
  · subst f; exact ⟨reqs3_60,tree3_60,reqs3_ok_60,tree3_ok_60⟩
  · subst f; exact ⟨reqs3_61,tree3_61,reqs3_ok_61,tree3_ok_61⟩
  · subst f; exact ⟨reqs3_62,tree3_62,reqs3_ok_62,tree3_ok_62⟩
  · subst f; exact ⟨reqs3_63,tree3_63,reqs3_ok_63,tree3_ok_63⟩
  · subst f; exact ⟨reqs3_64,tree3_64,reqs3_ok_64,tree3_ok_64⟩
  · subst f; exact ⟨reqs3_65,tree3_65,reqs3_ok_65,tree3_ok_65⟩
#print axioms certThreeShard2
end C9Collision
