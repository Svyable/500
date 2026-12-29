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
def reqs3_296 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((6,15),(9,12)),((10,15),(13,17))]
def tree3_296 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (0,1))) (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))))) (.collision (0,1))))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1)))) (.collision (1,2))) (.collision (1,2))))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_296 : reqs3_296.all (threeReqValid C9NineThree.f296)=true := by decide +kernel
theorem tree3_ok_296 : checkThreeTree C9NineThree.f296 (C9NineThree.data C9NineThree.f296)
    reqs3_296 tree3_296 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f296)))
    (start (C9NineThree.data C9NineThree.f296))=true := by decide +kernel
#print axioms reqs3_ok_296
#print axioms tree3_ok_296
def reqs3_297 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((6,15),(9,12)),((10,15),(13,17))]
def tree3_297 : ThreeRejectTree :=
  (.collision (19,13))
theorem reqs3_ok_297 : reqs3_297.all (threeReqValid C9NineThree.f297)=true := by decide +kernel
theorem tree3_ok_297 : checkThreeTree C9NineThree.f297 (C9NineThree.data C9NineThree.f297)
    reqs3_297 tree3_297 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f297)))
    (start (C9NineThree.data C9NineThree.f297))=true := by decide +kernel
#print axioms reqs3_ok_297
#print axioms tree3_ok_297
def reqs3_298 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((6,15),(9,12)),((10,15),(13,17))]
def tree3_298 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((0,9),(5,14))) (.collision (0,1)))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1)))))
theorem reqs3_ok_298 : reqs3_298.all (threeReqValid C9NineThree.f298)=true := by decide +kernel
theorem tree3_ok_298 : checkThreeTree C9NineThree.f298 (C9NineThree.data C9NineThree.f298)
    reqs3_298 tree3_298 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f298)))
    (start (C9NineThree.data C9NineThree.f298))=true := by decide +kernel
#print axioms reqs3_ok_298
#print axioms tree3_ok_298
def reqs3_299 : List ThreeReq := [((0,9),(5,14)),((2,11),(7,16)),((6,15),(9,12)),((10,15),(13,17))]
def tree3_299 : ThreeRejectTree :=
  (.collision (1,10))
theorem reqs3_ok_299 : reqs3_299.all (threeReqValid C9NineThree.f299)=true := by decide +kernel
theorem tree3_ok_299 : checkThreeTree C9NineThree.f299 (C9NineThree.data C9NineThree.f299)
    reqs3_299 tree3_299 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f299)))
    (start (C9NineThree.data C9NineThree.f299))=true := by decide +kernel
#print axioms reqs3_ok_299
#print axioms tree3_ok_299
def reqs3_300 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((6,15),(9,12)),((10,15),(13,17))]
def tree3_300 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((10,15),(13,17))) (.collision (6,15)))) (.skip (.fork (.demand ((10,15),(13,17))) (.collision (0,1))))) (.collision (5,6))) (.collision (5,6)))) (.skip (.fork (.skip (.fork (.skip (.fork (.demand ((10,15),(13,17))) (.collision (6,7)))) (.collision (8,0)))) (.collision (4,5))))) (.collision (6,15)))
  (.fork (.fork (.skip (.skip (.skip (.skip (.skip (.fork (.demand ((10,15),(13,17))) (.collision (4,5)))))))) (.collision (3,4))) (.collision (3,4)))))))) (.skip (.fork (.demand ((6,15),(9,12))) (.skip (.demand ((3,12),(7,16))))))) (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((10,15),(13,17))) (.collision (0,1)))) (.collision (0,1))) (.collision (5,6))) (.collision (0,1)))) (.skip (.fork (.skip (.fork (.skip (.fork (.demand ((10,15),(13,17))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))))) (.collision (6,15))) (.fork (.fork (.skip (.skip (.skip (.skip (.skip (.fork (.demand ((10,15),(13,17))) (.collision (0,1)))))))) (.collision
  (3,4))) (.collision (3,4)))))))) (.skip (.fork (.demand ((6,15),(9,12))) (.collision (3,4))))))) (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2))))) (.collision (1,10))))) (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.skip (.skip (.fork (.fork (.skip (.skip (.skip (.skip (.skip (.fork (.demand ((10,15),(13,17))) (.collision (0,1)))))))) (.skip (.skip (.skip (.skip (.skip (.fork (.demand ((10,15),(13,17))) (.collision (0,1))))))))) (.collision (6,15)))))))) (.skip (.fork (.demand ((6,15),(9,12))) (.collision (3,4))))) (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.skip (.fork (.demand ((6,15),(9,12)))
  (.collision (0,1))))))) (.collision (1,2)))) (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((10,15),(13,17))) (.collision (6,15)))) (.skip (.fork (.demand ((10,15),(13,17))) (.collision (0,1))))) (.collision (5,6))) (.collision (5,6)))) (.collision (2,3))) (.collision (2,3))) (.collision (3,4))))))) (.collision (2,3))))) (.collision (1,10))) (.skip (.skip (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2)))))))) (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (2,3))) (.fork (.skip (.fork (.demand
  ((6,15),(9,12))) (.collision (0,1)))) (.collision (1,2))))) (.collision (1,2))) (.collision (1,2))) (.collision (2,3)))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (8,0))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (2,3))))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.skip (.demand ((3,12),(7,16)))))) (.skip (.fork (.demand ((6,15),(9,12))) (.skip (.demand ((3,12),(7,16))))))) (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1))))
  (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1))))))) (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1))))) (.collision (0,1))))) (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1))))) (.collision (0,1)))) (.collision (0,1)))) (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.skip (.demand ((3,12),(7,16)))))) (.collision (2,3))))) (.collision (1,10))) (.skip (.skip (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (1,2)))))))) (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand
  ((6,15),(9,12))) (.collision (0,1)))) (.collision (2,3))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (2,3)))))) (.collision (1,10)))) (.fork (.demand ((0,9),(5,14))) (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((10,15),(13,17))) (.collision (0,1)))) (.collision (0,1))) (.collision (4,5))) (.collision (0,1)))) (.collision (3,4))) (.collision (0,1))))))))) (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1))))))) (.skip (.fork (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1))))) (.collision (0,1))))) (.fork (.skip (.fork
  (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1))))) (.collision (0,1)))) (.collision (0,1)))) (.skip (.fork (.skip (.skip (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1))))))) (.collision (0,1))))) (.fork (.fork (.fork (.skip (.fork (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1))))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))))))))) (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1))))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1)))))))) (.skip (.demand ((0,9),(5,14)))))))
  (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((10,15),(13,17))) (.collision (0,1)))) (.collision (0,1))) (.collision (5,6))) (.collision (0,1)))) (.collision (6,7))) (.collision (6,7))) (.collision (8,0))))))) (.skip (.fork (.demand ((6,15),(9,12))) (.collision (3,4))))))) (.skip (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))))))) (.fork (.skip (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1))))
  (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1))))))) (.collision (0,1)))) (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((10,15),(13,17))) (.collision (0,1)))) (.collision (0,1))) (.collision (5,6))) (.collision (0,1)))) (.collision (2,3))) (.collision (1,2))) (.collision (2,3))))))) (.collision (2,3))))) (.collision (1,2))) (.collision (1,2)))) (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (1,2))))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2)))) (.collision (0,1))) (.collision (7,8))) (.collision (0,1)))) (.collision (8,0))))
  (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.collision (0,1))) (.collision (0,1))))))) (.collision (6,15))) (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.collision (5,6))))) (.skip (.fork (.demand ((6,15),(9,12))) (.collision (3,4))))) (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1))))))) (.collision (1,2)))) (.skip (.fork (.skip (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2))))) (.collision (1,2))))) (.collision (1,2))) (.collision (0,1)))) (.collision
  (0,1)))) (.fork (.demand ((0,9),(5,14))) (.collision (5,14))))) (.skip (.fork (.skip (.demand ((0,9),(5,14)))) (.collision (1,2))))))))) (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.skip (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((10,15),(13,17))) (.collision (6,7)))) (.collision (8,0))) (.collision (5,6))) (.collision (4,5))))) (.collision (2,3))) (.collision (3,4))))))) (.collision (2,3))) (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.skip (.fork (.fork (.skip (.skip (.fork
  (.fork (.fork (.skip (.fork (.demand ((10,15),(13,17))) (.collision (0,1)))) (.collision (0,1))) (.collision (3,4))) (.collision (0,1))))) (.collision (1,2))) (.collision (2,3))))))) (.collision (2,3))))) (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2))))) (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2))))) (.skip (.fork (.fork (.skip (.fork (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2))))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2))))) (.collision (8,0))) (.skip (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand
  ((6,15),(9,12))) (.skip (.demand ((3,12),(7,16)))))) (.collision (2,3))) (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (2,3))))) (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (1,2))) (.collision (0,1))))) (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1))))) (.skip (.fork (.fork (.skip (.fork (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1))))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))))) (.collision (1,10)))) (.fork (.demand ((0,9),(5,14))) (.collision (3,4))))) (.skip (.skip (.fork (.demand ((0,9),(5,14))) (.collision (1,2))))))))))) (.skip (.skip (.skip (.skip
  (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (2,3))) (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (1,2))))) (.collision (1,2))) (.collision (1,2))) (.collision (2,3)))) (.collision (0,1))) (.collision (9,12))) (.collision (0,1)))) (.fork (.demand ((0,9),(5,14))) (.collision (3,4))))) (.collision (1,2)))))))))) (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.collision (0,1))) (.collision (0,1))))))))))))) (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip
  (.fork (.fork (.demand ((0,9),(5,14))) (.collision (1,10))) (.collision (8,0)))) (.collision (0,1))) (.collision (0,1)))) (.collision (5,6))) (.collision (5,6))) (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.collision (1,10))) (.collision (0,1)))) (.collision (0,1)))))))) (.skip (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))))))))) (.collision (0,1)))) (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12)))
  (.collision (1,10)))) (.skip (.fork (.demand ((6,15),(9,12))) (.collision (5,6))))) (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1))))))) (.collision (1,10))) (.collision (1,10))) (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,10)))) (.collision (2,3))))) (.collision (1,2))) (.collision (1,2)))) (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2)))) (.collision (0,1)))) (.collision (0,1)))) (.fork (.demand ((0,9),(5,14))) (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork
  (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1))))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))))))) (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.collision (0,1))) (.collision (0,1))))) (.collision (6,7)))) (.collision (5,6))) (.collision (5,6))) (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (5,6)))) (.collision (2,3))) (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (1,2))))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1)))) (.collision
  (8,0)))) (.collision (1,2)))))))) (.skip (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2)))) (.collision (0,1)))) (.collision (0,1)))) (.fork (.demand ((0,9),(5,14))) (.collision (0,1))))) (.collision (0,1)))))))))) (.collision (0,1))))))) (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork
  (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,10)))) (.collision (3,4))) (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (0,1))))) (.collision (1,10))) (.collision (1,10))) (.collision (1,2))) (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1)))) (.collision (0,1)))) (.skip (.fork
  (.fork (.demand ((0,9),(5,14))) (.collision (0,1))) (.collision (0,1))))) (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))))) (.collision (5,6))) (.collision (5,6))) (.collision (1,2))) (.skip (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.collision (3,4))) (.collision (0,1)))) (.collision (0,1)))))))))) (.collision (0,1)))))))) (.skip (.skip (.skip (.skip (.skip (.fork
  (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.collision (1,10))) (.collision (3,12)))) (.collision (0,1))) (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))))) (.collision (1,2))) (.collision (5,6))) (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.collision (3,4))) (.collision (0,1)))) (.collision (0,1)))))))) (.collision (0,1)))) (.collision (0,1))))))))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2)))
theorem reqs3_ok_300 : reqs3_300.all (threeReqValid C9NineThree.f300)=true := by decide +kernel
theorem tree3_ok_300 : checkThreeTree C9NineThree.f300 (C9NineThree.data C9NineThree.f300)
    reqs3_300 tree3_300 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f300)))
    (start (C9NineThree.data C9NineThree.f300))=true := by decide +kernel
#print axioms reqs3_ok_300
#print axioms tree3_ok_300
def reqs3_301 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((6,15),(9,12)),((10,15),(13,17))]
def tree3_301 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1)))) (.collision (8,0))))) (.collision (0,1))) (.collision (1,2)))) (.collision (0,1))) (.collision (0,1)))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1)))) (.collision (1,2))))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_301 : reqs3_301.all (threeReqValid C9NineThree.f301)=true := by decide +kernel
theorem tree3_ok_301 : checkThreeTree C9NineThree.f301 (C9NineThree.data C9NineThree.f301)
    reqs3_301 tree3_301 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f301)))
    (start (C9NineThree.data C9NineThree.f301))=true := by decide +kernel
#print axioms reqs3_ok_301
#print axioms tree3_ok_301
def reqs3_302 : List ThreeReq := [((3,12),(7,16)),((6,15),(9,12)),((10,15),(13,17))]
def tree3_302 : ThreeRejectTree :=
  (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.collision (5,6))) (.collision (4,5))) (.collision (3,4))) (.collision (1,2)))) (.skip (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.collision (5,6))) (.collision (3,4))) (.collision (2,3))) (.collision (1,2)))))) (.collision (5,6))) (.collision (3,4)))) (.collision (0,1))) (.collision (1,2))) (.collision (5,6))) (.collision (5,6)))) (.collision (3,4))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1)))
theorem reqs3_ok_302 : reqs3_302.all (threeReqValid C9NineThree.f302)=true := by decide +kernel
theorem tree3_ok_302 : checkThreeTree C9NineThree.f302 (C9NineThree.data C9NineThree.f302)
    reqs3_302 tree3_302 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f302)))
    (start (C9NineThree.data C9NineThree.f302))=true := by decide +kernel
#print axioms reqs3_ok_302
#print axioms tree3_ok_302
def reqs3_303 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((10,15),(13,17))]
def tree3_303 : ThreeRejectTree :=
  (.collision (10,15))
theorem reqs3_ok_303 : reqs3_303.all (threeReqValid C9NineThree.f303)=true := by decide +kernel
theorem tree3_ok_303 : checkThreeTree C9NineThree.f303 (C9NineThree.data C9NineThree.f303)
    reqs3_303 tree3_303 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f303)))
    (start (C9NineThree.data C9NineThree.f303))=true := by decide +kernel
#print axioms reqs3_ok_303
#print axioms tree3_ok_303
def reqs3_304 : List ThreeReq := [((0,9),(5,14)),((6,15),(9,12)),((10,15),(13,17))]
def tree3_304 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.fork (.demand ((0,9),(5,14))) (.collision (0,9)))) (.fork (.fork (.demand ((0,9),(5,14))) (.collision (0,1))) (.collision (0,1)))) (.collision (7,8))) (.collision (6,7))) (.skip (.skip (.fork (.fork (.skip (.demand ((0,9),(5,14)))) (.collision (8,0))) (.collision (2,3)))))) (.collision (3,12))))) (.collision (7,8))) (.collision (6,7))) (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.collision (9,12)))
  (.fork (.demand ((0,9),(5,14))) (.collision (0,1)))) (.collision (1,2))) (.collision (6,7))) (.collision (5,6)))) (.collision (2,3)))))))) (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (2,3))) (.collision (1,2))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))))))))))) (.collision (0,1)))) (.collision (8,0))))) (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (3,4))) (.collision (5,6)))
  (.collision (3,4))) (.collision (2,3))))) (.collision (7,8))) (.collision (1,2))) (.collision (4,5))) (.collision (1,2)))) (.collision (0,1)))))))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_304 : reqs3_304.all (threeReqValid C9NineThree.f304)=true := by decide +kernel
theorem tree3_ok_304 : checkThreeTree C9NineThree.f304 (C9NineThree.data C9NineThree.f304)
    reqs3_304 tree3_304 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f304)))
    (start (C9NineThree.data C9NineThree.f304))=true := by decide +kernel
#print axioms reqs3_ok_304
#print axioms tree3_ok_304
def reqs3_305 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((6,15),(9,12)),((10,15),(13,17))]
def tree3_305 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.collision (7,8))) (.collision (0,1))) (.collision (3,4)))) (.collision (0,1))))) (.collision (6,15))) (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.collision (7,8))) (.collision (0,1))) (.collision (2,3)))) (.collision (0,1))))))) (.collision (3,4)))) (.collision (0,1))) (.collision (0,1))) (.collision (8,0))))) (.collision (3,4))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_305 : reqs3_305.all (threeReqValid C9NineThree.f305)=true := by decide +kernel
theorem tree3_ok_305 : checkThreeTree C9NineThree.f305 (C9NineThree.data C9NineThree.f305)
    reqs3_305 tree3_305 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f305)))
    (start (C9NineThree.data C9NineThree.f305))=true := by decide +kernel
#print axioms reqs3_ok_305
#print axioms tree3_ok_305
def reqs3_306 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((6,15),(9,12))]
def tree3_306 : ThreeRejectTree :=
  (.collision (6,15))
theorem reqs3_ok_306 : reqs3_306.all (threeReqValid C9NineThree.f306)=true := by decide +kernel
theorem tree3_ok_306 : checkThreeTree C9NineThree.f306 (C9NineThree.data C9NineThree.f306)
    reqs3_306 tree3_306 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f306)))
    (start (C9NineThree.data C9NineThree.f306))=true := by decide +kernel
#print axioms reqs3_ok_306
#print axioms tree3_ok_306
def reqs3_307 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((6,15),(9,12)),((10,15),(13,17))]
def tree3_307 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (20,13)))) (.collision (7,8))) (.collision (7,8))) (.collision (5,6))) (.collision (5,6))) (.skip (.skip (.skip (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.skip (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2)))) (.collision (0,1))) (.collision (0,1))))) (.collision (1,2)))) (.collision (5,6))) (.collision (3,4))))) (.collision (2,3)))))))) (.collision (8,0)))) (.collision (8,0))))) (.skip (.skip
  (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (2,3)))) (.collision (0,1))) (.collision (6,7))) (.collision (1,2))) (.collision (4,5))) (.collision (0,1)))) (.collision (0,1)))))))) (.collision (1,2))) (.collision (0,1))) (.collision (4,5))) (.collision (1,2)))
theorem reqs3_ok_307 : reqs3_307.all (threeReqValid C9NineThree.f307)=true := by decide +kernel
theorem tree3_ok_307 : checkThreeTree C9NineThree.f307 (C9NineThree.data C9NineThree.f307)
    reqs3_307 tree3_307 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f307)))
    (start (C9NineThree.data C9NineThree.f307))=true := by decide +kernel
#print axioms reqs3_ok_307
#print axioms tree3_ok_307
def reqs3_308 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((6,15),(9,12)),((10,15),(13,17))]
def tree3_308 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.collision (5,6))) (.collision (6,7))) (.collision (5,6))) (.collision (5,6))) (.skip (.skip (.skip (.fork (.demand ((0,9),(5,14))) (.collision (5,6)))))))) (.skip (.skip (.skip (.skip (.skip (.skip (.demand ((0,9),(5,14))))))))))) (.collision (5,6)))) (.collision (4,5))) (.collision (5,6))) (.collision (1,2))) (.collision (0,1)))))
theorem reqs3_ok_308 : reqs3_308.all (threeReqValid C9NineThree.f308)=true := by decide +kernel
theorem tree3_ok_308 : checkThreeTree C9NineThree.f308 (C9NineThree.data C9NineThree.f308)
    reqs3_308 tree3_308 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f308)))
    (start (C9NineThree.data C9NineThree.f308))=true := by decide +kernel
#print axioms reqs3_ok_308
#print axioms tree3_ok_308
def reqs3_309 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((6,15),(9,12)),((10,15),(13,17))]
def tree3_309 : ThreeRejectTree :=
  (.collision (5,14))
theorem reqs3_ok_309 : reqs3_309.all (threeReqValid C9NineThree.f309)=true := by decide +kernel
theorem tree3_ok_309 : checkThreeTree C9NineThree.f309 (C9NineThree.data C9NineThree.f309)
    reqs3_309 tree3_309 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f309)))
    (start (C9NineThree.data C9NineThree.f309))=true := by decide +kernel
#print axioms reqs3_ok_309
#print axioms tree3_ok_309
def reqs3_310 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((6,15),(9,12))]
def tree3_310 : ThreeRejectTree :=
  (.collision (6,15))
theorem reqs3_ok_310 : reqs3_310.all (threeReqValid C9NineThree.f310)=true := by decide +kernel
theorem tree3_ok_310 : checkThreeTree C9NineThree.f310 (C9NineThree.data C9NineThree.f310)
    reqs3_310 tree3_310 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f310)))
    (start (C9NineThree.data C9NineThree.f310))=true := by decide +kernel
#print axioms reqs3_ok_310
#print axioms tree3_ok_310
def reqs3_311 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((4,13),(10,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_311 : ThreeRejectTree :=
  (.fork (.skip (.fork (.skip (.fork (.demand ((0,9),(5,14))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1)))
theorem reqs3_ok_311 : reqs3_311.all (threeReqValid C9NineThree.f311)=true := by decide +kernel
theorem tree3_ok_311 : checkThreeTree C9NineThree.f311 (C9NineThree.data C9NineThree.f311)
    reqs3_311 tree3_311 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f311)))
    (start (C9NineThree.data C9NineThree.f311))=true := by decide +kernel
#print axioms reqs3_ok_311
#print axioms tree3_ok_311
def reqs3_312 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((4,13),(10,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_312 : ThreeRejectTree :=
  (.fork (.skip (.fork (.skip (.fork (.demand ((0,9),(5,14))) (.collision (2,3)))) (.collision (0,1)))) (.collision (0,1)))
theorem reqs3_ok_312 : reqs3_312.all (threeReqValid C9NineThree.f312)=true := by decide +kernel
theorem tree3_ok_312 : checkThreeTree C9NineThree.f312 (C9NineThree.data C9NineThree.f312)
    reqs3_312 tree3_312 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f312)))
    (start (C9NineThree.data C9NineThree.f312))=true := by decide +kernel
#print axioms reqs3_ok_312
#print axioms tree3_ok_312
def reqs3_313 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((4,13),(10,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_313 : ThreeRejectTree :=
  (.collision (8,0))
theorem reqs3_ok_313 : reqs3_313.all (threeReqValid C9NineThree.f313)=true := by decide +kernel
theorem tree3_ok_313 : checkThreeTree C9NineThree.f313 (C9NineThree.data C9NineThree.f313)
    reqs3_313 tree3_313 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f313)))
    (start (C9NineThree.data C9NineThree.f313))=true := by decide +kernel
#print axioms reqs3_ok_313
#print axioms tree3_ok_313
def reqs3_314 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((4,13),(10,16)),((8,17),(11,14))]
def tree3_314 : ThreeRejectTree :=
  (.collision (0,1))
theorem reqs3_ok_314 : reqs3_314.all (threeReqValid C9NineThree.f314)=true := by decide +kernel
theorem tree3_ok_314 : checkThreeTree C9NineThree.f314 (C9NineThree.data C9NineThree.f314)
    reqs3_314 tree3_314 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f314)))
    (start (C9NineThree.data C9NineThree.f314))=true := by decide +kernel
#print axioms reqs3_ok_314
#print axioms tree3_ok_314
def reqs3_315 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((4,13),(10,16)),((8,17),(11,14))]
def tree3_315 : ThreeRejectTree :=
  (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.collision (5,6))) (.collision (0,9)))) (.collision (0,1))) (.collision (0,1))))
theorem reqs3_ok_315 : reqs3_315.all (threeReqValid C9NineThree.f315)=true := by decide +kernel
theorem tree3_ok_315 : checkThreeTree C9NineThree.f315 (C9NineThree.data C9NineThree.f315)
    reqs3_315 tree3_315 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f315)))
    (start (C9NineThree.data C9NineThree.f315))=true := by decide +kernel
#print axioms reqs3_ok_315
#print axioms tree3_ok_315
def reqs3_316 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((4,13),(10,16)),((8,17),(11,14))]
def tree3_316 : ThreeRejectTree :=
  (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.collision (6,7))) (.collision (2,3))) (.collision (2,3))) (.collision (1,2)))) (.collision (2,3))) (.collision (0,1)))) (.collision (1,2))) (.skip (.skip (.skip (.fork (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2)))) (.collision (2,3))))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))
theorem reqs3_ok_316 : reqs3_316.all (threeReqValid C9NineThree.f316)=true := by decide +kernel
theorem tree3_ok_316 : checkThreeTree C9NineThree.f316 (C9NineThree.data C9NineThree.f316)
    reqs3_316 tree3_316 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f316)))
    (start (C9NineThree.data C9NineThree.f316))=true := by decide +kernel
#print axioms reqs3_ok_316
#print axioms tree3_ok_316
def reqs3_317 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((4,13),(10,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_317 : ThreeRejectTree :=
  (.collision (3,4))
theorem reqs3_ok_317 : reqs3_317.all (threeReqValid C9NineThree.f317)=true := by decide +kernel
theorem tree3_ok_317 : checkThreeTree C9NineThree.f317 (C9NineThree.data C9NineThree.f317)
    reqs3_317 tree3_317 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f317)))
    (start (C9NineThree.data C9NineThree.f317))=true := by decide +kernel
#print axioms reqs3_ok_317
#print axioms tree3_ok_317
def threeShard19 : List C9NineThree.Frame := [C9NineThree.f296,C9NineThree.f297,C9NineThree.f298,C9NineThree.f299,C9NineThree.f300,C9NineThree.f301,C9NineThree.f302,C9NineThree.f303,C9NineThree.f304,C9NineThree.f305,C9NineThree.f306,C9NineThree.f307,C9NineThree.f308,C9NineThree.f309,C9NineThree.f310,C9NineThree.f311,C9NineThree.f312,C9NineThree.f313,C9NineThree.f314,C9NineThree.f315,C9NineThree.f316,C9NineThree.f317]
theorem certThreeShard19 (f : C9NineThree.Frame) (h : f∈threeShard19) :
    ∃ reqs c,reqs.all (threeReqValid f)=true ∧
      checkThreeTree f (C9NineThree.data f) reqs c
        (unorderedPairs (List.range (C9NineThree.P f))) (start (C9NineThree.data f))=true := by
  simp only [threeShard19,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst f; exact ⟨reqs3_296,tree3_296,reqs3_ok_296,tree3_ok_296⟩
  · subst f; exact ⟨reqs3_297,tree3_297,reqs3_ok_297,tree3_ok_297⟩
  · subst f; exact ⟨reqs3_298,tree3_298,reqs3_ok_298,tree3_ok_298⟩
  · subst f; exact ⟨reqs3_299,tree3_299,reqs3_ok_299,tree3_ok_299⟩
  · subst f; exact ⟨reqs3_300,tree3_300,reqs3_ok_300,tree3_ok_300⟩
  · subst f; exact ⟨reqs3_301,tree3_301,reqs3_ok_301,tree3_ok_301⟩
  · subst f; exact ⟨reqs3_302,tree3_302,reqs3_ok_302,tree3_ok_302⟩
  · subst f; exact ⟨reqs3_303,tree3_303,reqs3_ok_303,tree3_ok_303⟩
  · subst f; exact ⟨reqs3_304,tree3_304,reqs3_ok_304,tree3_ok_304⟩
  · subst f; exact ⟨reqs3_305,tree3_305,reqs3_ok_305,tree3_ok_305⟩
  · subst f; exact ⟨reqs3_306,tree3_306,reqs3_ok_306,tree3_ok_306⟩
  · subst f; exact ⟨reqs3_307,tree3_307,reqs3_ok_307,tree3_ok_307⟩
  · subst f; exact ⟨reqs3_308,tree3_308,reqs3_ok_308,tree3_ok_308⟩
  · subst f; exact ⟨reqs3_309,tree3_309,reqs3_ok_309,tree3_ok_309⟩
  · subst f; exact ⟨reqs3_310,tree3_310,reqs3_ok_310,tree3_ok_310⟩
  · subst f; exact ⟨reqs3_311,tree3_311,reqs3_ok_311,tree3_ok_311⟩
  · subst f; exact ⟨reqs3_312,tree3_312,reqs3_ok_312,tree3_ok_312⟩
  · subst f; exact ⟨reqs3_313,tree3_313,reqs3_ok_313,tree3_ok_313⟩
  · subst f; exact ⟨reqs3_314,tree3_314,reqs3_ok_314,tree3_ok_314⟩
  · subst f; exact ⟨reqs3_315,tree3_315,reqs3_ok_315,tree3_ok_315⟩
  · subst f; exact ⟨reqs3_316,tree3_316,reqs3_ok_316,tree3_ok_316⟩
  · subst f; exact ⟨reqs3_317,tree3_317,reqs3_ok_317,tree3_ok_317⟩
#print axioms certThreeShard19
end C9Collision
