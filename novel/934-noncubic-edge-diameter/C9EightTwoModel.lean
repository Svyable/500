/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Finite eight-spoke/two-direct-edge static model. Enumerated frames are
exploratory until the native census and necessity transport are established. -/
module
public import C9NineFourModel
@[expose] public section
namespace C9EightTwo
open C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure Frame where
  direct : List Edge
  shared : List Edge

def reps : List Nat := [0,1,2,3,5,6,7,8]
def rep (i : Nat) : Nat := if i=4 then 0 else i
def spoke (r : Nat) : Nat := 9+indexOf reps r
def raw (ps : List Nat) : List Nat := (List.range 9).filter fun i=>ps.contains (rep i)

def parents (f : Frame) : List (List Nat) :=
  (f.shared.map fun e=>[e.1,e.2]) ++
  reps.flatMap (fun u=>List.replicate
    (3-(raw [u]).length-(neighbours f.direct u).length-(neighbours f.shared u).length) [u])

def P (f : Frame) : Nat := (parents f).length
def Z (f : Frame) : Nat := 15-P f
def budget (f : Frame) : Nat :=
  19-4*(f.shared.map fun e=>(raw [e.1,e.2]).length).sum

def baseEdges (f : Frame) : List Edge :=
  ((List.range 9).map fun i=>(i,(i+1)%9)) ++
  ((List.range 9).map fun i=>(i,spoke (rep i))) ++
  (f.direct.map fun e=>(spoke e.1,spoke e.2))

def positiveEdges (f : Frame) : List Edge :=
  (List.range (P f)).flatMap fun u=>((parents f).getD u []).map fun v=>(17+u,spoke v)

def core (f : Frame) : Graph :=
  addEdges (List.replicate 32 0) (baseEdges f ++ positiveEdges f)

def raw4 (g : Graph) (j : Nat) : Nat :=
  let reach3 := reach g (bit (17+j)) 3
  (List.range 9).foldl (fun a i =>
    if reach3.testBit i || reach3.testBit ((i+1)%9) then a ||| bit i else a) 0

def data (f : Frame) : Data :=
  let ps := parents f
  let rs := ps.map raw
  let g := core f
  ⟨ps.map List.length, rs.map List.length, rs.map arc2,
    (List.range (P f)).map (raw4 g),g⟩

def ppAllowed (f : Frame) (d : Data) : List Edge :=
  (unorderedPairs (List.range (P f))).filter fun e=>
    decide (ppCost d [e]≤budget f) && !near d.g (17+e.1) (17+e.2) 4

def ppChoices (f : Frame) (d : Data) : List (List Edge) :=
  C9NineFour.subsetsCost d (ppAllowed f d) (budget f)

theorem ppChoices_complete (f : Frame) (d : Data) (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f d)) (hc : ppCost d pp≤budget f) :
    pp∈ppChoices f d :=
  C9NineFour.subsetsCost_complete d _ hsub hc

def prepare (f : Frame) (d : Data) (pp : List Edge) : Option PPData :=
  if decide (ppCost d pp≤budget f) &&
      (List.range (P f)).all (fun u=>decide (d.q.getD u 0+(neighbours pp u).length≤3)) then
    match safeEdges d.g (pp.map (fun e=>(17+e.1,17+e.2))) with
    | none => none
    | some g =>
      if pp.all (ppCover d pp) then
        some ⟨(List.range (P f)).map (fun u=>3-d.q.getD u 0-(neighbours pp u).length),
          pp,g,(List.range (P f)).map fun u=>reach g (bit (17+u)) 3⟩
      else none
  else none

/-- All labelled BB edge lists of the required size, filtered only by
degree and girth. No canonical shape assumption. -/
def bbShapes (z b : Nat) : List (List Edge) :=
  (C9NineFour.subsetsOf (unorderedPairs (List.range z)) b).filter fun es =>
    (List.range z).all (fun u=>decide ((neighbours es u).length≤3)) &&
      (safeEdges (List.replicate 32 0) es).isSome

theorem bbShapes_complete (z : Nat) (es : List Edge)
    (hsub : List.Sublist es (unorderedPairs (List.range z)))
    (hdegree : (List.range z).all (fun u=>decide ((neighbours es u).length≤3))=true)
    (hsafe : (safeEdges (List.replicate 32 0) es).isSome=true) :
    es∈bbShapes z es.length := by
  simp only [bbShapes,List.mem_filter,Bool.and_eq_true]
  exact ⟨C9NineFour.subsetsOf_complete hsub,hdegree,hsafe⟩

def crossDomain (f : Frame) (d : Data) (p : PPData) (k : Nat) : List (List Nat) :=
  let avail := (List.range (P f)).filter (fun u=>decide (0<p.rem.getD u 0))
  (subsets avail k).filter (fun s =>
    (unorderedPairs s).all (fun e=> !(p.near3.getD e.1 0).testBit (17+e.2)) &&
    crossCover d p s)

def domains (f : Frame) (d : Data) (p : PPData) (bb : List Edge) : List (List (List Nat)) :=
  (List.range (Z f)).map (fun b=>crossDomain f d p (3-(neighbours bb b).length))

def hallNeed (bb : List Edge) (U : List Nat) : Nat :=
  (U.map (fun b=>3-(neighbours bb b).length)).foldl (·+·) 0

def support (ds : List (List (List Nat))) (b u : Nat) : Bool :=
  (ds.getD b []).any (fun s=>s.contains u)

def hallCapacity (f : Frame) (p : PPData) (ds : List (List (List Nat))) (U : List Nat) : Nat :=
  ((List.range (P f)).map fun u=>min (p.rem.getD u 0) (U.filter (fun b=>support ds b u)).length).foldl (·+·) 0

def hasHall (f : Frame) (p : PPData) (bb : List Edge) (ds : List (List (List Nat))) : Bool :=
  ((List.range (Z f)).flatMap fun j=>subsets (List.range (Z f)) (j+1)).any
    (fun U=>decide (hallCapacity f p ds U < hallNeed bb U))

def optimistic (f : Frame) (g : Graph) (bb : List Edge) (ds : List (List (List Nat))) : Graph :=
  let off := 17+P f
  let bs := bb.map (fun e=>(off+e.1,off+e.2))
  let cs := (List.range (Z f)).flatMap fun b=>
    ((List.range (P f)).filter (fun u=>support ds b u)).map (fun u=>(17+u,off+b))
  addEdges g (bs++cs)

def farKnown (g : Graph) (es : List Edge) : Bool :=
  let rs := (List.range 32).map (fun u=>reach g (bit u) 3)
  (unorderedPairs es).any (fun e=>
    let r := rs.getD e.1.1 0 ||| rs.getD e.1.2 0
    !r.testBit e.2.1 && !r.testBit e.2.2)

def rejectShape (f : Frame) (d : Data) (p : PPData) (bb : List Edge) : Bool :=
  let ds := domains f d p bb
  if ds.any List.isEmpty || hasHall f p bb ds then true
  else
    let off := 17+P f
    let es := baseEdges f ++ positiveEdges f ++
      (p.pp.map fun e=>(17+e.1,17+e.2)) ++ (bb.map fun e=>(off+e.1,off+e.2))
    farKnown (optimistic f p.g bb ds) es

/-- Local necessary cross-row support, independent of BB shape. A
positive vertex requiring two distinct blank neighbors must have two
possible rows whose other positive labels are disjoint. -/
def localCrossOK (f : Frame) (d : Data) (p : PPData) : Bool :=
  let rows := (List.range 4).flatMap (crossDomain f d p)
  (List.range (P f)).all (fun u =>
    let r := p.rem.getD u 0
    let eligible := rows.filter (fun s=>s.contains u)
    if r=0 then true else if r=1 then !eligible.isEmpty else
      if r=2 then eligible.any (fun a=>eligible.any (fun b=>
        (removeLabel a u).all (fun v=>!(removeLabel b u).contains v)))
      else false)

/-- Optimistic graph after fixing all PP edges: every possible PB
and BB incidence is added, regardless of its eventual domain. -/
def outerUpper (f : Frame) (g : Graph) : Graph :=
  let off := 17+P f
  let pb := (List.range (P f)).flatMap fun u=>
    (List.range (Z f)).map fun b=>(17+u,off+b)
  let bb := (unorderedPairs (List.range (Z f))).map fun e=>(off+e.1,off+e.2)
  addEdges g (pb++bb)

def rejectPP (f : Frame) (d : Data) (pp : List Edge) : Bool :=
  match prepare f d pp with
  | none => true
  | some p =>
    if farKnown (outerUpper f p.g) (baseEdges f) then true
    else if !localCrossOK f d p then true
    else if 5>pp.length+3*f.shared.length then true
    else (bbShapes (Z f) (pp.length+3*f.shared.length-5)).all (rejectShape f d p)

/-- Every possible PP edge and every PB/BB edge are added. Far
mandatory core edges even in this graph rule out the entire frame. -/
def frameUpper (f : Frame) (d : Data) : Graph :=
  let off := 17+P f
  let pp := (ppAllowed f d).map fun e=>(17+e.1,17+e.2)
  let pb := (List.range (P f)).flatMap fun u=>
    (List.range (Z f)).map fun b=>(17+u,off+b)
  let bb := (unorderedPairs (List.range (Z f))).map fun e=>(off+e.1,off+e.2)
  addEdges d.g (pp++pb++bb)

def rejectFrame (f : Frame) : Bool :=
  let d := data f
  if farKnown (frameUpper f d) (baseEdges f) then true
  else (ppChoices f d).all (rejectPP f d)

def f0 : Frame := ⟨[(1,5),(2,6)],[(1,7),(3,7)]⟩
def f1 : Frame := ⟨[(1,5),(2,6)],[(2,7),(3,7)]⟩
def f2 : Frame := ⟨[(1,5),(2,6)],[(2,7),(3,8)]⟩
def f3 : Frame := ⟨[(1,5),(2,6)],[(2,8),(3,7)]⟩
def f4 : Frame := ⟨[(1,5),(2,6)],[(3,7)]⟩
def f5 : Frame := ⟨[(1,5),(2,6)],[(3,7),(6,8)]⟩
def f6 : Frame := ⟨[(1,5),(2,7)],[(2,6),(3,8)]⟩
def f7 : Frame := ⟨[(1,5),(2,8)],[(2,6),(3,7)]⟩
def f8 : Frame := ⟨[(1,5),(3,6)],[(1,7),(2,7)]⟩
def f9 : Frame := ⟨[(1,5),(3,6)],[(2,7)]⟩
def f10 : Frame := ⟨[(1,5),(3,6)],[(2,7),(2,8)]⟩
def f11 : Frame := ⟨[(1,5),(3,6)],[(2,7),(6,8)]⟩
def f12 : Frame := ⟨[(1,5),(3,7)],[(1,6),(2,7)]⟩
def f13 : Frame := ⟨[(1,5),(3,7)],[(1,7),(2,6)]⟩
def f14 : Frame := ⟨[(1,5),(3,7)],[(2,6)]⟩
def f15 : Frame := ⟨[(1,5),(3,7)],[(2,6),(2,8)]⟩
def f16 : Frame := ⟨[(1,5),(3,7)],[(2,6),(6,8)]⟩
def f17 : Frame := ⟨[(1,5),(3,8)],[(2,6),(2,7)]⟩
def f18 : Frame := ⟨[(1,6),(2,5)],[(1,7),(3,7)]⟩
def f19 : Frame := ⟨[(1,6),(2,5)],[(2,7),(3,7)]⟩
def f20 : Frame := ⟨[(1,6),(2,5)],[(2,7),(3,8)]⟩
def f21 : Frame := ⟨[(1,6),(2,5)],[(2,8),(3,7)]⟩
def f22 : Frame := ⟨[(1,6),(2,5)],[(3,7)]⟩
def f23 : Frame := ⟨[(1,6),(2,5)],[(3,7),(6,8)]⟩
def f24 : Frame := ⟨[(1,6),(2,7)],[(2,5),(3,8)]⟩
def f25 : Frame := ⟨[(1,6),(2,7)],[(3,6),(3,8)]⟩
def f26 : Frame := ⟨[(1,6),(2,7)],[(3,7)]⟩
def f27 : Frame := ⟨[(1,6),(2,7)],[(3,7),(5,8)]⟩
def f28 : Frame := ⟨[(1,6),(2,7)],[(3,8)]⟩
def f29 : Frame := ⟨[(1,6),(2,7)],[(3,8),(5,7)]⟩
def f30 : Frame := ⟨[(1,6),(2,8)],[(2,5),(3,7)]⟩
def f31 : Frame := ⟨[(1,6),(2,8)],[(3,6),(3,7)]⟩
def f32 : Frame := ⟨[(1,6),(2,8)],[(3,7)]⟩
def f33 : Frame := ⟨[(1,6),(2,8)],[(3,7),(5,7)]⟩
def f34 : Frame := ⟨[(1,6),(3,6)],[(2,7)]⟩
def f35 : Frame := ⟨[(1,6),(3,6)],[(2,7),(5,8)]⟩
def f36 : Frame := ⟨[(1,6),(3,7)],[(1,5),(2,7)]⟩
def f37 : Frame := ⟨[(1,6),(3,7)],[(2,6)]⟩
def f38 : Frame := ⟨[(1,6),(3,7)],[(2,6),(3,8)]⟩
def f39 : Frame := ⟨[(1,6),(3,7)],[(2,6),(5,8)]⟩
def f40 : Frame := ⟨[(1,6),(3,7)],[(2,7)]⟩
def f41 : Frame := ⟨[(1,6),(3,7)],[(2,7),(5,8)]⟩
def f42 : Frame := ⟨[(1,6),(3,8)],[(2,5),(2,7)]⟩
def f43 : Frame := ⟨[(1,6),(3,8)],[(2,6),(3,7)]⟩
def f44 : Frame := ⟨[(1,6),(3,8)],[(2,7)]⟩
def f45 : Frame := ⟨[(1,6),(3,8)],[(2,7),(3,6)]⟩
def f46 : Frame := ⟨[(1,6),(3,8)],[(2,7),(5,7)]⟩
def f47 : Frame := ⟨[(1,6),(5,8)],[(2,6),(3,7)]⟩
def f48 : Frame := ⟨[(1,6),(5,8)],[(2,7),(3,7)]⟩
def f49 : Frame := ⟨[(1,7),(2,5)],[(2,6),(3,8)]⟩
def f50 : Frame := ⟨[(1,7),(2,6)],[(2,5),(3,8)]⟩
def f51 : Frame := ⟨[(1,7),(2,6)],[(3,7)]⟩
def f52 : Frame := ⟨[(1,7),(2,6)],[(3,7),(3,8)]⟩
def f53 : Frame := ⟨[(1,7),(2,6)],[(3,7),(5,8)]⟩
def f54 : Frame := ⟨[(1,7),(2,6)],[(3,8)]⟩
def f55 : Frame := ⟨[(1,7),(2,6)],[(3,8),(5,7)]⟩
def f56 : Frame := ⟨[(1,7),(3,6)],[(1,5),(2,6)]⟩
def f57 : Frame := ⟨[(1,7),(3,6)],[(2,6)]⟩
def f58 : Frame := ⟨[(1,7),(3,6)],[(2,6),(5,8)]⟩
def f59 : Frame := ⟨[(1,7),(3,6)],[(2,7)]⟩
def f60 : Frame := ⟨[(1,7),(3,6)],[(2,7),(3,8)]⟩
def f61 : Frame := ⟨[(1,7),(3,6)],[(2,7),(5,8)]⟩
def f62 : Frame := ⟨[(1,7),(3,7)],[(2,6)]⟩
def f63 : Frame := ⟨[(1,7),(3,7)],[(2,6),(5,8)]⟩
def f64 : Frame := ⟨[(1,7),(3,8)],[(2,5),(2,6)]⟩
def f65 : Frame := ⟨[(1,7),(3,8)],[(2,6)]⟩
def f66 : Frame := ⟨[(1,7),(3,8)],[(2,6),(3,6)]⟩
def f67 : Frame := ⟨[(1,7),(3,8)],[(2,6),(5,7)]⟩
def f68 : Frame := ⟨[(1,7),(5,8)],[(2,6),(3,7)]⟩
def f69 : Frame := ⟨[(2,5),(2,7)],[(1,6),(3,8)]⟩
def f70 : Frame := ⟨[(2,5),(2,8)],[(1,6),(3,7)]⟩
def f71 : Frame := ⟨[(2,5),(3,7)],[(1,6)]⟩
def f72 : Frame := ⟨[(2,5),(3,7)],[(1,6),(1,7)]⟩
def f73 : Frame := ⟨[(2,5),(3,7)],[(1,6),(2,8)]⟩
def f74 : Frame := ⟨[(2,5),(3,7)],[(1,6),(6,8)]⟩
def f75 : Frame := ⟨[(2,5),(3,8)],[(1,6),(2,7)]⟩
def f76 : Frame := ⟨[(2,6),(2,8)],[(1,5),(3,7)]⟩
def f77 : Frame := ⟨[(2,6),(3,7)],[(1,5)]⟩
def f78 : Frame := ⟨[(2,6),(3,7)],[(1,5),(1,7)]⟩
def f79 : Frame := ⟨[(2,6),(3,7)],[(1,5),(2,8)]⟩
def f80 : Frame := ⟨[(2,6),(3,7)],[(1,5),(6,8)]⟩
def f81 : Frame := ⟨[(2,6),(3,7)],[(1,6)]⟩
def f82 : Frame := ⟨[(2,6),(3,7)],[(1,6),(5,8)]⟩
def f83 : Frame := ⟨[(2,6),(3,8)],[(1,5),(2,7)]⟩
def f84 : Frame := ⟨[(2,6),(5,8)],[(1,6),(3,7)]⟩
def f85 : Frame := ⟨[(2,7),(3,6)],[(1,5)]⟩
def f86 : Frame := ⟨[(2,7),(3,6)],[(1,5),(1,6)]⟩
def f87 : Frame := ⟨[(2,7),(3,6)],[(1,5),(2,8)]⟩
def f88 : Frame := ⟨[(2,7),(3,6)],[(1,5),(6,8)]⟩
def f89 : Frame := ⟨[(2,7),(3,6)],[(1,6)]⟩
def f90 : Frame := ⟨[(2,7),(3,6)],[(1,6),(5,8)]⟩
def f91 : Frame := ⟨[(2,7),(3,8)],[(1,5),(2,6)]⟩
def f92 : Frame := ⟨[(2,7),(3,8)],[(1,6)]⟩
def f93 : Frame := ⟨[(2,7),(3,8)],[(1,6),(2,5)]⟩
def f94 : Frame := ⟨[(2,7),(3,8)],[(1,6),(2,6)]⟩
def f95 : Frame := ⟨[(2,7),(3,8)],[(1,6),(3,6)]⟩
def f96 : Frame := ⟨[(2,7),(3,8)],[(1,6),(5,7)]⟩
def f97 : Frame := ⟨[(2,7),(5,8)],[(1,6),(3,7)]⟩
def f98 : Frame := ⟨[(2,8),(3,6)],[(1,5),(2,7)]⟩
def f99 : Frame := ⟨[(2,8),(3,7)],[(1,5),(2,6)]⟩
def f100 : Frame := ⟨[(2,8),(3,7)],[(1,6)]⟩
def f101 : Frame := ⟨[(2,8),(3,7)],[(1,6),(2,5)]⟩
def f102 : Frame := ⟨[(2,8),(3,7)],[(1,6),(2,6)]⟩
def f103 : Frame := ⟨[(2,8),(3,7)],[(1,6),(3,6)]⟩
def f104 : Frame := ⟨[(2,8),(3,7)],[(1,6),(5,7)]⟩
def f105 : Frame := ⟨[(3,6),(5,8)],[(1,6),(2,7)]⟩
def f106 : Frame := ⟨[(3,7),(5,8)],[(1,6),(2,6)]⟩
def f107 : Frame := ⟨[(3,7),(5,8)],[(1,6),(2,7)]⟩

def frames : List Frame := [f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23,f24,f25,f26,f27,f28,f29,f30,f31,f32,f33,f34,f35,f36,f37,f38,f39,f40,f41,f42,f43,f44,f45,f46,f47,f48,f49,f50,f51,f52,f53,f54,f55,f56,f57,f58,f59,f60,f61,f62,f63,f64,f65,f66,f67,f68,f69,f70,f71,f72,f73,f74,f75,f76,f77,f78,f79,f80,f81,f82,f83,f84,f85,f86,f87,f88,f89,f90,f91,f92,f93,f94,f95,f96,f97,f98,f99,f100,f101,f102,f103,f104,f105,f106,f107]
#print axioms ppChoices_complete
#print axioms bbShapes_complete
end C9EightTwo
