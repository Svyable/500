/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Finite nine-spoke/four-direct-edge static checker. The 73 explicit
frames are an exploratory census, not yet proved complete for actual graphs.
-/
module
public import C9Loss4Model
@[expose] public section
namespace C9NineFour
open C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure Frame where
  direct : List Edge
  shared : List Edge

def parents (f : Frame) : List (List Nat) :=
  (f.shared.map fun e=>[e.1,e.2]) ++
  (List.range 9).flatMap (fun u=>List.replicate
    (2-(neighbours f.direct u).length-(neighbours f.shared u).length) [u])

def P (f : Frame) : Nat := (parents f).length
def Z (f : Frame) : Nat := 14-P f
def budget (f : Frame) : Nat := 16-8*f.shared.length

def baseEdges (f : Frame) : List Edge :=
  ((List.range 9).map fun i=>(i,(i+1)%9)) ++
  ((List.range 9).map fun i=>(i,9+i)) ++
  (f.direct.map fun e=>(9+e.1,9+e.2))

def positiveEdges (f : Frame) : List Edge :=
  (List.range (P f)).flatMap fun u=>((parents f).getD u []).map fun v=>(18+u,9+v)

def core (f : Frame) : Graph :=
  addEdges (List.replicate 32 0) (baseEdges f ++ positiveEdges f)

def raw4 (g : Graph) (j : Nat) : Nat :=
  let reach3 := reach g (bit (18+j)) 3
  (List.range 9).foldl (fun a i =>
    if reach3.testBit i || reach3.testBit ((i+1)%9) then a ||| bit i else a) 0

def data (f : Frame) : Data :=
  let ps := parents f
  let g := core f
  ⟨ps.map List.length, ps.map List.length, ps.map arc2,
    (List.range (P f)).map (raw4 g),g⟩

def ppAllowed (f : Frame) (d : Data) : List Edge :=
  (unorderedPairs (List.range (P f))).filter fun e=>
    decide (ppCost d [e]≤budget f) && !near d.g (18+e.1) (18+e.2) 4

def subsetsOf {α : Type} (xs : List α) (k : Nat) : List (List α) :=
  match xs,k with
  | _,0 => [[]]
  | [],_+1 => []
  | x::rs,k+1 => (subsetsOf rs k).map (fun a=>x::a) ++ subsetsOf rs (k+1)

theorem subsetsOf_complete {α : Type} {s xs : List α} (h : List.Sublist s xs) :
    s∈subsetsOf xs s.length := by
  induction h with
  | slnil => simp [subsetsOf]
  | @cons s xs x h ih =>
    cases s with
    | nil => simp [subsetsOf]
    | cons y ys =>
      simp only [List.length_cons,subsetsOf,List.mem_append]
      exact Or.inr ih
  | @cons_cons s xs x h ih =>
    simp only [List.length_cons,subsetsOf,List.mem_append]
    exact Or.inl (List.mem_map_of_mem ih)

def edgeCost (d : Data) (e : Edge) : Nat :=
  d.q.getD e.1 0*d.ell.getD e.2 0+d.q.getD e.2 0*d.ell.getD e.1 0

private theorem foldAdd (xs : List Nat) (a : Nat) :
    xs.foldl (·+·) a = a+xs.sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem ppCost_cons (d : Data) (e : Edge) (es : List Edge) :
    ppCost d (e::es)=edgeCost d e+ppCost d es := by
  unfold ppCost edgeCost
  simp only [List.map_cons,List.foldl_cons,Nat.zero_add]
  rw [foldAdd,foldAdd,Nat.zero_add]

def subsetsCost (d : Data) (es : List Edge) (B : Nat) : List (List Edge) :=
  match es with
  | [] => [[]]
  | e::xs =>
    if edgeCost d e≤B then
      (subsetsCost d xs (B-edgeCost d e)).map (fun s=>e::s) ++ subsetsCost d xs B
    else subsetsCost d xs B

theorem subsetsCost_complete (d : Data) {pp es : List Edge} (B : Nat)
    (h : List.Sublist pp es) (hc : ppCost d pp≤B) :
    pp∈subsetsCost d es B := by
  induction h generalizing B with
  | slnil => simp [subsetsCost]
  | @cons s xs e h ih =>
    by_cases he : edgeCost d e≤B
    · simp only [subsetsCost,he,ite_true,List.mem_append]
      exact Or.inr (ih B hc)
    · simpa [subsetsCost,he] using ih B hc
  | @cons_cons s xs e h ih =>
    have he : edgeCost d e≤B := by rw [ppCost_cons] at hc; omega
    have hs : ppCost d s≤B-edgeCost d e := by rw [ppCost_cons] at hc; omega
    simp only [subsetsCost,he,ite_true,List.mem_append]
    exact Or.inl (List.mem_map_of_mem (ih _ hs))

def ppChoices (f : Frame) (d : Data) : List (List Edge) :=
  subsetsCost d (ppAllowed f d) (budget f)

theorem ppChoices_complete (f : Frame) (d : Data) (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f d)) (hc : ppCost d pp≤budget f) :
    pp∈ppChoices f d :=
  subsetsCost_complete d _ hsub hc

def prepare (f : Frame) (d : Data) (pp : List Edge) : Option PPData :=
  if decide (ppCost d pp≤budget f) &&
      (List.range (P f)).all (fun u=>decide (d.q.getD u 0+(neighbours pp u).length≤3)) then
    match safeEdges d.g (pp.map (fun e=>(18+e.1,18+e.2))) with
    | none => none
    | some g =>
      if pp.all (ppCover d pp) then
        some ⟨(List.range (P f)).map (fun u=>3-d.q.getD u 0-(neighbours pp u).length),
          pp,g,(List.range (P f)).map fun u=>reach g (bit (18+u)) 3⟩
      else none
  else none

/-- All unlabeled forests with up to three edges on at most six vertices
and degree at most three. Canonical label transfer is a separate obligation. -/
def bbShapes (z b : Nat) : List (List Edge) :=
  match b with
  | 0 => [[]]
  | 1 => [[(0,1)]]
  | 2 => [[(0,1),(0,2)],[(0,1),(2,3)]]
  | 3 => [[(0,1),(0,2),(0,3)],[(0,1),(1,2),(2,3)],[(0,1),(1,2),(3,4)]] ++
       (if 6≤z then [[(0,1),(2,3),(4,5)]] else [])
  | _ => []

def crossDomain (f : Frame) (d : Data) (p : PPData) (k : Nat) : List (List Nat) :=
  let avail := (List.range (P f)).filter (fun u=>decide (0<p.rem.getD u 0))
  (subsets avail k).filter (fun s =>
    (unorderedPairs s).all (fun e=> !(p.near3.getD e.1 0).testBit (18+e.2)) &&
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
  let off := 18+P f
  let bs := bb.map (fun e=>(off+e.1,off+e.2))
  let cs := (List.range (Z f)).flatMap fun b=>
    ((List.range (P f)).filter (fun u=>support ds b u)).map (fun u=>(18+u,off+b))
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
    let off := 18+P f
    let es := baseEdges f ++ positiveEdges f ++
      (p.pp.map fun e=>(18+e.1,18+e.2)) ++ (bb.map fun e=>(off+e.1,off+e.2))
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
  let off := 18+P f
  let pb := (List.range (P f)).flatMap fun u=>
    (List.range (Z f)).map fun b=>(18+u,off+b)
  let bb := (unorderedPairs (List.range (Z f))).map fun e=>(off+e.1,off+e.2)
  addEdges g (pb++bb)

def rejectPP (f : Frame) (d : Data) (pp : List Edge) : Bool :=
  match prepare f d pp with
  | none => true
  | some p =>
    if farKnown (outerUpper f p.g) (baseEdges f) then true
    else if !localCrossOK f d p then true
    else if 4>pp.length+3*f.shared.length then true
    else (bbShapes (Z f) (pp.length+3*f.shared.length-4)).all (rejectShape f d p)

/-- Every possible PP edge and every PB/BB edge are added. Far
mandatory core edges even in this graph rule out the entire frame. -/
def frameUpper (f : Frame) (d : Data) : Graph :=
  let off := 18+P f
  let pp := (ppAllowed f d).map fun e=>(18+e.1,18+e.2)
  let pb := (List.range (P f)).flatMap fun u=>
    (List.range (Z f)).map fun b=>(18+u,off+b)
  let bb := (unorderedPairs (List.range (Z f))).map fun e=>(off+e.1,off+e.2)
  addEdges d.g (pp++pb++bb)

def rejectFrame (f : Frame) : Bool :=
  let d := data f
  if farKnown (frameUpper f d) (baseEdges f) then true
  else (ppChoices f d).all (rejectPP f d)

def f0 : Frame := ⟨[(0,3),(0,5),(1,6),(2,7)],[(4,7),(4,8)]⟩
def f1 : Frame := ⟨[(0,3),(0,5),(1,6),(2,7)],[(4,8)]⟩
def f2 : Frame := ⟨[(0,3),(0,5),(1,6),(4,8)],[(2,7)]⟩
def f3 : Frame := ⟨[(0,3),(0,5),(1,7),(2,6)],[(4,7),(4,8)]⟩
def f4 : Frame := ⟨[(0,3),(0,5),(1,7),(2,6)],[(4,8)]⟩
def f5 : Frame := ⟨[(0,3),(0,5),(1,7),(4,8)],[(2,6)]⟩
def f6 : Frame := ⟨[(0,3),(0,5),(2,7),(4,8)],[(1,6)]⟩
def f7 : Frame := ⟨[(0,3),(0,5),(2,7),(4,8)],[(1,6),(2,6)]⟩
def f8 : Frame := ⟨[(0,3),(0,5),(2,8),(4,7)],[(1,6)]⟩
def f9 : Frame := ⟨[(0,3),(0,5),(2,8),(4,7)],[(1,6),(2,6)]⟩
def f10 : Frame := ⟨[(0,3),(0,6),(1,4),(5,8)],[(2,5),(2,7)]⟩
def f11 : Frame := ⟨[(0,3),(0,6),(1,4),(5,8)],[(2,7)]⟩
def f12 : Frame := ⟨[(0,3),(0,6),(1,4),(5,8)],[(2,7),(4,7)]⟩
def f13 : Frame := ⟨[(0,3),(0,6),(1,5),(2,7)],[(4,7),(4,8)]⟩
def f14 : Frame := ⟨[(0,3),(0,6),(1,5),(2,7)],[(4,8)]⟩
def f15 : Frame := ⟨[(0,3),(0,6),(1,5),(4,8)],[(2,7)]⟩
def f16 : Frame := ⟨[(0,3),(0,6),(1,7),(2,5)],[(4,7),(4,8)]⟩
def f17 : Frame := ⟨[(0,3),(0,6),(1,7),(2,5)],[(4,8)]⟩
def f18 : Frame := ⟨[(0,3),(1,4),(2,6),(5,8)],[(0,5),(2,7)]⟩
def f19 : Frame := ⟨[(0,3),(1,4),(2,6),(5,8)],[(0,7),(2,7)]⟩
def f20 : Frame := ⟨[(0,3),(1,4),(2,6),(5,8)],[(1,7),(3,7)]⟩
def f21 : Frame := ⟨[(0,3),(1,4),(2,6),(5,8)],[(2,7)]⟩
def f22 : Frame := ⟨[(0,3),(1,4),(2,6),(5,8)],[(2,7),(4,7)]⟩
def f23 : Frame := ⟨[(0,3),(1,4),(2,6),(5,8)],[(3,7)]⟩
def f24 : Frame := ⟨[(0,3),(1,4),(2,6),(5,8)],[(3,7),(5,7)]⟩
def f25 : Frame := ⟨[(0,3),(1,4),(2,6),(5,8)],[(3,7),(6,8)]⟩
def f26 : Frame := ⟨[(0,3),(1,5),(2,6),(4,7)],[(0,6),(4,8)]⟩
def f27 : Frame := ⟨[(0,3),(1,5),(2,6),(4,7)],[(1,7),(3,8)]⟩
def f28 : Frame := ⟨[(0,3),(1,5),(2,6),(4,7)],[(1,8),(4,8)]⟩
def f29 : Frame := ⟨[(0,3),(1,5),(2,6),(4,7)],[(2,8),(4,8)]⟩
def f30 : Frame := ⟨[(0,3),(1,5),(2,6),(4,7)],[(3,8)]⟩
def f31 : Frame := ⟨[(0,3),(1,5),(2,6),(4,7)],[(3,8),(5,8)]⟩
def f32 : Frame := ⟨[(0,3),(1,5),(2,6),(4,7)],[(3,8),(6,8)]⟩
def f33 : Frame := ⟨[(0,3),(1,5),(2,6),(4,7)],[(4,8)]⟩
def f34 : Frame := ⟨[(0,3),(1,5),(2,6),(4,8)],[(0,7),(2,7)]⟩
def f35 : Frame := ⟨[(0,3),(1,5),(2,6),(4,8)],[(1,7),(3,7)]⟩
def f36 : Frame := ⟨[(0,3),(1,5),(2,6),(4,8)],[(2,7)]⟩
def f37 : Frame := ⟨[(0,3),(1,5),(2,6),(4,8)],[(2,7),(4,7)]⟩
def f38 : Frame := ⟨[(0,3),(1,5),(2,6),(4,8)],[(3,7)]⟩
def f39 : Frame := ⟨[(0,3),(1,5),(2,6),(4,8)],[(3,7),(5,7)]⟩
def f40 : Frame := ⟨[(0,3),(1,5),(2,6),(4,8)],[(3,7),(6,8)]⟩
def f41 : Frame := ⟨[(0,3),(1,5),(2,7),(4,8)],[(0,6),(2,6)]⟩
def f42 : Frame := ⟨[(0,3),(1,5),(2,7),(4,8)],[(1,6)]⟩
def f43 : Frame := ⟨[(0,3),(1,5),(2,7),(4,8)],[(1,6),(3,6)]⟩
def f44 : Frame := ⟨[(0,3),(1,5),(2,7),(4,8)],[(1,6),(4,7)]⟩
def f45 : Frame := ⟨[(0,3),(1,5),(2,7),(4,8)],[(1,6),(6,8)]⟩
def f46 : Frame := ⟨[(0,3),(1,5),(2,7),(4,8)],[(2,6)]⟩
def f47 : Frame := ⟨[(0,3),(1,5),(2,7),(4,8)],[(2,6),(4,6)]⟩
def f48 : Frame := ⟨[(0,3),(1,5),(2,7),(4,8)],[(2,6),(5,8)]⟩
def f49 : Frame := ⟨[(0,3),(1,6),(2,5),(4,7)],[(0,6),(4,8)]⟩
def f50 : Frame := ⟨[(0,3),(1,6),(2,5),(4,7)],[(1,7),(3,8)]⟩
def f51 : Frame := ⟨[(0,3),(1,6),(2,5),(4,7)],[(1,8),(4,8)]⟩
def f52 : Frame := ⟨[(0,3),(1,6),(2,5),(4,7)],[(2,8),(4,8)]⟩
def f53 : Frame := ⟨[(0,3),(1,6),(2,5),(4,7)],[(3,8)]⟩
def f54 : Frame := ⟨[(0,3),(1,6),(2,5),(4,7)],[(3,8),(5,8)]⟩
def f55 : Frame := ⟨[(0,3),(1,6),(2,5),(4,7)],[(3,8),(6,8)]⟩
def f56 : Frame := ⟨[(0,3),(1,6),(2,5),(4,7)],[(4,8)]⟩
def f57 : Frame := ⟨[(0,3),(1,6),(2,5),(4,8)],[(0,7),(2,7)]⟩
def f58 : Frame := ⟨[(0,3),(1,6),(2,5),(4,8)],[(1,7),(3,7)]⟩
def f59 : Frame := ⟨[(0,3),(1,6),(2,5),(4,8)],[(2,7)]⟩
def f60 : Frame := ⟨[(0,3),(1,6),(2,5),(4,8)],[(2,7),(4,7)]⟩
def f61 : Frame := ⟨[(0,3),(1,6),(2,5),(4,8)],[(2,7),(6,8)]⟩
def f62 : Frame := ⟨[(0,3),(1,6),(2,5),(4,8)],[(3,7)]⟩
def f63 : Frame := ⟨[(0,3),(1,6),(2,5),(4,8)],[(3,7),(5,7)]⟩
def f64 : Frame := ⟨[(0,3),(1,6),(2,5),(4,8)],[(3,7),(6,8)]⟩
def f65 : Frame := ⟨[(0,4),(1,5),(2,6),(3,7)],[(0,6),(3,8)]⟩
def f66 : Frame := ⟨[(0,4),(1,5),(2,6),(3,7)],[(1,7),(4,8)]⟩
def f67 : Frame := ⟨[(0,4),(1,5),(2,6),(3,7)],[(1,8),(3,8)]⟩
def f68 : Frame := ⟨[(0,4),(1,5),(2,6),(3,7)],[(2,8),(4,8)]⟩
def f69 : Frame := ⟨[(0,4),(1,5),(2,6),(3,7)],[(3,8)]⟩
def f70 : Frame := ⟨[(0,4),(1,5),(2,6),(3,7)],[(3,8),(5,8)]⟩
def f71 : Frame := ⟨[(0,4),(1,5),(2,6),(3,7)],[(4,8)]⟩
def f72 : Frame := ⟨[(0,4),(1,5),(2,6),(3,7)],[(4,8),(6,8)]⟩

def frames : List Frame := [f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23,f24,f25,f26,f27,f28,f29,f30,f31,f32,f33,f34,f35,f36,f37,f38,f39,f40,f41,f42,f43,f44,f45,f46,f47,f48,f49,f50,f51,f52,f53,f54,f55,f56,f57,f58,f59,f60,f61,f62,f63,f64,f65,f66,f67,f68,f69,f70,f71,f72]

#print axioms subsetsOf_complete
#print axioms ppCost_cons
#print axioms subsetsCost_complete
#print axioms ppChoices_complete
end C9NineFour
