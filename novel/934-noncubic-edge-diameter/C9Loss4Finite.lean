/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Finite local-clause certificate, not a native graph correspondence or h(4,3) closure.
-/
module
public import Std
@[expose] public section

namespace C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Edge := Nat × Nat
abbrev Graph := List Nat

structure Frame where
  double : List Nat
  shared : List (List Nat)

structure Completion where
  pp : List Edge
  bbPath : Bool
  cross : List (List Nat)

def rep (f : Frame) (i : Nat) : Nat :=
  if f.double.contains i then min i ((i+4)%9)
  else if f.double.contains ((i+5)%9) then min i ((i+5)%9)
  else i

def labels (f : Frame) : List Nat := (List.range 9).filter (fun i => rep f i == i)

def rawLabels (f : Frame) (ps : List Nat) : List Nat :=
  (List.range 9).filter (fun i => ps.contains (rep f i))

def parents (f : Frame) : List (List Nat) :=
  f.shared ++ (labels f).flatMap (fun r =>
    List.replicate (3 - (rawLabels f [r]).length -
      (f.shared.filter (fun ps => ps.contains r)).length) [r])

def bit (i : Nat) : Nat := 1 <<< i

def addEdge (g : Graph) (u v : Nat) : Graph :=
  (g.set u (g.getD u 0 ||| bit v)).set v (g.getD v 0 ||| bit u)

def addEdges (g : Graph) (es : List Edge) : Graph :=
  es.foldl (fun a e => addEdge a e.1 e.2) g

def indexOf (xs : List Nat) (x : Nat) : Nat :=
  (xs.takeWhile (fun y => y != x)).length

def core (f : Frame) : Graph :=
  let cyc := (List.range 9).map (fun i => (i,(i+1)%9))
  let spokes := (List.range 9).map (fun i => (i,9+indexOf (labels f) (rep f i)))
  let children := (List.range 10).flatMap (fun u =>
    ((parents f).getD u []).map (fun p => (16+u,9+indexOf (labels f) p)))
  addEdges (List.replicate 32 0) (cyc ++ spokes ++ children)

def spreadAux (rows : List Nat) (i s acc : Nat) : Nat :=
  match rows with
  | [] => acc
  | row :: rs => spreadAux rs (i+1) s (if s.testBit i then acc ||| row else acc)

def reach (g : Graph) (s : Nat) : Nat → Nat
  | 0 => s
  | k+1 => let a := reach g s k; spreadAux g 0 a a

def near (g : Graph) (u v depth : Nat) : Bool := (reach g (bit u) depth).testBit v

def safeEdges (g : Graph) : List Edge → Option Graph
  | [] => some g
  | (u,v)::es => if near g u v 4 then none else safeEdges (addEdge g u v) es

def arc2 (ls : List Nat) : Nat :=
  ls.foldl (fun a k => a ||| bit ((k+8)%9) ||| bit k) 0

def arc4 (ls : List Nat) : Nat :=
  ls.foldl (fun a k => a ||| bit ((k+7)%9) ||| bit ((k+8)%9) ||| bit k ||| bit ((k+1)%9)) 0

def unionAt (masks : List Nat) (xs : List Nat) : Nat :=
  xs.foldl (fun a x => a ||| masks.getD x 0) 0

def all9 : Nat := 511

structure Data where
  q : List Nat
  ell : List Nat
  a2 : List Nat
  a4 : List Nat
  g : Graph

def frameData (f : Frame) : Data :=
  let ps := parents f
  let ls := ps.map (rawLabels f)
  ⟨ps.map List.length, ls.map List.length, ls.map arc2, ls.map arc4, core f⟩

def unorderedPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x::xs => xs.map (fun y => (x,y)) ++ unorderedPairs xs

def ppChoices : List (List Edge) :=
  (unorderedPairs (unorderedPairs (List.range 10))).map (fun p => [p.1,p.2])

def neighbours (es : List Edge) (u : Nat) : List Nat :=
  es.flatMap (fun e => if e.1 == u then [e.2] else if e.2 == u then [e.1] else [])

def removeLabel (xs : List Nat) (u : Nat) : List Nat := xs.filter (· != u)

def ppCost (d : Data) (pp : List Edge) : Nat :=
  (pp.map (fun e => d.q.getD e.1 0 * d.ell.getD e.2 0 +
    d.q.getD e.2 0 * d.ell.getD e.1 0)).foldl (·+·) 0

def ppCover (d : Data) (pp : List Edge) (e : Edge) : Bool :=
  (d.a4.getD e.1 0 ||| d.a4.getD e.2 0 |||
    unionAt d.a2 (removeLabel (neighbours pp e.1) e.2 ++ removeLabel (neighbours pp e.2) e.1)) == all9

structure PPData where
  rem : List Nat
  pp : List Edge
  g : Graph
  near3 : List Nat

def preparePP (requireArcs : Bool) (d : Data) (pp : List Edge) : Option PPData :=
  if (List.range 10).all (fun u => decide (d.q.getD u 0 + (neighbours pp u).length ≤ 3)) &&
      decide (ppCost d pp ≤ 6) then
    match safeEdges d.g (pp.map (fun e => (16+e.1,16+e.2))) with
    | none => none
    | some g =>
      if !requireArcs || pp.all (ppCover d pp) then
        some ⟨(List.range 10).map (fun u => 3-d.q.getD u 0-(neighbours pp u).length),
          pp,g,(List.range 10).map (fun u => reach g (bit (16+u)) 3)⟩
      else none
  else none

def bbEdges (path : Bool) : List Edge :=
  if path then [(0,1),(1,2)] else [(0,1),(2,3)]

def subsets (xs : List Nat) (k : Nat) : List (List Nat) :=
  match xs,k with
  | _,0 => [[]]
  | [],_+1 => []
  | x::rs,k+1 => (subsets rs k).map (fun a => x::a) ++ subsets rs (k+1)

def crossPairSafe (p : PPData) (s : List Nat) : Bool :=
  (unorderedPairs s).all (fun e => !(p.near3.getD e.1 0).testBit (16+e.2))

def crossCover (d : Data) (p : PPData) (s : List Nat) : Bool :=
  s.all (fun u => (d.a4.getD u 0 ||| unionAt d.a2 (neighbours p.pp u) |||
    unionAt d.a2 (removeLabel s u)) == all9)

def crossDomain (requireArcs : Bool) (d : Data) (p : PPData) (k : Nat) : List (List Nat) :=
  let avail := (List.range 10).filter (fun u => decide (0 < p.rem.getD u 0))
  (subsets avail k).filter (fun s => crossPairSafe p s && (!requireArcs || crossCover d p s))

def domains (requireArcs : Bool) (d : Data) (p : PPData) (path : Bool) : List (List (List Nat)) :=
  let one := crossDomain requireArcs d p 1
  let two := crossDomain requireArcs d p 2
  let three := crossDomain requireArcs d p 3
  (List.range 6).map (fun b => match (neighbours (bbEdges path) b).length with
    | 0 => three | 1 => two | _ => one)

structure State where
  next : Nat
  rem : List Nat
  g : Graph
  assigned : List Nat

def initial (p : PPData) (path : Bool) : State :=
  ⟨0,p.rem,addEdges p.g ((bbEdges path).map (fun e => (26+e.1,26+e.2))),[]⟩

def step (requireArcs : Bool) (d : Data) (path : Bool) (st : State)
    (s : List Nat) : Option State :=
  let m := unionAt d.a2 s
  if s.all (fun u => decide (0 < st.rem.getD u 0)) &&
      (!requireArcs || (neighbours (bbEdges path) st.next).all (fun b =>
        if b < st.next then (st.assigned.getD b 0 ||| m) == all9 else true)) then
    match safeEdges st.g (s.map (fun u => (26+st.next,16+u))) with
    | none => none
    | some g => some ⟨st.next+1,s.foldl (fun a u => a.set u (a.getD u 0 - 1)) st.rem,g,
        st.assigned ++ [m]⟩
  else none

def finish (st : State) : Bool := st.next == 6 && st.rem.all (· == 0)

-- Generic list-domain search and an independent explicit-choice checker.
def search {α σ : Type} (advance : σ → α → Option σ) (done : σ → Bool)
    (choices : List (List α)) (state : σ) : Bool :=
  match choices with
  | [] => done state
  | ds::rest => ds.any (fun x => match advance state x with
    | none => false | some next => search advance done rest next)

def checkPath {α σ : Type} [DecidableEq α] (advance : σ → α → Option σ) (done : σ → Bool)
    (choices : List (List α)) (state : σ) (selected : List α) : Bool :=
  match choices,selected with
  | [],[] => done state
  | ds::rest,x::xs => if x ∈ ds then match advance state x with
      | none => false | some next => checkPath advance done rest next xs
    else false
  | _,_ => false

theorem any_of_mem_true {α : Type} (p : α → Bool) {xs : List α} {x : α}
    (hm : x ∈ xs) (hp : p x = true) : xs.any p = true := by
  induction xs with
  | nil => simp at hm
  | cons a rest ih =>
    simp only [List.mem_cons] at hm
    rcases hm with h | h
    · subst x; simp [List.any,hp]
    · simp [List.any,ih h]

theorem checkPath_implies_search {α σ : Type} [DecidableEq α]
    (advance : σ → α → Option σ) (done : σ → Bool)
    (choices : List (List α)) (state : σ) (selected : List α)
    (h : checkPath advance done choices state selected = true) :
    search advance done choices state = true := by
  induction choices generalizing state selected with
  | nil => cases selected <;> simp_all [checkPath,search]
  | cons ds rest ih =>
    cases selected with
    | nil => simp [checkPath] at h
    | cons x xs =>
      by_cases hm : x ∈ ds
      · cases hs : advance state x with
        | none => simp [checkPath,hm,hs] at h
        | some next =>
          have hh : checkPath advance done rest next xs = true := by
            simpa [checkPath,hm,hs] using h
          simp only [search]
          apply any_of_mem_true _ hm
          rw [hs]
          exact ih next xs hh
      · simp [checkPath,hm] at h

def shapeSearch (requireArcs : Bool) (d : Data) (p : PPData) (path : Bool) : Bool :=
  search (step requireArcs d path) finish (domains requireArcs d p path) (initial p path)

def shapeCheck (requireArcs : Bool) (d : Data) (p : PPData) (path : Bool)
    (cs : List (List Nat)) : Bool :=
  checkPath (step requireArcs d path) finish (domains requireArcs d p path) (initial p path) cs

def hasCompletion (requireArcs : Bool) (f : Frame) : Bool :=
  let d := frameData f
  ppChoices.any (fun pp => match preparePP requireArcs d pp with
    | none => false | some p => [false,true].any (shapeSearch requireArcs d p))

def validCompletion (requireArcs : Bool) (f : Frame) (c : Completion) : Bool :=
  if c.pp ∈ ppChoices then
    match preparePP requireArcs (frameData f) c.pp with
    | none => false | some p => shapeCheck requireArcs (frameData f) p c.bbPath c.cross
  else false

theorem valid_implies_search (requireArcs : Bool) (f : Frame) (c : Completion)
    (h : validCompletion requireArcs f c = true) : hasCompletion requireArcs f = true := by
  by_cases hm : c.pp ∈ ppChoices
  · cases hp : preparePP requireArcs (frameData f) c.pp with
    | none => simp [validCompletion,hm,hp] at h
    | some p =>
      have hh : shapeCheck requireArcs (frameData f) p c.bbPath c.cross = true := by
        simpa [validCompletion,hm,hp] using h
      unfold hasCompletion
      apply any_of_mem_true _ hm
      rw [hp]
      have hb : c.bbPath ∈ [false,true] := by cases c.bbPath <;> simp
      apply any_of_mem_true _ hb
      exact checkPath_implies_search _ _ _ _ _ hh
  · simp [validCompletion,hm] at h

def frame0 : Frame := ⟨[0,1], [[2,6],[3,7]]⟩
def frame1 : Frame := ⟨[0,1], [[2,7],[3,7]]⟩
def frame2 : Frame := ⟨[0,1], [[2,7],[3,8]]⟩
def frame3 : Frame := ⟨[0,2], [[1,5],[3,7]]⟩
def frame4 : Frame := ⟨[0,2], [[1,5],[3,8]]⟩
def frame5 : Frame := ⟨[0,2], [[1,7],[3,7]]⟩
def frame6 : Frame := ⟨[0,2], [[1,7],[3,8]]⟩
def frame7 : Frame := ⟨[0,2], [[1,8],[3,7]]⟩
def frame8 : Frame := ⟨[0,2], [[1,8],[3,8]]⟩
def frame9 : Frame := ⟨[0,2], [[3,7],[3,8]]⟩
def frame10 : Frame := ⟨[0,2], [[3,7],[5,7]]⟩
def frame11 : Frame := ⟨[0,2], [[3,7],[5,8]]⟩
def frame12 : Frame := ⟨[0,2], [[3,8],[5,7]]⟩
def frame13 : Frame := ⟨[0,2], [[3,8],[5,8]]⟩
def frame14 : Frame := ⟨[0,3], [[1,5],[1,6]]⟩
def frame15 : Frame := ⟨[0,3], [[1,5],[2,6]]⟩
def frame16 : Frame := ⟨[0,3], [[1,6],[1,8]]⟩
def frame17 : Frame := ⟨[0,3], [[1,6],[2,6]]⟩
def frame18 : Frame := ⟨[0,3], [[1,6],[2,8]]⟩
def frame19 : Frame := ⟨[0,3], [[1,6],[5,8]]⟩
def frame20 : Frame := ⟨[0,3], [[1,6],[6,8]]⟩

def residualFrames : List Frame := [frame0,frame1,frame2,frame3,frame4,frame5,frame6,frame7,frame8,frame9,frame10,frame11,frame12,frame13,frame14,frame15,frame16,frame17,frame18,frame19,frame20]

theorem reject0 : hasCompletion true frame0 = false := by decide +kernel
theorem reject1 : hasCompletion true frame1 = false := by decide +kernel
theorem reject2 : hasCompletion true frame2 = false := by decide +kernel
theorem reject3 : hasCompletion true frame3 = false := by decide +kernel
theorem reject4 : hasCompletion true frame4 = false := by decide +kernel
theorem reject5 : hasCompletion true frame5 = false := by decide +kernel
theorem reject6 : hasCompletion true frame6 = false := by decide +kernel
theorem reject7 : hasCompletion true frame7 = false := by decide +kernel
theorem reject8 : hasCompletion true frame8 = false := by decide +kernel
theorem reject9 : hasCompletion true frame9 = false := by decide +kernel
theorem reject10 : hasCompletion true frame10 = false := by decide +kernel
theorem reject11 : hasCompletion true frame11 = false := by decide +kernel
theorem reject12 : hasCompletion true frame12 = false := by decide +kernel
theorem reject13 : hasCompletion true frame13 = false := by decide +kernel
theorem reject14 : hasCompletion true frame14 = false := by decide +kernel
theorem reject15 : hasCompletion true frame15 = false := by decide +kernel
theorem reject16 : hasCompletion true frame16 = false := by decide +kernel
theorem reject17 : hasCompletion true frame17 = false := by decide +kernel
theorem reject18 : hasCompletion true frame18 = false := by decide +kernel
theorem reject19 : hasCompletion true frame19 = false := by decide +kernel
theorem reject20 : hasCompletion true frame20 = false := by decide +kernel

theorem frameRejected (f : Frame) (hf : f ∈ residualFrames) :
    hasCompletion true f = false := by
  simp only [residualFrames, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst f; exact reject0
  · subst f; exact reject1
  · subst f; exact reject2
  · subst f; exact reject3
  · subst f; exact reject4
  · subst f; exact reject5
  · subst f; exact reject6
  · subst f; exact reject7
  · subst f; exact reject8
  · subst f; exact reject9
  · subst f; exact reject10
  · subst f; exact reject11
  · subst f; exact reject12
  · subst f; exact reject13
  · subst f; exact reject14
  · subst f; exact reject15
  · subst f; exact reject16
  · subst f; exact reject17
  · subst f; exact reject18
  · subst f; exact reject19
  · subst f; exact reject20


/-- The 21 exact LOSS4/PP2 frames have no completion satisfying this finite checker.
This statement does not identify arbitrary native graph vertices with these labels. -/
theorem noCompletion (f : Frame) (hf : f ∈ residualFrames) (c : Completion) :
    validCompletion true f c = false := by
  cases h : validCompletion true f c with
  | false => rfl
  | true =>
    have hyes := valid_implies_search true f c h
    rw [frameRejected f hf] at hyes
    contradiction

-- Finite positive controls: the relaxed search accepts an actual degree/girth
-- completion when all arc coverage checks are disabled; it fails the full checker.
def relaxedWitness : Completion :=
  ⟨[(0,5),(4,7)], false, [[1,2],[3,8],[2,4],[5,9],[3,6,9],[6,7,8]]⟩
theorem relaxed_positive : validCompletion false frame0 relaxedWitness = true := by decide +kernel
theorem strict_negative : validCompletion true frame0 relaxedWitness = false := by decide +kernel
theorem frames_count : residualFrames.length = 21 := by decide
theorem pairs_count : ppChoices.length = 990 := by decide +kernel

end C9Loss4
#print axioms C9Loss4.any_of_mem_true
#print axioms C9Loss4.checkPath_implies_search
#print axioms C9Loss4.valid_implies_search
#print axioms C9Loss4.frameRejected
#print axioms C9Loss4.noCompletion
#print axioms C9Loss4.relaxed_positive
#print axioms C9Loss4.strict_negative
#print axioms C9Loss4.frames_count
#print axioms C9Loss4.pairs_count
#print axioms C9Loss4.reject0
#print axioms C9Loss4.reject1
#print axioms C9Loss4.reject2
#print axioms C9Loss4.reject3
#print axioms C9Loss4.reject4
#print axioms C9Loss4.reject5
#print axioms C9Loss4.reject6
#print axioms C9Loss4.reject7
#print axioms C9Loss4.reject8
#print axioms C9Loss4.reject9
#print axioms C9Loss4.reject10
#print axioms C9Loss4.reject11
#print axioms C9Loss4.reject12
#print axioms C9Loss4.reject13
#print axioms C9Loss4.reject14
#print axioms C9Loss4.reject15
#print axioms C9Loss4.reject16
#print axioms C9Loss4.reject17
#print axioms C9Loss4.reject18
#print axioms C9Loss4.reject19
#print axioms C9Loss4.reject20
