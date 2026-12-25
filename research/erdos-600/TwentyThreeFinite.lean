import TwentyThreeCycle

namespace Erdos600
namespace TwentyThreeFinite
open TwentyThreeCycle

/-- Pure finite normalized row model. Values are ordinary bounded natural
masks; no postulated graph realizability or compiler-based proof. -/
structure Scenario where
  R : Nat
  special : Nat
  missing : List Nat
  neighbors : List Nat
  options : List (List Nat)
  highTypes : List Nat
  lowTypes : List Nat
  lowTenTypes : List Nat
  allCompat : List Nat
  highCompat : List Nat

def flag (s : Scenario) (i : Nat) : Nat :=
  if i<s.R then 0 else if s.R=7 ∧ s.special=6 ∧ i=9 then 2 else 1

def lo (s : Scenario) : Nat := if s.R=6 then 4 else 5

def popN : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,m => m%2+popN n (m/2)

def rowType (m : Nat) : Nat := 10*popN 6 (m%64)+popN 6 (m/64)

def ordinaryOK (s : Scenario) (m : Nat) : Bool :=
  (List.range 6).all fun i =>
    (List.range 6).all fun j =>
      (decide (j=s.special) || decide (bit (s.missing[i]?.getD 0) j=1) ||
        decide (bit m i=0) || decide (bit m (6+j)=0))

/-- Only actual allowable outside edges can pay required outside degree. -/
def allowedEdge (s : Scenario) (a b : Nat) (hh : Bool) : Bool :=
  let cm := 4095 ^^^ (a ||| b)
  decide (popN 12 cm≤4) && (!hh || decide (cm%64=0)) &&
  (List.range 12).all fun i =>
    decide (bit cm i=0) ||
      (decide (popN 12 ((s.neighbors[i]?.getD 0) &&& (4095 ^^^ a))<4) &&
       decide (popN 12 ((s.neighbors[i]?.getD 0) &&& (4095 ^^^ b))<4))

def typeEdge (s : Scenario) (a b : Nat) (hh : Bool) : Bool :=
  decide (bit ((if hh then s.highCompat else s.allCompat)[a]?.getD 0) b=1)

def capColumn (s : Scenario) (j : Nat) : Nat :=
  if j<6 then 3 else if j=6+s.special then 5 else 4

def misses (rows : List Nat) (j : Nat) : Nat := (rows.map fun m=>bit m j).sum

def degreeNeed (s : Scenario) (types : List Nat) (i : Nat) : Nat :=
  let a := types[i]?.getD 0
  a/10+a%10-flag s i

def highNeed (s : Scenario) (types rows : List Nat) (i : Nat) : Nat :=
  let x := (types[i]?.getD 0)/10
  (List.range 6).foldl (fun n j =>
    if bit (rows[i]?.getD 0) j=1 then n
    else max n ((lo s+6)-(s.R+1-misses (rows.take s.R) j)-(6-x))) (x-(6-lo s))

def highCap (s : Scenario) (rows : List Nat) (i : Nat) : Nat :=
  ((List.range s.R).filter fun j =>
    decide (i≠j) && allowedEdge s (rows[i]?.getD 0) (rows[j]?.getD 0) true).length

def totalCap (s : Scenario) (rows : List Nat) (i : Nat) : Nat :=
  ((List.range 10).filter fun j =>
    decide (i≠j) && allowedEdge s (rows[i]?.getD 0) (rows[j]?.getD 0)
      (decide (i<s.R ∧ j<s.R))).length

def fullOK (s : Scenario) (types rows : List Nat) : Bool :=
  (List.range 12).all (fun j=>decide (misses rows j=capColumn s j)) &&
  (List.range 6).all (fun j=>decide (s.R-5≤misses (rows.take s.R) j)) &&
  (List.range 10).all (fun i=>decide (degreeNeed s types i≤totalCap s rows i)) &&
  (List.range s.R).all (fun i=>decide (highNeed s types rows i≤highCap s rows i))

def overlap (s : Scenario) (rows : List Nat) (j : Nat) : Nat :=
  (rows.filter fun m =>
    decide (bit m j=1) && decide (bit m (6+s.special)=1) &&
      decide (bit (s.neighbors[6+s.special]?.getD 0) j=1)).length

def remPossible (types : List Nat) (j : Nat) : Nat :=
  (types.filter fun a=>decide (0 < (if j<6 then a/10 else a%10))).length

/-- Every pruning condition is necessary for an extendible pre;
this is stated separately from the terminal degree test. -/
def partialOK (s : Scenario) (types rows : List Nat) : Bool :=
  (List.range 12).all (fun j=>
    decide (misses rows j≤capColumn s j) &&
    decide (capColumn s j≤misses rows j+remPossible (types.drop rows.length) j)) &&
  (List.range 6).all (fun j=>decide (misses (rows.take s.R) j≤s.R+1-lo s)) &&
  (decide (s.special=6) || (List.range 6).all (fun j=>decide (overlap s rows j≤1))) &&
  (if rows.length≤1 then true else
    let i := rows.length-1
    if flag s (i-1)=flag s i ∧ types[i-1]?.getD 0=types[i]?.getD 0 then
      decide (rows[i-1]?.getD 0≤rows[i]?.getD 0)
    else true)

/-- Pure recursive search over the supplied type options. A positive result
would exhibit a mask assignment; the closure uses a negative result. -/
def explore (s : Scenario) (types : List Nat) :
    List Nat → List Nat → Bool
  | [],pre => partialOK s types pre && fullOK s types pre
  | t::ts,pre => partialOK s types pre &&
      (s.options[t]?.getD []).any (fun m=>explore s types ts (pre++[m]))

inductive Follows (s : Scenario) : List Nat → List Nat → Prop where
  | nil : Follows s [] []
  | cons {t m : Nat} {ts ms : List Nat} :
      m∈s.options[t]?.getD [] → Follows s ts ms → Follows s (t::ts) (m::ms)

private theorem any_of_mem {A : Type} (l : List A) (f : A→Bool)
    {a : A} (ha : a∈l) (hf : f a=true) : l.any f=true := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h|h
    · subst x
      simp [hf]
    simp [ih h]

/-- The recursive certificate explores every actual choice following its types.
Pruning is explicit: every pre of the real assignment must pass. -/
theorem explore_complete (s : Scenario) (types ts ms pre : List Nat)
    (follows : Follows s ts ms)
    (part : ∀ a b : List Nat, ms=a++b → partialOK s types (pre++a)=true)
    (last : fullOK s types (pre++ms)=true) :
    explore s types ts pre=true := by
  induction follows generalizing pre with
  | nil =>
    have h := part [] [] rfl
    have h' : partialOK s types pre=true := by simpa using h
    have l' : fullOK s types pre=true := by simpa using last
    simp [explore,h',l']
  | @cons t m ts ms hm hf ih =>
    have h := part [] (m::ms) rfl
    have p : partialOK s types pre=true := by simpa using h
    have q : explore s types ts (pre++[m])=true := by
      apply ih (pre++[m])
      · intro a b eq
        have hh := part (m::a) b (by simp [eq])
        simpa [List.append_assoc] using hh
      · simpa [List.append_assoc] using last
    simp only [explore,Bool.and_eq_true]
    exact ⟨p,any_of_mem _ _ hm q⟩

/-- Numeric type-profile filter. Each edge only pays if some pair of actual
masks of the two types is compatible, a necessary relaxation. -/
def profileOK (s : Scenario) (types : List Nat) : Bool :=
  (List.range 10).all (fun i =>
    decide (degreeNeed s types i≤((List.range 10).filter (fun j=>
      decide (i≠j) && typeEdge s (types[i]?.getD 0) (types[j]?.getD 0)
        (decide (i<s.R ∧ j<s.R)))).length)) &&
  (List.range s.R).all fun i =>
    decide ((types[i]?.getD 0)/10-(6-lo s)≤((List.range s.R).filter (fun j=>
      decide (i≠j) && typeEdge s (types[i]?.getD 0) (types[j]?.getD 0) true)).length)

/-- Enumerate sorted type lists, pruning only exact sum upper bounds. -/
def xsum (ts : List Nat) : Nat := (ts.map (fun a=>a/10)).sum
def ysum (ts : List Nat) : Nat := (ts.map (fun a=>a%10)).sum

def chooseTypes (opts : List Nat) : Nat → Nat → Nat → Nat → List (List Nat)
  | 0,_,_,_ => [[]]
  | n+1,lower,x,y =>
    opts.flatMap fun t =>
      if lower≤t ∧ t/10≤x ∧ t%10≤y then
        (chooseTypes opts n t (x-t/10) (y-t%10)).map (fun l=>t::l)
      else []

/-- Sorted lists with the declared bounds cannot escape the type enumeration. -/
theorem chooseTypes_complete (opts ts : List Nat) (lower x y : Nat)
    (hopt : ∀ t∈ts,t∈opts)
    (hsort : ts.Pairwise (fun a b:Nat=>a≤b))
    (hlower : ∀ t∈ts,lower≤t) (hx : xsum ts≤x) (hy : ysum ts≤y) :
    ts∈chooseTypes opts ts.length lower x y := by
  induction ts generalizing lower x y with
  | nil => simp [chooseTypes]
  | cons t ts ih =>
    have a := hopt t (by simp)
    have b := hlower t (by simp)
    have htail := List.pairwise_cons.mp hsort
    have hx' : t/10+xsum ts≤x := by simpa [xsum] using hx
    have hy' : t%10+ysum ts≤y := by simpa [ysum] using hy
    have h := ih t (x-t/10) (y-t%10)
      (fun z hz=>hopt z (by simp [hz])) htail.2 htail.1 (by omega) (by omega)
    simp only [List.length_cons,chooseTypes,List.mem_flatMap]
    refine ⟨t,a,?_⟩
    simp [b,show t/10≤x by omega,show t%10≤y by omega,h]

def yTotal (s : Scenario) : Nat := if s.special=6 then 24 else 25

def lowCandidates (s : Scenario) (x y : Nat) : List (List Nat) :=
  if s.R=7 ∧ s.special=6 then
    s.lowTenTypes.flatMap fun t =>
      if t/10≤x ∧ t%10≤y then
        ((chooseTypes s.lowTypes (9-s.R) 0 (x-t/10) (y-t%10)).map
          (fun l=>l++[t])).filter (fun l=>decide (xsum l=x ∧ ysum l=y))
      else []
  else
    (chooseTypes s.lowTypes (10-s.R) 0 x y).filter
      (fun l=>decide (xsum l=x ∧ ysum l=y))

def profiles (s : Scenario) : List (List Nat) :=
  ((chooseTypes s.highTypes s.R 0 18 (yTotal s)).flatMap fun h =>
    if 6*(s.R-5)≤xsum h then
      (lowCandidates s (18-xsum h) (yTotal s-ysum h)).map (fun l=>h++l)
    else []).filter (profileOK s)

def optionGood (s : Scenario) (m : Nat) : Bool :=
  (s.options[rowType m]?.getD []).contains m || !ordinaryOK s m

def pairGood (s : Scenario) (m n : Nat) : Bool :=
  (typeEdge s (rowType m) (rowType n) false || !allowedEdge s m n false) &&
  (typeEdge s (rowType m) (rowType n) true || !allowedEdge s m n true)

def matchingTables (s : Scenario) : Bool :=
  (List.range 4096).all (optionGood s) &&
  s.options.flatten.all (fun m=>s.options.flatten.all (pairGood s m))

theorem all_flatten_true {A : Type} (blocks : List (List A)) (f : A→Bool)
    (h : blocks.all (fun block=>block.all f)=true) : blocks.flatten.all f=true := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    simp [List.flatten,List.all_append,h.1,ih h.2]

#print axioms explore_complete
#print axioms chooseTypes_complete

end TwentyThreeFinite
end Erdos600
