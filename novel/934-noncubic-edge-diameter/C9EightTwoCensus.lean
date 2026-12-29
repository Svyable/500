/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Finite census behind the explicit C9EightTwo model. Exact coverage
of numeric predicates is distinct from native necessity. -/
module
public import C9EightTwoModel
@[expose] public section
namespace C9EightTwo
open C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cycleSpokes : List Edge :=
  ((List.range 9).map fun i=>(i,(i+1)%9)) ++
  ((List.range 9).map fun i=>(i,spoke (rep i)))

def directAllowed : List Edge :=
  let g := addEdges (List.replicate 32 0) cycleSpokes
  (unorderedPairs reps).filter fun e=> !near g (spoke e.1) (spoke e.2) 4

def directGood (es : List Edge) : Bool :=
  reps.all (fun u=>decide ((neighbours es u).length+(raw [u]).length≤3)) &&
  (safeEdges (addEdges (List.replicate 32 0) cycleSpokes)
    (es.map fun e=>(spoke e.1,spoke e.2))).isSome

def directCores : List (List Edge) :=
  (C9NineFour.subsetsOf directAllowed 2).filter directGood

def dc0 : List Edge := [(1,5),(1,7)]
def dc1 : List Edge := [(1,5),(2,6)]
def dc2 : List Edge := [(1,5),(2,7)]
def dc3 : List Edge := [(1,5),(2,8)]
def dc4 : List Edge := [(1,5),(3,6)]
def dc5 : List Edge := [(1,5),(3,7)]
def dc6 : List Edge := [(1,5),(3,8)]
def dc7 : List Edge := [(1,5),(5,8)]
def dc8 : List Edge := [(1,6),(2,5)]
def dc9 : List Edge := [(1,6),(2,7)]
def dc10 : List Edge := [(1,6),(2,8)]
def dc11 : List Edge := [(1,6),(3,6)]
def dc12 : List Edge := [(1,6),(3,7)]
def dc13 : List Edge := [(1,6),(3,8)]
def dc14 : List Edge := [(1,6),(5,8)]
def dc15 : List Edge := [(1,7),(2,5)]
def dc16 : List Edge := [(1,7),(2,6)]
def dc17 : List Edge := [(1,7),(2,8)]
def dc18 : List Edge := [(1,7),(3,6)]
def dc19 : List Edge := [(1,7),(3,7)]
def dc20 : List Edge := [(1,7),(3,8)]
def dc21 : List Edge := [(1,7),(5,8)]
def dc22 : List Edge := [(2,5),(2,7)]
def dc23 : List Edge := [(2,5),(2,8)]
def dc24 : List Edge := [(2,5),(3,6)]
def dc25 : List Edge := [(2,5),(3,7)]
def dc26 : List Edge := [(2,5),(3,8)]
def dc27 : List Edge := [(2,5),(5,8)]
def dc28 : List Edge := [(2,6),(2,8)]
def dc29 : List Edge := [(2,6),(3,7)]
def dc30 : List Edge := [(2,6),(3,8)]
def dc31 : List Edge := [(2,6),(5,8)]
def dc32 : List Edge := [(2,7),(3,6)]
def dc33 : List Edge := [(2,7),(3,8)]
def dc34 : List Edge := [(2,7),(5,8)]
def dc35 : List Edge := [(2,8),(3,6)]
def dc36 : List Edge := [(2,8),(3,7)]
def dc37 : List Edge := [(2,8),(5,8)]
def dc38 : List Edge := [(3,6),(3,8)]
def dc39 : List Edge := [(3,6),(5,8)]
def dc40 : List Edge := [(3,7),(5,8)]
def dc41 : List Edge := [(3,8),(5,8)]

def listedCores : List (List Edge) := [dc0,dc1,dc2,dc3,dc4,dc5,dc6,dc7,dc8,dc9,dc10,dc11,dc12,dc13,dc14,dc15,dc16,dc17,dc18,dc19,dc20,dc21,dc22,dc23,dc24,dc25,dc26,dc27,dc28,dc29,dc30,dc31,dc32,dc33,dc34,dc35,dc36,dc37,dc38,dc39,dc40,dc41]

theorem direct_coverage : directCores.all (fun es=>listedCores.contains es)=true :=
  by decide +kernel

def directGraph (es : List Edge) : Graph :=
  addEdges (List.replicate 32 0) (baseEdges ⟨es,[]⟩)

def sharedAllowed (es : List Edge) : List Edge :=
  let g := directGraph es
  (unorderedPairs reps).filter (fun e=>
    decide ((neighbours es e.1).length+(raw [e.1]).length<3 ∧ (neighbours es e.2).length+(raw [e.2]).length<3) &&
    !near g (spoke e.1) (spoke e.2) 3)

def demandOK (g : Graph) : Bool :=
  let rs := (List.range 17).map fun u=>reach g (bit u) 3
  (List.range 9).all fun i=>
    let a := rs.getD i 0 ||| rs.getD ((i+1)%9) 0
    (List.range 9).all (fun j=>a.testBit j || a.testBit (spoke (rep j)))

def tariff (f : Frame) (d : Data) (i : Nat) : Nat :=
  ((List.range (P f)).map (fun u=>
    (3-d.q.getD u 0)*
      ((if (d.a4.getD u 0).testBit i then 1 else 0)+
        2*(if (d.a2.getD u 0).testBit i then 1 else 0)))).foldl (·+·) 0

def frameGood (f : Frame) : Bool :=
  reps.all (fun u=>decide ((neighbours f.direct u).length+
    (neighbours f.shared u).length+(raw [u]).length≤3)) &&
  decide ((f.shared.map fun e=>(raw [e.1,e.2]).length).sum≤4) &&
  (safeEdges (directGraph f.direct) (positiveEdges f)).isSome &&
  demandOK (core f) &&
  ((List.range 9).all (fun i=>decide (17≤tariff f (data f) i)))

def generatedShared (es : List Edge) : List Frame :=
  ((List.range 3).flatMap (C9NineFour.subsetsOf (sharedAllowed es))).map (fun s=>⟨es,s⟩)

def sameFrame (f g : Frame) : Bool := (f.direct==g.direct) && (f.shared==g.shared)

def coverCore (es : List Edge) : Bool :=
  ((generatedShared es).filter frameGood).all (fun f=>frames.any (sameFrame f))

theorem cover0 : coverCore dc0=true := by decide +kernel
theorem cover1 : coverCore dc1=true := by decide +kernel
theorem cover2 : coverCore dc2=true := by decide +kernel
theorem cover3 : coverCore dc3=true := by decide +kernel
theorem cover4 : coverCore dc4=true := by decide +kernel
theorem cover5 : coverCore dc5=true := by decide +kernel
theorem cover6 : coverCore dc6=true := by decide +kernel
theorem cover7 : coverCore dc7=true := by decide +kernel
theorem cover8 : coverCore dc8=true := by decide +kernel
theorem cover9 : coverCore dc9=true := by decide +kernel
theorem cover10 : coverCore dc10=true := by decide +kernel
theorem cover11 : coverCore dc11=true := by decide +kernel
theorem cover12 : coverCore dc12=true := by decide +kernel
theorem cover13 : coverCore dc13=true := by decide +kernel
theorem cover14 : coverCore dc14=true := by decide +kernel
theorem cover15 : coverCore dc15=true := by decide +kernel
theorem cover16 : coverCore dc16=true := by decide +kernel
theorem cover17 : coverCore dc17=true := by decide +kernel
theorem cover18 : coverCore dc18=true := by decide +kernel
theorem cover19 : coverCore dc19=true := by decide +kernel
theorem cover20 : coverCore dc20=true := by decide +kernel
theorem cover21 : coverCore dc21=true := by decide +kernel
theorem cover22 : coverCore dc22=true := by decide +kernel
theorem cover23 : coverCore dc23=true := by decide +kernel
theorem cover24 : coverCore dc24=true := by decide +kernel
theorem cover25 : coverCore dc25=true := by decide +kernel
theorem cover26 : coverCore dc26=true := by decide +kernel
theorem cover27 : coverCore dc27=true := by decide +kernel
theorem cover28 : coverCore dc28=true := by decide +kernel
theorem cover29 : coverCore dc29=true := by decide +kernel
theorem cover30 : coverCore dc30=true := by decide +kernel
theorem cover31 : coverCore dc31=true := by decide +kernel
theorem cover32 : coverCore dc32=true := by decide +kernel
theorem cover33 : coverCore dc33=true := by decide +kernel
theorem cover34 : coverCore dc34=true := by decide +kernel
theorem cover35 : coverCore dc35=true := by decide +kernel
theorem cover36 : coverCore dc36=true := by decide +kernel
theorem cover37 : coverCore dc37=true := by decide +kernel
theorem cover38 : coverCore dc38=true := by decide +kernel
theorem cover39 : coverCore dc39=true := by decide +kernel
theorem cover40 : coverCore dc40=true := by decide +kernel
theorem cover41 : coverCore dc41=true := by decide +kernel

theorem cover_of_mem (es : List Edge) (h : es∈listedCores) : coverCore es=true := by
  simp only [listedCores,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst es; exact cover0
  · subst es; exact cover1
  · subst es; exact cover2
  · subst es; exact cover3
  · subst es; exact cover4
  · subst es; exact cover5
  · subst es; exact cover6
  · subst es; exact cover7
  · subst es; exact cover8
  · subst es; exact cover9
  · subst es; exact cover10
  · subst es; exact cover11
  · subst es; exact cover12
  · subst es; exact cover13
  · subst es; exact cover14
  · subst es; exact cover15
  · subst es; exact cover16
  · subst es; exact cover17
  · subst es; exact cover18
  · subst es; exact cover19
  · subst es; exact cover20
  · subst es; exact cover21
  · subst es; exact cover22
  · subst es; exact cover23
  · subst es; exact cover24
  · subst es; exact cover25
  · subst es; exact cover26
  · subst es; exact cover27
  · subst es; exact cover28
  · subst es; exact cover29
  · subst es; exact cover30
  · subst es; exact cover31
  · subst es; exact cover32
  · subst es; exact cover33
  · subst es; exact cover34
  · subst es; exact cover35
  · subst es; exact cover36
  · subst es; exact cover37
  · subst es; exact cover38
  · subst es; exact cover39
  · subst es; exact cover40
  · subst es; exact cover41

/-- Native transport may use the sublist characterization of direct
edges rather than recovering a particular numeric enumeration index. -/
theorem direct_mem_of_facts (es : List Edge)
    (hsub : List.Sublist es directAllowed) (hlen : es.length=2)
    (hgood : directGood es=true) : es∈directCores := by
  apply List.mem_filter.mpr
  exact ⟨by simpa [hlen] using C9NineFour.subsetsOf_complete hsub,hgood⟩

theorem direct_listed_of_mem (es : List Edge) (h : es∈directCores) :
    es∈listedCores := by
  have he := List.all_eq_true.mp direct_coverage es h
  simpa using he

theorem generated_mem_of_sublist (f : Frame)
    (hsub : List.Sublist f.shared (sharedAllowed f.direct))
    (hlen : f.shared.length≤2) : f∈generatedShared f.direct := by
  cases f with
  | mk direct shared =>
    change shared.length≤2 at hlen
    apply List.mem_map.mpr
    refine ⟨shared,?_,rfl⟩
    apply List.mem_flatMap.mpr
    exact ⟨shared.length,List.mem_range.mpr (by omega),C9NineFour.subsetsOf_complete hsub⟩

theorem sameFrame_eq {f g : Frame} (h : sameFrame f g=true) : f=g := by
  cases f with
  | mk a b =>
    cases g with
    | mk c d =>
      simp [sameFrame] at h
      rcases h with ⟨rfl,rfl⟩
      rfl

/-- Finite coverage for the exact intended native premises. No claim
is made here that an arbitrary native graph supplies them. -/
theorem explicit_frame_of_facts (f : Frame)
    (hdir : List.Sublist f.direct directAllowed)
    (hlen : f.direct.length=2) (hdgood : directGood f.direct=true)
    (hshared : List.Sublist f.shared (sharedAllowed f.direct))
    (hcount : f.shared.length≤2) (hgood : frameGood f=true) :
    f∈frames := by
  have hd := direct_listed_of_mem _ (direct_mem_of_facts _ hdir hlen hdgood)
  have hc := cover_of_mem _ hd
  have hm : f∈(generatedShared f.direct).filter frameGood :=
    List.mem_filter.mpr ⟨generated_mem_of_sublist f hshared hcount,hgood⟩
  have he := List.all_eq_true.mp hc f hm
  obtain ⟨r,hr,hmatch⟩ := List.any_eq_true.mp he
  rw [sameFrame_eq hmatch]
  exact hr

#print axioms direct_mem_of_facts
#print axioms direct_listed_of_mem
#print axioms generated_mem_of_sublist
#print axioms sameFrame_eq
#print axioms explicit_frame_of_facts

#print axioms direct_coverage
#print axioms cover0
#print axioms cover1
#print axioms cover2
#print axioms cover3
#print axioms cover4
#print axioms cover5
#print axioms cover6
#print axioms cover7
#print axioms cover8
#print axioms cover9
#print axioms cover10
#print axioms cover11
#print axioms cover12
#print axioms cover13
#print axioms cover14
#print axioms cover15
#print axioms cover16
#print axioms cover17
#print axioms cover18
#print axioms cover19
#print axioms cover20
#print axioms cover21
#print axioms cover22
#print axioms cover23
#print axioms cover24
#print axioms cover25
#print axioms cover26
#print axioms cover27
#print axioms cover28
#print axioms cover29
#print axioms cover30
#print axioms cover31
#print axioms cover32
#print axioms cover33
#print axioms cover34
#print axioms cover35
#print axioms cover36
#print axioms cover37
#print axioms cover38
#print axioms cover39
#print axioms cover40
#print axioms cover41
#print axioms cover_of_mem
end C9EightTwo
