/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Collision-pruned subset search. No weighted tariff or core-demand pruning
is assumed here. Its native frame and local cross-row obligations are separate. -/
module
public import C9Collision
public import C9EightTwoModel
@[expose] public section
namespace C9Collision
open C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Enumerate every sublist; test a pre only on insertion, not repeatedly
while skipping candidate edges. A flagged insertion is a sound pruning gate
once its actual path provides a clean collision receipt. -/
def searchClean {α σ : Type} (add : σ→α→Option σ) (stop finish : σ→Bool) :
    List α→σ→Bool
  | [],s => finish s
  | e::es,s => searchClean add stop finish es s &&
    (match add s e with
     | none => true
     | some t => stop t || searchClean add stop finish es t)

inductive CleanTrace {α σ : Type} (add : σ→α→Option σ) (stop : σ→Bool) :
    σ→List α→σ→Prop
  | nil (s : σ) : CleanTrace add stop s [] s
  | cons {s t z : σ} {e : α} {es : List α} (h : add s e=some t)
      (hc : stop t=false) (ht : CleanTrace add stop t es z) :
      CleanTrace add stop s (e::es) z

theorem searchClean_sound {α σ : Type} (add : σ→α→Option σ) (stop finish : σ→Bool)
    {xs selected : List α} (hsub : List.Sublist selected xs)
    {st z : σ} (htrace : CleanTrace add stop st selected z)
    (hsearch : searchClean add stop finish xs st=true) : finish z=true := by
  induction hsub generalizing st z with
  | slnil =>
    cases htrace
    exact hsearch
  | @cons s t e h ih =>
    simp only [searchClean,Bool.and_eq_true] at hsearch
    exact ih htrace hsearch.1
  | @cons_cons s t e h ih =>
    cases htrace with
    | cons hstep hclear hrest =>
      simp only [searchClean,hstep,hclear,Bool.false_or,Bool.and_eq_true] at hsearch
      exact ih hrest hsearch.2

def scan {α σ : Type} (add : σ→α→Option σ) (stop finish : σ→Bool)
    (xs : List α) (st : σ) : Bool :=
  stop st || searchClean add stop finish xs st

theorem scan_sound {α σ : Type} (add : σ→α→Option σ) (stop finish : σ→Bool)
    {xs selected : List α} (hsub : List.Sublist selected xs)
    {st z : σ} (htrace : CleanTrace add stop st selected z)
    (hstart : stop st=false) (hscan : scan add stop finish xs st=true) :
    finish z=true := by
  simp only [scan,hstart,Bool.false_or] at hscan
  exact searchClean_sound add stop finish hsub htrace hscan

structure Prefix where
  pp : List Edge
  g : Graph

def start (d : Data) : Prefix := ⟨[],d.g⟩

def grow (off : Nat) (d : Data) (s : Prefix) (e : Edge) : Option Prefix :=
  if decide (d.q.getD e.1 0+(neighbours s.pp e.1).length<3) &&
     decide (d.q.getD e.2 0+(neighbours s.pp e.2).length<3) &&
     !near s.g (off+e.1) (off+e.2) 4 then
    some ⟨s.pp++[e],addEdge s.g (off+e.1) (off+e.2)⟩
  else none

def asPPData (P off : Nat) (d : Data) (s : Prefix) : PPData :=
  ⟨(List.range P).map (fun u=>3-d.q.getD u 0-(neighbours s.pp u).length),
    s.pp,s.g,(List.range P).map fun u=>reach s.g (bit (off+u)) 3⟩

def roots : List Edge := (List.range 9).map fun i=>(i,(i+1)%9)

def flagged (s : Prefix) : Bool := bad s.g roots

def finalNine (f : C9NineFour.Frame) (d : Data) (s : Prefix) : Bool :=
  !C9NineFour.localCrossOK f d (asPPData (C9NineFour.P f) 18 d s)

def finalEight (f : C9EightTwo.Frame) (d : Data) (s : Prefix) : Bool :=
  !(s.pp.all (ppCover d s.pp)) ||
    !C9EightTwo.localCrossOK f d (asPPData (C9EightTwo.P f) 17 d s)

def scanNine (f : C9NineFour.Frame) : Bool :=
  let d := C9NineFour.data f
  scan (grow 18 d) flagged (finalNine f d)
    (unorderedPairs (List.range (C9NineFour.P f))) (start d)

def scanEight (f : C9EightTwo.Frame) : Bool :=
  let d := C9EightTwo.data f
  scan (grow 17 d) flagged (finalEight f d)
    (unorderedPairs (List.range (C9EightTwo.P f))) (start d)

theorem scanNine_sound (f : C9NineFour.Frame) {pp : List Edge} {z : Prefix}
    (hs : List.Sublist pp (unorderedPairs (List.range (C9NineFour.P f))))
    (ht : CleanTrace (grow 18 (C9NineFour.data f)) flagged (start (C9NineFour.data f)) pp z)
    (hc : flagged (start (C9NineFour.data f))=false)
    (h : scanNine f=true) : finalNine f (C9NineFour.data f) z=true :=
  scan_sound _ _ _ hs ht hc h

theorem scanEight_sound (f : C9EightTwo.Frame) {pp : List Edge} {z : Prefix}
    (hs : List.Sublist pp (unorderedPairs (List.range (C9EightTwo.P f))))
    (ht : CleanTrace (grow 17 (C9EightTwo.data f)) flagged (start (C9EightTwo.data f)) pp z)
    (hc : flagged (start (C9EightTwo.data f))=false)
    (h : scanEight f=true) : finalEight f (C9EightTwo.data f) z=true :=
  scan_sound _ _ _ hs ht hc h

def placed (off : Nat) (d : Data) (pp : List Edge) : Prefix :=
  ⟨pp,addEdges d.g (pp.map fun e=>(off+e.1,off+e.2))⟩

private theorem placed_append (off : Nat) (d : Data) (pp : List Edge) (e : Edge) :
    (placed off d (pp++[e])).g=
      addEdge (placed off d pp).g (off+e.1) (off+e.2) := by
  simp [placed,addEdges,List.map_append,List.foldl_append]

private theorem neighbours_append (xs ys : List Edge) (u : Nat) :
    neighbours (xs++ys) u=neighbours xs u++neighbours ys u := by
  simp [neighbours,List.flatMap_append]

private theorem neighbours_cons_first (e : Edge) (es : List Edge) :
    (neighbours (e::es) e.1).length=1+(neighbours es e.1).length := by
  simp [neighbours,Nat.add_comm]

private theorem neighbours_cons_second (e : Edge) (es : List Edge) (h : e.1≠e.2) :
    (neighbours (e::es) e.2).length=1+(neighbours es e.2).length := by
  simp [neighbours,h,Nat.add_comm]

/-- A concrete safe insertion list of bounded degree gives a clean trace
once the collision cap is proved for every actual partial sublist.
No weighted budget, blank shape or core-demand certificate is used. -/
theorem cleanTrace_of_safe (off : Nat) (d : Data) (pre remaining : List Edge)
    (gf : Graph)
    (hdeg : ∀ u,d.q.getD u 0+(neighbours (pre++remaining) u).length≤3)
    (hne : ∀ e∈remaining,e.1≠e.2)
    (hflag : ∀ pp,List.Sublist pp (pre++remaining)→flagged (placed off d pp)=false)
    (hsafe : safeEdges (placed off d pre).g
       (remaining.map fun e=>(off+e.1,off+e.2))=some gf) :
    CleanTrace (grow off d) flagged (placed off d pre) remaining
       ⟨pre++remaining,gf⟩ := by
  induction remaining generalizing pre with
  | nil =>
    simp [safeEdges] at hsafe
    subst gf
    have hh : CleanTrace (grow off d) flagged (placed off d pre) [] (placed off d pre) := .nil _
    simpa [placed] using hh
  | cons e es ih =>
    have h1 := hdeg e.1
    have h2 := hdeg e.2
    rw [neighbours_append,List.length_append,neighbours_cons_first] at h1
    rw [neighbours_append,List.length_append,neighbours_cons_second _ _ (hne e (by simp))] at h2
    have hd1 : d.q.getD e.1 0+(neighbours pre e.1).length<3 := by omega
    have hd2 : d.q.getD e.2 0+(neighbours pre e.2).length<3 := by omega
    have hn : near (placed off d pre).g (off+e.1) (off+e.2) 4=false := by
      cases h : near (placed off d pre).g (off+e.1) (off+e.2) 4
      · rfl
      · simp [safeEdges,h] at hsafe
    have hg : grow off d (placed off d pre) e=some (placed off d (pre++[e])) := by
      unfold grow
      change (if decide (d.q.getD e.1 0+(neighbours pre e.1).length<3) &&
          decide (d.q.getD e.2 0+(neighbours pre e.2).length<3) &&
          !near (placed off d pre).g (off+e.1) (off+e.2) 4 then
          some ⟨pre++[e],addEdge (placed off d pre).g (off+e.1) (off+e.2)⟩
        else none)=some (placed off d (pre++[e]))
      have hcond : (decide (d.q.getD e.1 0+(neighbours pre e.1).length<3) &&
          decide (d.q.getD e.2 0+(neighbours pre e.2).length<3) &&
          !near (placed off d pre).g (off+e.1) (off+e.2) 4)=true := by
        simp only [hd1,hd2,decide_true,hn,Bool.true_and,Bool.not_false]
      have hp : placed off d (pre++[e])=
          ⟨pre++[e],addEdge (placed off d pre).g (off+e.1) (off+e.2)⟩ := by
        simp [placed,addEdges,List.map_append,List.foldl_append]
      simp only [hcond,ite_true,hp]
    have heq : (pre++[e])++es=pre++e::es := by simp
    have hsub : List.Sublist (pre++[e]) (pre++e::es) := by
      rw [←heq]
      exact List.sublist_append_left _ _
    have hc := hflag (pre++[e]) hsub
    have hdt : ∀ u,d.q.getD u 0+(neighbours ((pre++[e])++es) u).length≤3 := by
      simpa only [heq] using hdeg
    have hnt : ∀ e'∈es,e'.1≠e'.2 := fun e' he'=>hne e' (by simp [he'])
    have hft : ∀ q,List.Sublist q ((pre++[e])++es)→flagged (placed off d q)=false := by
      simpa only [heq] using hflag
    have hst : safeEdges (placed off d (pre++[e])).g
         (es.map fun e=>(off+e.1,off+e.2))=some gf := by
      rw [placed_append]
      simpa [safeEdges,hn] using hsafe
    have ht := ih (pre:=pre++[e]) hdt hnt hft hst
    simpa only [heq] using CleanTrace.cons hg hc ht

#print axioms searchClean_sound
#print axioms scan_sound
#print axioms scanNine_sound
#print axioms scanEight_sound
#print axioms cleanTrace_of_safe
end C9Collision
