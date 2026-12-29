/- Copyright 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9Loss4Finite
@[expose] public section
namespace C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- All 63 nonempty increasing subsets of the six blank labels. -/
def blankSubsets : List (List Nat) :=
  (List.range 6).flatMap (fun k => subsets (List.range 6) (k+1))

/-- The still-required number of positive neighbors at each chosen blank. -/
def hallNeed (path : Bool) (U : List Nat) : Nat :=
  (U.map (fun b => 3 - (neighbours (bbEdges path) b).length)).foldl (·+·) 0

/-- Blank labels whose exact static domain permits positive label u. -/
def supportColumn (ds : List (List (List Nat))) (u : Nat) : List Nat :=
  (List.range 6).filter (fun b => (ds.getD b []).any (fun s => s.contains u))

theorem supportColumn_mem (ds : List (List (List Nat))) (u b : Nat) :
    b ∈ supportColumn ds u ↔ b < 6 ∧ (ds.getD b []).any (fun s => s.contains u) = true := by
  simp [supportColumn]

/-- Precompute the ten support columns once for the exact static domain. -/
def hallSupport (d : Data) (p : PPData) (path : Bool) : List (List Nat) :=
  (List.range 10).map (supportColumn (domains true d p path))

theorem hallSupport_getD (d : Data) (p : PPData) (path : Bool) (u : Nat)
    (hu : u < 10) : (hallSupport d p path).getD u [] =
      supportColumn (domains true d p path) u := by
  unfold hallSupport
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hu]
  rfl

/-- A positive vertex can contribute at most its residual degree and at most
one incidence to each blank at which its domain permits that vertex. -/
def hallCapacityFrom (p : PPData) (cols : List (List Nat)) (U : List Nat) : Nat :=
  ((List.range 10).map (fun u =>
    min (p.rem.getD u 0) (U.filter (fun b => (cols.getD u []).contains b)).length)).foldl (·+·) 0

def hallCapacity (d : Data) (p : PPData) (path : Bool) (U : List Nat) : Nat :=
  hallCapacityFrom p (hallSupport d p path) U

/-- An explicit finite Hall cut test. No sequential girth/BB-arc checks. -/
def shapeHall (d : Data) (p : PPData) (path : Bool) : Bool :=
  let cols := hallSupport d p path
  blankSubsets.any (fun U => decide (hallCapacityFrom p cols U < hallNeed path U))

def frameHall (f : Frame) : Bool :=
  let d := frameData f
  ppChoices.all (fun pp =>
    match preparePP true d pp with
    | none => true
    | some p => [false,true].all (shapeHall d p))

theorem hallReject0 : frameHall frame0 = true := by decide +kernel
theorem hallReject1 : frameHall frame1 = true := by decide +kernel
theorem hallReject2 : frameHall frame2 = true := by decide +kernel
theorem hallReject3 : frameHall frame3 = true := by decide +kernel
theorem hallReject4 : frameHall frame4 = true := by decide +kernel
theorem hallReject5 : frameHall frame5 = true := by decide +kernel
theorem hallReject6 : frameHall frame6 = true := by decide +kernel
theorem hallReject7 : frameHall frame7 = true := by decide +kernel
theorem hallReject8 : frameHall frame8 = true := by decide +kernel
theorem hallReject9 : frameHall frame9 = true := by decide +kernel
theorem hallReject10 : frameHall frame10 = true := by decide +kernel
theorem hallReject11 : frameHall frame11 = true := by decide +kernel
theorem hallReject12 : frameHall frame12 = true := by decide +kernel
theorem hallReject13 : frameHall frame13 = true := by decide +kernel
theorem hallReject14 : frameHall frame14 = true := by decide +kernel
theorem hallReject15 : frameHall frame15 = true := by decide +kernel
theorem hallReject16 : frameHall frame16 = true := by decide +kernel
theorem hallReject17 : frameHall frame17 = true := by decide +kernel
theorem hallReject18 : frameHall frame18 = true := by decide +kernel
theorem hallReject19 : frameHall frame19 = true := by decide +kernel
theorem hallReject20 : frameHall frame20 = true := by decide +kernel

theorem residualHall (f : Frame) (hf : f ∈ residualFrames) : frameHall f = true := by
  simp only [residualFrames,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst f; exact hallReject0
  · subst f; exact hallReject1
  · subst f; exact hallReject2
  · subst f; exact hallReject3
  · subst f; exact hallReject4
  · subst f; exact hallReject5
  · subst f; exact hallReject6
  · subst f; exact hallReject7
  · subst f; exact hallReject8
  · subst f; exact hallReject9
  · subst f; exact hallReject10
  · subst f; exact hallReject11
  · subst f; exact hallReject12
  · subst f; exact hallReject13
  · subst f; exact hallReject14
  · subst f; exact hallReject15
  · subst f; exact hallReject16
  · subst f; exact hallReject17
  · subst f; exact hallReject18
  · subst f; exact hallReject19
  · subst f; exact hallReject20

/-- For every prepared PP and either canonical BB shape, extract a failed
capacity cut from the exact static domains. This is only the finite side:
the native graph must separately establish necessity of the Hall inequality. -/
theorem extract_hall (f : Frame) (hf : f ∈ residualFrames) (pp : List Edge)
    (hpp : pp ∈ ppChoices) (p : PPData) (hp : preparePP true (frameData f) pp = some p)
    (path : Bool) :
    ∃ U ∈ blankSubsets, hallCapacity (frameData f) p path U < hallNeed path U := by
  have h := residualHall f hf
  unfold frameHall at h
  have hpp' := (List.all_eq_true.mp h) pp hpp
  rw [hp] at hpp'
  have hb : path ∈ [false,true] := by cases path <;> simp
  have hs := (List.all_eq_true.mp hpp') path hb
  unfold shapeHall at hs
  obtain ⟨U,hU,hgap⟩ := List.any_eq_true.mp hs
  exact ⟨U,hU,of_decide_eq_true hgap⟩

theorem blankSubsets_count : blankSubsets.length = 63 := by decide +kernel

theorem blankSubsets_guard :
    (blankSubsets.all (fun U => decide U.Nodup && U.all (fun b => decide (b < 6)))) = true := by
  decide +kernel

theorem blankSubsets_nodup_bounds (U : List Nat) (hU : U ∈ blankSubsets) :
    U.Nodup ∧ ∀ b ∈ U, b < 6 := by
  have h := (List.all_eq_true.mp blankSubsets_guard) U hU
  have h' := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true h'.1,fun b hb => of_decide_eq_true ((List.all_eq_true.mp h'.2) b hb)⟩

/-- Concrete certificate: matching BB, D01 / shared masks 26,37. -/
def hallExamplePP : List Edge := [(0,5),(5,8)]
def hallExampleU : List Nat := [0,1,2,3]
def hallExample : Bool :=
  match preparePP true (frameData frame0) hallExamplePP with
  | none => false
  | some p => hallNeed false hallExampleU == 8 &&
    hallCapacity (frameData frame0) p false hallExampleU == 6

theorem hall_example : hallExample = true := by decide +kernel

end C9Loss4
#print axioms C9Loss4.supportColumn_mem
#print axioms C9Loss4.hallSupport_getD
#print axioms C9Loss4.residualHall
#print axioms C9Loss4.extract_hall
#print axioms C9Loss4.blankSubsets_count
#print axioms C9Loss4.blankSubsets_guard
#print axioms C9Loss4.blankSubsets_nodup_bounds
#print axioms C9Loss4.hall_example
#print axioms C9Loss4.hallReject0
#print axioms C9Loss4.hallReject1
#print axioms C9Loss4.hallReject2
#print axioms C9Loss4.hallReject3
#print axioms C9Loss4.hallReject4
#print axioms C9Loss4.hallReject5
#print axioms C9Loss4.hallReject6
#print axioms C9Loss4.hallReject7
#print axioms C9Loss4.hallReject8
#print axioms C9Loss4.hallReject9
#print axioms C9Loss4.hallReject10
#print axioms C9Loss4.hallReject11
#print axioms C9Loss4.hallReject12
#print axioms C9Loss4.hallReject13
#print axioms C9Loss4.hallReject14
#print axioms C9Loss4.hallReject15
#print axioms C9Loss4.hallReject16
#print axioms C9Loss4.hallReject17
#print axioms C9Loss4.hallReject18
#print axioms C9Loss4.hallReject19
#print axioms C9Loss4.hallReject20
