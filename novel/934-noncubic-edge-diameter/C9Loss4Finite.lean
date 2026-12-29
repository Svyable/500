/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Finite local-clause certificate, not a native graph correspondence or h(4,3) closure.
-/
module
public import C9Loss4Model
@[expose] public section

namespace C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000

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
