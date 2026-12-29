/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9EightTwoModel
@[expose] public section
namespace C9EightTwo
open C9Loss4

/-- Reject before enumerating any blank-to-blank edge shapes. -/
def rejectPre (f : Frame) (d : Data) (pp : List Edge) : Bool :=
  match prepare f d pp with
  | none => true
  | some p => farKnown (outerUpper f p.g) (baseEdges f) || !localCrossOK f d p

theorem rejectPre_implies_rejectPP (f : Frame) (d : Data) (pp : List Edge)
    (h : rejectPre f d pp=true) : rejectPP f d pp=true := by
  cases hp : prepare f d pp with
  | none => simp [rejectPP,hp]
  | some p =>
    simp only [rejectPre,hp,Bool.or_eq_true_iff] at h
    rcases h with hf | hl
    · simp [rejectPP,hp,hf]
    · cases hc : localCrossOK f d p with
      | false => simp [rejectPP,hp,hc]
      | true => simp [hc] at hl

def rejectPreFrame (f : Frame) : Bool :=
  let d := data f
  (ppChoices f d).all (rejectPre f d)

theorem rejectPreFrame_implies_rejectFrame (f : Frame)
    (h : rejectPreFrame f=true) : rejectFrame f=true := by
  have h₁ : (ppChoices f (data f)).all (rejectPP f (data f))=true := by
    simp only [rejectPreFrame,List.all_eq_true] at h ⊢
    intro pp hp
    exact rejectPre_implies_rejectPP f (data f) pp (h pp hp)
  simp [rejectFrame,h₁]

#print axioms rejectPre_implies_rejectPP
#print axioms rejectPreFrame_implies_rejectFrame
end C9EightTwo
