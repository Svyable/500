/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Native geometric tariff flags imply the stronger numeric reach bits.
Held candidate; no computed tariff or full frameGood claim yet.
-/
import CycleNineM8T2Index
import C9Loss4ArcSemantics
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

theorem raw4_near8 (g : C9Loss4.Graph) (u : Nat) (i : Fin 9) :
    (C9EightTwo.raw4 g u).testBit i.val=true ↔
      C9Loss4.near g (17+u) i.val 3=true ∨
      C9Loss4.near g (17+u) (i+1).val 3=true := by
  let reach3 := C9Loss4.reach g (C9Loss4.bit (17+u)) 3
  let P := fun k : Nat=> (reach3.testBit k=true ∨ reach3.testBit ((k+1)%9)=true) ∧ i.val=k
  have hs : ∀ a k : Nat,
      (if reach3.testBit k || reach3.testBit ((k+1)%9)
       then a|||C9Loss4.bit k else a).testBit i.val=true ↔
      a.testBit i.val=true ∨ P k := by
    intro a k
    cases hk : reach3.testBit k <;> cases hnext : reach3.testBit ((k+1)%9) <;>
      simp [hk,hnext,Nat.testBit_or,C9Loss4.bit_testBit_iff,P]
  have hh := C9Loss4.foldStep_bit_iff
    (fun a k=>if reach3.testBit k || reach3.testBit ((k+1)%9) then a|||C9Loss4.bit k else a)
    P i.val hs (List.range 9) 0
  change (C9EightTwo.raw4 g u).testBit i.val=true ↔ _
  rw [C9EightTwo.raw4,hh]
  constructor
  · rintro (h|⟨k,hk,hd,he⟩)
    · simp at h
    · subst k
      exact hd
  · intro h
    exact Or.inr ⟨i.val,List.mem_range.mpr i.isLt,h,rfl⟩

theorem native_directCover_near8 (_F : EightSpokeTwoContext T) (f : C9EightTwo.Frame)
    (idx : V→Nat)
    (hC : ∀ i : Fin 9,idx (T.C i)=i.val)
    (hcore : ∀ a∈T.CX9,∀ b∈T.CX9,G.Adj a b →
      ((C9EightTwo.core f).getD (idx a) 0).testBit (idx b)=true)
    (hchild : ∀ i : Fin 9,∀ z∈T.L9s,G.Adj (T.X i) z→
      ((C9EightTwo.core f).getD (idx (T.X i)) 0).testBit (idx z)=true ∧
      ((C9EightTwo.core f).getD (idx z) 0).testBit (idx (T.X i))=true)
    (z : V) (hz : z∈T.L9s) (i : Fin 9)
    (hflag : T.directCover9 i z=true) :
    C9Loss4.near (C9EightTwo.core f) (idx z) i.val 3=true ∨
      C9Loss4.near (C9EightTwo.core f) (idx z) (i+1).val 3=true := by
  let g := C9EightTwo.core f
  have hstep := fun a b ha hb h=>hcore a ha b hb h
  have htwo : ∀ k : Fin 9,k∈T.directLabels9 z →
      C9Loss4.RowWithin g (idx z) 2 (idx (T.C k)) := by
    intro k hk
    have hadj := T.mem_directLabels9.mp hk
    have h1 := (hchild k z hz hadj).2
    have h2 := hstep (T.X k) (T.C k) (T.X_mem_CX9 k) (T.C_mem_CX9 k) (T.CX k).symm
    exact .edge (.edge .zero h1) h2
  have hreach : ∀ k : Fin 9,C9Loss4.RowWithin g (idx z) 3 (idx (T.C k)) →
      C9Loss4.near g (idx z) k.val 3=true := by
    intro k h
    rw [hC k] at h
    exact C9Loss4.near_complete g _ _ _ h
  rcases (T.directCover9_spec i z).mp hflag with ⟨k,hk,hk'⟩|⟨k,hk,hk'⟩
  · have h := htwo k hk
    rcases hk' with hprev|hzero|hnext|hplus
    · rw [hprev] at h
      have he : G.Adj (T.C (i-1)) (T.C i) := (T.cyc_prev i).symm
      exact Or.inl (hreach i (.edge h (hstep _ _ (T.C_mem_CX9 _) (T.C_mem_CX9 _) he)))
    · rw [hzero] at h
      exact Or.inl (hreach i (.stay h))
    · rw [hnext] at h
      exact Or.inr (hreach (i+1) (.stay h))
    · rw [hplus] at h
      have he : G.Adj (T.C (i+2)) (T.C (i+1)) := by
        have hh : (i+1)+1=i+2 := (by decide +kernel : ∀ i : Fin 9,(i+1)+1=i+2) i
        have hb := (T.cyc_next (i+1)).symm
        rwa [hh] at hb
      exact Or.inr (hreach (i+1) (.edge h (hstep _ _ (T.C_mem_CX9 _) (T.C_mem_CX9 _) he)))
  · obtain ⟨r,hkr,hrz⟩ := T.mem_spokePathLabels9.mp hk
    have h1 := (hchild r z hz hrz).2
    have h2 := hstep (T.X r) (T.X k) (T.X_mem_CX9 r) (T.X_mem_CX9 k) hkr.symm
    have h3 := hstep (T.X k) (T.C k) (T.X_mem_CX9 k) (T.C_mem_CX9 k) (T.CX k).symm
    have h : C9Loss4.RowWithin g (idx z) 3 (idx (T.C k)) := .edge (.edge (.edge .zero h1) h2) h3
    rcases hk' with hzero|hnext
    · rw [hzero] at h
      exact Or.inl (hreach i h)
    · rw [hnext] at h
      exact Or.inr (hreach (i+1) h)

#print axioms raw4_near8
#print axioms native_directCover_near8
end Cycle9Frame
end Erdos934Subcubic
