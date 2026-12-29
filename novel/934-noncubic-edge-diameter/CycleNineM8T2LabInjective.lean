/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual index/label inverse on active numerical vertices; no claim on inactive padding.
-/
import CycleNineM8T2ForwardRows
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

theorem nativeLab8_index (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V)
    (hP : univ.image P=T.L9s) (n : Nat)
    (hn : n<17+C9EightTwo.P T.numericFrame8) :
    T.nativeIndex8 P (T.nativeLab8 P n)=n := by
  by_cases hc : n<9
  · let i : Fin 9 := ⟨n,hc⟩
    change T.nativeIndex8 P (T.nativeLab8 P i.val)=i.val
    rw [T.nativeLab8_cycle,T.nativeIndex8_cycle]
  by_cases hx : n<17
  · let j : Fin 8 := ⟨n-9,by omega⟩
    let r := pairLabel8 (C9EightTwo.reps.getD j.val 0)
    have hfinite : ∀ j : Fin 8,
        let r := pairLabel8 (C9EightTwo.reps.getD j.val 0)
        r∈spokeReps9 {0} ∧ C9EightTwo.spoke r.val=9+j.val ∧
          C9EightTwo.rep r.val=r.val := by decide +kernel
    obtain ⟨hr,he,hrep⟩ := hfinite j
    change C9EightTwo.spoke r.val=9+(n-9) at he
    have hn' : C9EightTwo.spoke r.val=n := by omega
    rw [←hn',T.nativeLab8_spoke P r hr,T.nativeIndex8_spoke F hD P,hrep]
  · let u : Fin (C9EightTwo.P T.numericFrame8) := ⟨n-17,by omega⟩
    have he : 17+u.val=n := by change 17+(n-17)=n; omega
    rw [←he,T.nativeLab8_positive P u,T.nativeIndex8_positive P hP]

theorem nativeLab8_injOn (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V)
    (hP : univ.image P=T.L9s) {a b : Nat}
    (ha : a<17+C9EightTwo.P T.numericFrame8)
    (hb : b<17+C9EightTwo.P T.numericFrame8)
    (he : T.nativeLab8 P a=T.nativeLab8 P b) : a=b := by
  simpa only [T.nativeLab8_index F hD P hP a ha,T.nativeLab8_index F hD P hP b hb]
    using congrArg (T.nativeIndex8 P) he

#print axioms nativeLab8_index
#print axioms nativeLab8_injOn
end Cycle9Frame
end Erdos934Subcubic
