import Sharp

namespace Hex.Twist

abbrev Q := Fin 33
def a (x : Q) := x + 1
def A (x : Q) := x - 1
def twist (x : Q) : Q :=
  if x = 0 then 2 else if x = 2 then 0 else
  if x = 4 then 6 else if x = 6 then 8 else if x = 8 then 4 else x
def b (x : Q) := twist x + 14
def untwist (x : Q) : Q :=
  if x = 0 then 2 else if x = 2 then 0 else
  if x = 4 then 8 else if x = 8 then 6 else if x = 6 then 4 else x
def B (x : Q) := untwist (x - 14)
abbrev graph := Edge a b

theorem invA : Inverses a A := by constructor <;> decide +kernel
theorem invB : Inverses b B := by constructor <;> decide +kernel

theorem disjoint : Separate a b := by
  constructor
  · unfold Function.Injective; decide +kernel
  · unfold Function.Injective; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def out (x : Q) := [x,a x,b x]
def back (x : Q) := [x,A x,B x]

theorem forward (i j : Q) (h : graph i j) : j ∈ out i := by
  simp only [out,List.mem_cons,List.not_mem_nil]
  unfold graph Edge at h
  grind only

theorem backward (i j : Q) (h : graph i j) : i ∈ back j := by
  rcases h with rfl | rfl | rfl <;> simp [back,invA.left,invB.left]

set_option maxHeartbeats 6000000

theorem count : (List.finRange 33).countP (fun x => a (b x) != b (a x)) = 10 := by
  decide +kernel

/-- The greatest integer defect strictly below 33/3, with no shorter target. -/
theorem nearThreshold : Hit graph ∧ ¬ Sized graph 2 ∧ ¬ Sized graph 4 := by
  refine ⟨?_, reject (k := 1) forward backward (by decide +kernel),
    reject (k := 3) forward backward (by decide +kernel)⟩
  apply Classical.byContradiction
  intro h
  have he := defectBound disjoint invA invB h
  rw [count] at he
  omega

#print axioms count
#print axioms nearThreshold
end Hex.Twist
