import Rank546CoverageReplay

namespace Tyler650.Rank546Coverage
open Finset

def thirdStates : List (Finset ℕ × Finset ℕ) :=
  secondStates.flatMap fun hf => branches hf.1 hf.2 (choices hf.1 hf.2)

theorem thirdStates_length : thirdStates.length=254 := by decide +kernel

def thirdState (i : Fin 254) : Finset ℕ × Finset ℕ :=
  thirdStates[i.val]'(by rw [thirdStates_length]; exact i.isLt)

def thirdOutputs (i : Fin 254) : List (List ℕ) :=
  let hf := thirdState i
  (searchMasks hf.1 hf.2 2).flatMap runMask

theorem coverage_from_third
    (h : ∀ i : Fin 254, (thirdOutputs i).all (fun a => decide (a∈survivorRanks))=true) :
    CoverageClosed := by
  intro i
  apply List.all_eq_true.mpr
  intro ranks hr
  obtain ⟨H,hMask,hRank⟩ := List.mem_flatMap.mp hr
  change H∈(branches (shardState i).1 (shardState i).2 (choices (shardState i).1 (shardState i).2)).flatMap
    (fun hf => searchMasks hf.1 hf.2 2) at hMask
  obtain ⟨hf,hfMem,hMask'⟩ := List.mem_flatMap.mp hMask
  have hState : hf∈thirdStates := by
    apply List.mem_flatMap.mpr
    refine ⟨shardState i,?_,hfMem⟩
    exact List.getElem_mem _
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hState
  let t : Fin 254 := ⟨j,by rw [←thirdStates_length]; exact hj⟩
  have ht : thirdState t=hf := he
  have hMem : ranks∈thirdOutputs t := by
    unfold thirdOutputs
    rw [ht]
    exact List.mem_flatMap.mpr ⟨H,hMask',hRank⟩
  exact List.all_eq_true.mp (h t) ranks hMem

#print axioms thirdStates_length
#print axioms coverage_from_third
end Tyler650.Rank546Coverage
