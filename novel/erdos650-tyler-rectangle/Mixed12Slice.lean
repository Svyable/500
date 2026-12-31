import Mixed12RankCoverReplay
import Mixed12CatalogReplay
namespace Tyler650.Mixed12

def eligible (P : Pattern) : Bool :=
  decide (5≤(goodPairs P).length) && decide ((sumReps P).length≤7) &&
    !(extendible P) && !(fastBad P)

def nominalSlice (a b : Cell) : List Pattern :=
  if a<b then ((later b).flatMap fun c => (later c).map fun d => ![a,b,c,d]).flatMap
    (fun h => (plans h).filter eligible)
  else []

theorem nominal_slice_mem {a : Cell} {P : Pattern} (h : P∈nominal a) :
    ∃ b : Cell, P∈nominalSlice a b := by
  obtain ⟨h',hh',hP⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb,hh'⟩ := List.mem_flatMap.mp hh'
  refine ⟨b,?_⟩
  have hab : a<b := of_decide_eq_true (List.mem_filter.mp hb).2
  rw [nominalSlice,if_pos hab]
  exact List.mem_flatMap.mpr ⟨h',hh',hP⟩

theorem nominal_cover_of_slices
    (h : ∀ a b : Cell, (nominalSlice a b).all (fun P => decide (P∈hardCatalog))=true) :
    ∀ a : Cell, ∀ P∈nominal a, P∈hardCatalog := by
  intro a P hP
  obtain ⟨b,hb⟩ := nominal_slice_mem hP
  have hh := List.all_eq_true.mp (h a b) P hb
  simpa using hh

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem nominal_worst_slice : (nominalSlice 0 1).all (fun P => decide (P∈hardCatalog))=true := by
  decide +kernel

#print axioms nominal_slice_mem
#print axioms nominal_cover_of_slices
#print axioms nominal_worst_slice
end Tyler650.Mixed12
