import Parity

namespace ProofAtlas500.Plane12.Eight
open Finset
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

def selected : Finset (Finset ℕ) :=
  {{0,2,3,4,5,6,12,13,14,20,21,22,23},
   {0,2,7,8,9,10,12,13,15,24,25,26,27},
   {0,3,4,7,8,11,16,17,18,20,24,28,29},
   {0,5,6,9,10,11,16,17,19,21,25,30,31},
   {1,2,3,5,7,9,16,18,19,22,26,32,33},
   {1,2,4,6,8,10,17,18,19,23,27,34,35},
   {1,3,6,8,9,11,12,14,15,28,30,32,34},
   {1,4,5,7,10,11,13,14,15,29,31,33,35}}

def star (x : ℕ) := table.filter fun L => decide (x ∈ L)

private theorem joins : ∀ x ∈ range 40, ∀ y ∈ range 40, x ≠ y →
    ((star x).filter (fun L => decide (y ∈ L))).length = 1 := by
  decide +kernel

def exampleDesign : Design ℕ where
  X := range 40
  lines := table.toFinset
  size := card_range _
  inside := fun L hl => pair_data.2.2.2 L (List.mem_toFinset.mp hl)
  four := by
    have h : ∀ L ∈ table, L.card = 4 := by decide +kernel
    exact fun L hl => h L (List.mem_toFinset.mp hl)
  join := by
    intro x hx y hy ne
    obtain ⟨L,h⟩ := List.length_eq_one_iff.mp (joins x hx y hy ne)
    have e (M : Finset ℕ) : M ∈ table.toFinset ∧ x ∈ M ∧ y ∈ M ↔ M = L := by
      rw [← List.mem_singleton,← h]
      simp [star,and_comm]
    exact ⟨L,(e L).mpr rfl,fun M hm => (e M).mp hm⟩

theorem selected_eight : selected.card = 8 ∧
    (∀ A ∈ selected, exampleDesign.Flat A) ∧ exampleDesign.BoundedLines selected := by
  have sz : ∀ A ∈ selected, A ⊆ range 40 ∧ A.card = 13 := by decide +kernel
  have h : ∀ L ∈ table, (∀ A ∈ selected, 2 ≤ (L ∩ A).card → L ⊆ A) ∧
      (selected.filter fun A => L ⊆ A).card ≤ 2 := by decide +kernel
  exact ⟨by decide +kernel,fun A ha => ⟨(sz A ha).1,(sz A ha).2,
    fun L hl => (h L (List.mem_toFinset.mp hl)).1 A ha⟩,
    fun L hl => (h L (List.mem_toFinset.mp hl)).2⟩

theorem no_pair_extension : ¬ exampleDesign.PairExtension := by
  intro h
  obtain ⟨S,⟨sub,part⟩,a,b⟩ := h left (List.mem_toFinset.mpr pair_data.1)
    right (List.mem_toFinset.mpr pair_data.2.1) pair_data.2.2.1
  exact no_spread S (fun _ hl => List.mem_toFinset.mp (sub hl)) a b part

theorem no_ambient : ¬ Nonempty exampleDesign.Ambient := by
  rintro ⟨H⟩
  exact no_pair_extension (exampleDesign.ambient_extension H)

#print axioms exampleDesign
#print axioms selected_eight
#print axioms no_pair_extension
#print axioms no_ambient
end ProofAtlas500.Plane12.Eight
