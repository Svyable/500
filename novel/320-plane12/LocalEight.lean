import Parity

/-! All disjoint pairs of lines lying in flats can extend, even when
a disjoint pair including a line outside every flat cannot. -/
namespace ProofAtlas500.Plane12.LocalEight
open Finset
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

def left : Finset ℕ := {9,10,35,36}
def right : Finset ℕ := {4,11,13,22}
def witness : Finset ℕ := {5,7,15,17,18,19,20,21,23,24,25,27,30,33,34,38,39}

def table : List (Finset ℕ) := [
  {15,20,24,33},
  {15,21,23,34},
  {12,21,30,32},
  {12,22,29,33},
  {14,20,27,32},
  {14,22,26,34},
  {13,23,28,32},
  {13,25,26,33},
  {4,26,29,39},
  {6,20,31,39},
  {5,23,30,39},
  {9,22,25,39},
  {7,24,27,39},
  {8,21,28,39},
  {11,24,31,32},
  {11,25,29,34},
  {10,27,31,33},
  {10,28,30,34},
  {0,7,21,22},
  {0,13,16,20},
  {1,5,20,22},
  {1,11,16,21},
  {2,4,20,21},
  {2,10,16,22},
  {0,8,24,25},
  {0,14,17,23},
  {1,6,23,25},
  {1,12,17,24},
  {3,4,23,24},
  {3,10,17,25},
  {0,9,27,28},
  {0,15,18,26},
  {2,6,26,28},
  {2,12,18,27},
  {3,5,26,27},
  {3,11,18,28},
  {1,9,30,31},
  {1,15,19,29},
  {2,8,29,31},
  {2,14,19,30},
  {3,7,29,30},
  {3,13,19,31},
  {4,18,19,32},
  {5,17,19,33},
  {6,16,19,34},
  {7,17,18,34},
  {8,16,18,33},
  {9,16,17,32},
  {10,15,32,39},
  {11,14,33,39},
  {12,13,34,39},
  {4,11,13,22},
  {5,10,13,21},
  {7,10,11,20},
  {4,12,14,25},
  {6,10,14,24},
  {8,10,12,23},
  {5,12,15,28},
  {6,11,15,27},
  {9,11,12,26},
  {7,14,15,31},
  {8,13,15,30},
  {9,13,14,29},
  {4,9,33,34},
  {5,8,32,34},
  {6,7,32,33},
  {0,1,4,10},
  {0,2,5,11},
  {0,3,6,12},
  {1,2,7,13},
  {1,3,8,14},
  {2,3,9,15},
  {4,5,7,16},
  {4,6,8,17},
  {5,6,9,18},
  {7,8,9,19},
  {9,10,35,36},
  {8,11,35,37},
  {7,12,35,38},
  {0,19,35,39},
  {6,13,36,37},
  {5,14,36,38},
  {1,18,36,39},
  {4,15,37,38},
  {2,17,37,39},
  {3,16,38,39},
  {10,18,29,37},
  {10,19,26,38},
  {11,19,23,36},
  {11,17,30,38},
  {12,19,20,37},
  {12,16,31,36},
  {13,17,27,35},
  {13,18,24,38},
  {14,18,21,35},
  {14,16,28,37},
  {15,16,25,35},
  {15,17,22,36},
  {3,21,33,36},
  {3,20,34,35},
  {3,22,32,37},
  {6,22,30,35},
  {9,21,24,37},
  {8,20,26,36},
  {17,20,28,29},
  {17,21,26,31},
  {4,28,31,35},
  {1,26,32,35},
  {2,23,33,35},
  {5,24,29,35},
  {7,23,26,37},
  {16,24,26,30},
  {4,27,30,36},
  {6,21,29,38},
  {5,25,31,37},
  {7,25,28,36},
  {8,22,27,38},
  {9,20,23,38},
  {16,23,27,29},
  {18,20,25,30},
  {18,22,23,31},
  {19,21,25,27},
  {19,22,24,28},
  {0,29,32,36},
  {2,24,34,36},
  {2,25,32,38},
  {0,30,33,37},
  {0,31,34,38},
  {1,27,34,37},
  {1,28,33,38}]

theorem pair_data :
    left ∈ table ∧ right ∈ table ∧ Disjoint left right ∧
    ∀ L ∈ table, L ⊆ range 40 := by
  decide +kernel

theorem no_spread (S : Finset (Finset ℕ)) (sub : ∀ L ∈ S, L ∈ table)
    (a : left ∈ S) (b : right ∈ S)
    (part : ∀ x ∈ range 40, ∃! L, L ∈ S ∧ x ∈ L) : False := by
  exact odd_obstruction (range 40) table left right witness
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    S sub a b (fun L hl => pair_data.2.2.2 L (sub L hl)) part

def selected : Finset (Finset ℕ) :=
  {{0,1,2,4,5,7,10,11,13,16,20,21,22},
   {0,1,3,4,6,8,10,12,14,17,23,24,25},
   {0,2,3,5,6,9,11,12,15,18,26,27,28},
   {1,2,3,7,8,9,13,14,15,19,29,30,31},
   {4,5,6,7,8,9,16,17,18,19,32,33,34},
   {4,9,11,12,13,14,22,25,26,29,33,34,39},
   {5,8,10,12,13,15,21,23,28,30,32,34,39},
   {6,7,10,11,14,15,20,24,27,31,32,33,39}}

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

private def base : Finset ℕ := {0,1,2,4,5,7,10,11,13,16,20,21,22}

-- Lines on x that meet L are forced inside every flat containing x and L.
private def cone (L : Finset ℕ) (x : ℕ) :=
  ((star x).filter fun M => decide ((L ∩ M).Nonempty)).toFinset.biUnion id

private theorem test : ∀ L ∈ table, L ⊆ base →
    ∃ M ∈ table, Disjoint L M ∧ ∀ x ∈ M,
      (cone L x).card = 13 ∧
      (cone L x ∈ selected ∨ ∃ N ∈ table,
        2 ≤ (N ∩ cone L x).card ∧ ¬ N ⊆ cone L x) := by
  decide +kernel

theorem all_eight (A : Finset ℕ) : A ∈ selected ↔ exampleDesign.Flat A := by
  refine ⟨selected_eight.2.1 A,fun ha => ?_⟩
  have hb : base ∈ selected := by decide +kernel
  by_cases eq : A = base
  · exact eq.symm ▸ hb
  have hl := exampleDesign.flat_pair ha (selected_eight.2.1 _ hb) eq
  obtain ⟨M,hm,dis,good⟩ := test (A ∩ base) (List.mem_toFinset.mp hl) inter_subset_right
  have ml : M ∈ exampleDesign.lines := List.mem_toFinset.mpr hm
  obtain ⟨x,xm,xa⟩ : ∃ x ∈ M, x ∈ A := by
    rcases exampleDesign.flat_meets ha ml with one|sub
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (M ∩ A).card by omega)
      exact ⟨x,mem_inter.mp hx⟩
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < M.card by rw [exampleDesign.four M ml]; decide)
      exact ⟨x,hx,sub hx⟩
  have sub : cone (A ∩ base) x ⊆ A := by
    intro y hy
    obtain ⟨N,hn,yn⟩ := mem_biUnion.mp hy
    simp only [List.mem_toFinset,List.mem_filter,star,decide_eq_true_eq] at hn
    obtain ⟨⟨nt,xn⟩,z,hz⟩ := hn
    obtain ⟨zl,zn⟩ := mem_inter.mp hz
    have za := (mem_inter.mp zl).1
    have line : N ∈ exampleDesign.lines := List.mem_toFinset.mpr nt
    rcases exampleDesign.flat_meets ha line with one|s
    · have zx := card_le_one.mp one.le z (mem_inter.mpr ⟨zn,za⟩) x (mem_inter.mpr ⟨xn,xa⟩)
      exact (disjoint_left.mp dis zl (zx.symm ▸ xm)).elim
    · exact s yn
  obtain ⟨size,rest⟩ := good x xm
  have same := eq_of_subset_of_card_le sub (by rw [size,ha.2.1])
  rw [same] at rest
  rcases rest with ok|⟨N,hn,ge,bad⟩
  · exact ok
  · exact (bad (ha.2.2 N (List.mem_toFinset.mpr hn) ge)).elim

#print axioms all_eight
#print axioms selected_eight
#print axioms no_pair_extension
end ProofAtlas500.Plane12.LocalEight
