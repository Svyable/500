import Spread

/-! An odd set detects a disjoint pair with no common spread. -/
namespace ProofAtlas500.Plane12
open Finset

theorem odd_obstruction {P : Type} [DecidableEq P]
    (X : Finset P) (lines : List (Finset P)) (A B W : Finset P)
    (sub : W ⊆ X) (odd : ¬ 2 ∣ W.card)
    (parity : ∀ L ∈ lines, 2 ∣ (W ∩ L).card ∨
      (L ≠ A ∧ (L ∩ A).Nonempty) ∨ (L ≠ B ∧ (L ∩ B).Nonempty))
    (S : Finset (Finset P)) (inL : ∀ L ∈ S, L ∈ lines) (a : A ∈ S) (b : B ∈ S)
    (inside : ∀ L ∈ S, L ⊆ X) (partition : ∀ x ∈ X, ∃! L, L ∈ S ∧ x ∈ L) : False := by
  have eq {L M : Finset P} (hl : L ∈ S) (hm : M ∈ S) (h : (L ∩ M).Nonempty) : L = M := by
    obtain ⟨x,hx⟩ := h
    obtain ⟨xl,xm⟩ := mem_inter.mp hx
    obtain ⟨_,_,uniq⟩ := partition x (inside L hl xl)
    exact (uniq L ⟨hl,xl⟩).trans (uniq M ⟨hm,xm⟩).symm
  have even : ∀ L ∈ S, 2 ∣ (W ∩ L).card := by
    intro L hl
    rcases parity L (inL L hl) with h|h|h
    · exact h
    · exact (h.1 (eq hl a h.2)).elim
    · exact (h.1 (eq hl b h.2)).elim
  have sum : (∑ L ∈ S, (W ∩ L).card) = W.card := by
    calc
      _ = ∑ L ∈ S, ∑ x ∈ W, if x ∈ L then 1 else 0 := by
        simp only [sum_ite_mem _ _ (fun _ => (1 : ℕ)),sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
      _ = ∑ _x ∈ W, 1 := by
        rw [sum_comm]
        refine sum_congr rfl fun x hx => ?_
        obtain ⟨L,⟨hl,xl⟩,uniq⟩ := partition x (sub hx)
        rw [sum_eq_single_of_mem L hl,ite_eq_left xl]
        exact fun M hm ne => ite_eq_right fun xm => ne (uniq M ⟨hm,xm⟩)
      _ = _ := by simp
  exact odd (sum ▸ dvd_sum even)

namespace Eight
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def left : Finset ℕ := {0,1,38,39}
def right : Finset ℕ := {2,3,5,22}
def witness : Finset ℕ := {4,6,8,10,15,16,17,18,19,20,21,26,29,30,36}

def table : List (Finset ℕ) := [
  {0,1,38,39},
  {0,2,12,13},
  {0,3,4,20},
  {0,5,6,21},
  {0,7,8,24},
  {0,9,10,25},
  {0,11,16,17},
  {0,14,22,23},
  {0,15,26,27},
  {0,18,28,29},
  {0,19,30,31},
  {0,32,35,36},
  {0,33,34,37},
  {1,2,18,19},
  {1,3,9,32},
  {1,4,10,35},
  {1,5,7,33},
  {1,6,8,34},
  {1,11,14,15},
  {1,12,28,30},
  {1,13,29,31},
  {1,16,22,26},
  {1,17,23,27},
  {1,20,25,36},
  {1,21,24,37},
  {2,3,5,22},
  {2,4,6,23},
  {2,7,9,26},
  {2,8,10,27},
  {2,11,36,39},
  {2,14,20,21},
  {2,15,24,25},
  {2,16,32,33},
  {2,17,34,35},
  {2,28,31,37},
  {2,29,30,38},
  {3,6,12,14},
  {3,7,16,18},
  {3,8,11,28},
  {3,10,36,38},
  {3,13,21,23},
  {3,15,30,34},
  {3,17,24,29},
  {3,19,26,33},
  {3,25,35,37},
  {3,27,31,39},
  {4,5,13,14},
  {4,7,11,29},
  {4,8,17,18},
  {4,9,37,39},
  {4,12,21,22},
  {4,15,31,33},
  {4,16,24,28},
  {4,19,27,34},
  {4,25,32,38},
  {4,26,30,36},
  {5,8,37,38},
  {5,9,16,19},
  {5,10,11,31},
  {5,12,20,23},
  {5,15,29,35},
  {5,17,25,30},
  {5,18,26,32},
  {5,24,34,39},
  {5,27,28,36},
  {6,7,36,37},
  {6,9,11,30},
  {6,10,17,19},
  {6,13,20,22},
  {6,15,28,32},
  {6,16,25,31},
  {6,18,27,35},
  {6,24,33,38},
  {6,26,29,39},
  {7,10,13,15},
  {7,12,25,27},
  {7,14,31,35},
  {7,17,20,28},
  {7,19,22,32},
  {7,21,34,38},
  {7,23,30,39},
  {8,9,12,15},
  {8,13,25,26},
  {8,14,30,32},
  {8,16,20,29},
  {8,19,23,35},
  {8,21,33,39},
  {8,22,31,36},
  {9,13,24,27},
  {9,14,28,34},
  {9,17,21,31},
  {9,18,22,33},
  {9,20,35,38},
  {9,23,29,36},
  {10,12,24,26},
  {10,14,29,33},
  {10,16,21,30},
  {10,18,23,34},
  {10,20,32,37},
  {10,22,28,39},
  {11,12,32,34},
  {11,13,33,35},
  {11,18,20,24},
  {11,19,21,25},
  {11,22,27,37},
  {11,23,26,38},
  {12,16,35,39},
  {12,17,33,36},
  {12,18,31,38},
  {12,19,29,37},
  {13,16,34,36},
  {13,17,32,39},
  {13,18,30,37},
  {13,19,28,38},
  {14,16,27,38},
  {14,17,26,37},
  {14,18,25,39},
  {14,19,24,36},
  {15,16,23,37},
  {15,17,22,38},
  {15,18,21,36},
  {15,19,20,39},
  {20,26,31,34},
  {20,27,30,33},
  {21,26,28,35},
  {21,27,29,32},
  {22,24,30,35},
  {22,25,29,34},
  {23,24,31,32},
  {23,25,28,33}]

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

end Eight

#print axioms odd_obstruction
#print axioms Eight.pair_data
#print axioms Eight.no_spread
end ProofAtlas500.Plane12
