import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Insert

set_option autoImplicit false
set_option warningAsError true

namespace Kleitman13

/-- Source indices can move left and additional indices can be inserted. -/
def PrefixDom {α : Type*} [LE α] : List α → List α → Prop
  | _, [] => True
  | [], _ :: _ => False
  | a :: A, b :: B => a ≤ b ∧ PrefixDom A B

/-- The inclusion and single-coordinate left shift properties needed by a
nonuniform matching normalization. -/
structure ShiftUpset {α : Type*} [DecidableEq α] [LinearOrder α]
    (F : Finset (Finset α)) : Prop where
  upset : ∀ {S T : Finset α}, S ∈ F → S ⊆ T → T ∈ F
  shift : ∀ {i j : α} {S : Finset α}, i < j → i ∉ S → j ∈ S →
    S ∈ F → insert i (S.erase j) ∈ F

/-- Insertion and left shift imply all of the rank-based omission rules
used by the certificate. The prefix carries the already-fixed coordinates. -/
theorem transfer_prefix {α : Type*} [DecidableEq α] [LinearOrder α]
    {F : Finset (Finset α)} (hF : ShiftUpset F) {A B : List α}
    (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·)) (hD : PrefixDom A B)
    (P : Finset α) (hP : ∀ p ∈ P, ∀ a ∈ A, p < a)
    (hmem : P ∪ B.toFinset ∈ F) : P ∪ A.toFinset ∈ F := by
  induction B generalizing A P with
  | nil =>
    apply hF.upset hmem
    simp
  | cons b B ih =>
    cases A with
    | nil => exact False.elim hD
    | cons a A =>
      have haLists := List.pairwise_cons.mp hA
      have hbLists := List.pairwise_cons.mp hB
      have hab : a ≤ b := hD.1
      have hPa : ∀ p ∈ P, p < a := fun p hp => hP p hp a (by simp)
      have hbP : b ∉ P := by
        intro hb
        exact (not_lt_of_ge hab) (hPa b hb)
      have hbB : b ∉ B.toFinset := by
        intro hb
        exact (lt_irrefl b) (hbLists.1 b (List.mem_toFinset.mp hb))
      have hbMem : b ∈ P ∪ (b :: B).toFinset := by simp
      have hsource : P ∪ (b :: B).toFinset = insert b (P ∪ B.toFinset) := by
        ext z; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
      have hnext : insert a P ∪ B.toFinset ∈ F := by
        rcases lt_or_eq_of_le hab with hl | rfl
        · have haNot : a ∉ P ∪ (b :: B).toFinset := by
            simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
            rintro (h|h|h)
            · exact lt_irrefl a (hPa a h)
            · exact (ne_of_lt hl) h
            · exact (not_lt_of_ge hab) (hbLists.1 a h)
          have hh := hF.shift hl haNot hbMem hmem
          rw [hsource] at hh
          have hbPB : b ∉ P ∪ B.toFinset := by simp [hbP,hbB]
          rw [Finset.erase_insert hbPB] at hh
          have heq : insert a P ∪ B.toFinset = insert a (P ∪ B.toFinset) := by
            ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
          rwa [heq]
        · have heq : insert a P ∪ B.toFinset = insert a (P ∪ B.toFinset) := by
            ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
          rwa [heq, ← hsource]
      have hP' : ∀ p ∈ insert a P, ∀ v ∈ A, p < v := by
        intro p hp v hv
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact haLists.1 v hv
        · exact hP p hp v (List.mem_cons_of_mem _ hv)
      have hh := ih haLists.2 hbLists.2 hD.2 (insert a P) hP' hnext
      have heq : P ∪ (a :: A).toFinset = insert a P ∪ A.toFinset := by
        ext z; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
      rwa [heq]

/-- If the source list is omitted, every coordinatewise rightward subset
represented by the target list is forced omitted. -/
theorem forced_omission {α : Type*} [DecidableEq α] [LinearOrder α]
    {F : Finset (Finset α)} (hF : ShiftUpset F) {A B : List α}
    (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·)) (hD : PrefixDom A B)
    (hm : A.toFinset ∉ F) : B.toFinset ∉ F := by
  intro h
  apply hm
  simpa using transfer_prefix hF hA hB hD ∅ (by simp) (by simpa using h)

#print axioms transfer_prefix
#print axioms forced_omission

end Kleitman13
