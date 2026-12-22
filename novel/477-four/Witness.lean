import Model
namespace Four

private def p : Seq := fun i => [0,15,17,16,14,12,11,13,4,7,2,10,9,1,3,6,0,0][i]?.getD 0
private def depth : Seq := fun i => [0,7,2,2,4,12,5,9,5,10,3,4,11,8,3,6,1,1][i]?.getD 0

theorem attain : ∃ u, Chain 17 u ∧ Short 17 u := by
  have check : ∀ i : Fin 18, 0 < i.val →
      p i ≤ 17 ∧ depth (p i) < depth i ∧ (p i=0 → i.val=16 ∨ i.val=17) ∧
      (∀ j : Fin 18, 0 < j.val → p i ≠ 0 → p i=p j → i.val=j.val) ∧
      (w p (w p i)=i.val ∨ w p (w p (w p i))=i.val) := by decide +kernel
  have data (i : Nat) (a : i ∈ labels 17) := check ⟨i,Nat.lt_succ_of_le (mem.mp a).2⟩ (mem.mp a).1
  refine ⟨p,⟨⟨rfl,fun i a => (data i a).1,⟨depth,fun i a => (data i a).2.1⟩,?_⟩,
    ⟨16,17,fun i a => (data i a).2.2.1⟩,
    fun i a j b => (data i a).2.2.2.1 ⟨j,Nat.lt_succ_of_le (mem.mp b).2⟩ (mem.mp b).1⟩,
    fun i a => (data i a).2.2.2.2⟩
  decide +kernel
end Four
