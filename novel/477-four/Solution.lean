import Frequency
import Walecki
import Tickets
import Prices
import Witness
namespace Four

theorem sharp : PathTarget := by
  refine ⟨fun n u h s => ?_,attain⟩
  have t := pathTail h s
  exact Nat.le_of_not_gt fun g => middle h s g t

/-- Labels in cycles of length four or more. -/
def long (n : Nat) (u : Seq) := (labels n).filter fun i =>
  w u (w u i) != i && w u (w u (w u i)) != i

theorem many {n : Nat} {u : Seq} (t : Chain n u) :
    n ≤ 27 + 18*(long n u).length := by
  by_cases e : n ≤ 8
  · omega
  obtain ⟨a,b,h⟩ := t.root
  let free := a::b::long n u
  have nz (i) (v : i ∈ labels n) (out : i ∉ free) : u i ≠ 0 :=
    fun z => out (by have := h i v z; simp [free];omega)
  have p := pressure t.toTree (by omega) free nz
    (fun i l out j k _ => t.thin i l j k (nz i l out)) (by
      intro i l out
      apply Classical.byContradiction
      intro bad
      unfold brief at bad
      have f : i ∈ long n u := List.mem_filter.mpr ⟨l,by simp;omega⟩
      exact out (by simp [free,f]))
  simp only [free,List.length_cons] at p
  omega

#print axioms sharp
#print axioms many
#print axioms pressure
#print axioms frequency
#print axioms half
#print axioms matching
end Four
