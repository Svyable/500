import Boundary
namespace Ryser.Exchange

/-- A Latin realization of the very same two selected orders. -/
def filled9 : Square 9 := fun i j =>
  let rows : Vector (Vector (Fin 9) 9) 9 := #v[
    #v[0,7,1,2,3,4,5,8,6], #v[4,1,3,6,8,7,0,2,5], #v[5,8,2,0,1,6,7,4,3],
    #v[6,4,5,3,0,2,8,1,7], #v[2,6,8,7,4,1,3,5,0], #v[1,3,0,8,7,5,2,6,4],
    #v[8,2,7,4,5,3,6,0,1], #v[3,0,4,5,6,8,1,7,2], #v[7,5,6,1,2,0,4,3,8]]
  (rows.get i).get j

theorem same_orders :
    Latin filled9 ∧ Transversal filled9 (cols id) ∧
    (∀ i, filled9 i i = sparse9 i i ∧ filled9 i (seed9 i) = sparse9 i (seed9 i)) ∧
    (holes filled9 seed9).length = 1 ∧ Repair filled9 seed9 3 ∧
    ∀ m, ¬ Repair sparse9 seed9 m := by
  have v := sparse_failure.2.1
  refine ⟨by unfold Latin; decide +kernel,by unfold Transversal; decide +kernel,
    by decide +kernel,by decide +kernel,?_,sparse_failure.2.2.2.2.2⟩
  exact .step v (by decide +kernel) 0 3 (by decide)
    (.step (swap_valid v _ _) (by decide +kernel) 1 8 (by decide)
      (.step (swap_valid (swap_valid v _ _) _ _) (by decide +kernel) 2 6 (by decide)
        (.done (by unfold Transversal; decide +kernel))))

end Ryser.Exchange
