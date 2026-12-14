import Probe
set_option autoImplicit false
namespace Difference
def twoChain (x y : Bool) := x = false ∨ y = true

-- The same exact initial table and the same noisy readings are possible
-- for opposite orders at spread two. Even with one unit of absolute error
-- at each point there is no universal decoder for the directed order.
theorem spread_two :
    let L := [false,true]
    let R := twoChain
    let S := rev R
    OrderLaw R ∧ OrderLaw S ∧ R ≠ S ∧ dist L R = dist L S ∧
    ∃ e f : Bool → Int,
      (∀ x y, e x - e y ≤ 2 ∧ f x - f y ≤ 2) ∧
      ∀ x, (dist (plus L) (extend R) none (some x) : Int) + e x = 3 ∧
        (dist (plus L) (extend S) none (some x) : Int) + f x = 3 := by
  let e := fun b : Bool => if b then (-1 : Int) else 1
  have h : OrderLaw twoChain := by unfold OrderLaw twoChain; decide
  refine ⟨h,(reverse_realizes (R := twoChain) (L := [false,true]) ⟨h,rfl⟩).1,?_,?_,
    e,fun x => -e x,?_,?_⟩
  · intro p
    have t := congrFun (congrFun p false) true
    simp [rev,twoChain] at t
  · funext x y
    exact (reverse_dist _ _ _ _).symm
  · intro x y
    cases x <;> cases y <;> simp [e]
  · intro x
    cases x <;> simp [probe_value,clock,count,past,e,rev,twoChain]
end Difference
