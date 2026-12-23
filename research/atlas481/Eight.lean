import Orbits
namespace Bridge
def points8 : Fin 9 → ZMod 73 := ![1,2,4,8,16,32,64,55,37]

set_option maxHeartbeats 4000000 in
theorem sharpEight : Perfect points8 := by
  constructor
  · unfold Function.Injective
    decide +kernel
  · have check : ∀ z : ZMod 73, z ≠ 0 →
        ∃ i j : Fin 9, points8 i - points8 j = z ∧
        ∀ a b : Fin 9, points8 a - points8 b = z → a = i ∧ b = j := by
      decide +kernel
    intro z nz
    obtain ⟨i,j,h,u⟩ := check z nz
    exact ⟨(i,j),h,fun t e => Prod.ext (u _ _ e).1 (u _ _ e).2⟩
#print axioms sharpEight
end Bridge
