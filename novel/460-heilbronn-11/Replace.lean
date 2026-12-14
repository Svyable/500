import Replacement.Case0
import Replacement.Case1
import Replacement.Case2
import Replacement.Case3
import Replacement.Case4
import Replacement.Case5
import Replacement.Case6
import Replacement.Case7
import Replacement.Case8
import Replacement.Case9
import Replacement.Case10
namespace ProofAtlas500.Heilbronn

theorem global_replacement (p : Int × Int) (hp : p ∈ points) (x y d : Int)
    (hd : 0 < d) (xl : 0 ≤ x) (xh : x ≤ 6*d) (yl : 0 ≤ y) (yh : y ≤ 9*d)
    (hs : replacementSafe p x y d) : x = p.1*d ∧ y = p.2*d := by
  simp only [points, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact replace_0 x y d hd xl xh yl yh hs
  · exact replace_1 x y d hd xl xh yl yh hs
  · exact replace_2 x y d hd xl xh yl yh hs
  · exact replace_3 x y d hd xl xh yl yh hs
  · exact replace_4 x y d hd xl xh yl yh hs
  · exact replace_5 x y d hd xl xh yl yh hs
  · exact replace_6 x y d hd xl xh yl yh hs
  · exact replace_7 x y d hd xl xh yl yh hs
  · exact replace_8 x y d hd xl xh yl yh hs
  · exact replace_9 x y d hd xl xh yl yh hs
  · exact replace_10 x y d hd xl xh yl yh hs

#print axioms global_replacement
end ProofAtlas500.Heilbronn
