import Bound
import General
set_option maxHeartbeats 0

namespace K26
theorem e26_5_unique (F : List Nat) (nd : F.Nodup)
    (lt : ∀ m ∈ F, m < 67108864) (no : No5 F) (len : F.length = 67058096) :
    ∃ h, h < 67108864 ∧ pc h = 3 ∧ ∀ x, x < 67108864 →
      (x ∈ F ↔ 6 ≤ pc x + pc (x &&& h)) := by
  obtain ⟨G,gn,gl,go,gs,gz,ge,back⟩ :=
    K21.General.reduce (q:=5) (by decide) F nd lt no
  apply back
  refine ⟨7,by decide,by decide,?_⟩
  intro x vx
  rw [(shifted_bound gn gl gs go gz).2 (ge.trans len)]
  change x ∈ P ↔ 6 ≤ wt x
  simp only [P,List.mem_filter,List.mem_range]
  exact ⟨fun h => of_decide_eq_true h.2,fun h => ⟨vx,decide_eq_true h⟩⟩
#print axioms e26_5_unique
end K26
