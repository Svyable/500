import QuotientBridge
import SubtreeValue

/-! The actual compiler fixture has visible rows [128,192,160,80,104,148,255]
and used mask 254. We check its two reveal branches against arbitrary policies. -/

namespace MatchingBridge
open Matching

private theorem at253 (p : MatchingSpec.Policy) (s : List Nat) :
    Plays (.choose .done (.gain 1569 .done))
      (pathScore p s [1,2,3,4,5,6,7] [(1569,[253])]) := by
  change Plays _ (1569 * (if legal [1,2,3,4,5,6,7] 253 (p (253 :: s)) then 1 else 0) + 0)
  by_cases ok : legal [1,2,3,4,5,6,7] 253 (p (253 :: s))
  · rw [if_pos ok]
    exact .right (.gain _ .done)
  · rw [if_neg ok]
    exact .left .done

private theorem at254 (p : MatchingSpec.Policy) (s : List Nat) :
    Plays .done (pathScore p s [1,2,3,4,5,6,7] [(1569,[254])]) := by
  have no (i : Nat) : ¬ legal [1,2,3,4,5,6,7] 254 i := by
    intro h
    have z : i = 0 := by
      have n := h.2.1
      simp at n
      have l := h.1
      omega
    have bad := h.2.2
    rw [z] at bad
    contradiction
  change Plays _ (1569 * (if legal [1,2,3,4,5,6,7] 254 (p (254 :: s)) then 1 else 0) + 0)
  rw [if_neg (no _)]
  exact .done

theorem actual_subtree_cover :
    Covers actualSubtree.game [1,2,3,4,5,6,7] [(1569,[253]),(1569,[254])] := by
  intro p s
  change Plays (.see (.see .done (.choose .done (.gain 1569 .done))) .done)
    (pathScore p s [1,2,3,4,5,6,7] [(1569,[253])] +
      pathScore p s [1,2,3,4,5,6,7] [(1569,[254])])
  simpa only [Nat.zero_add] using Plays.see (Plays.see Plays.done (at253 p s)) (at254 p s)

theorem actual_subtree_optimum (p : MatchingSpec.Policy) (s : List Nat) :
    pathScore p s [1,2,3,4,5,6,7] [(1569,[253]),(1569,[254])] ≤ 1569 := by
  rw [← actualSubtree.ok]
  exact sound (actual_subtree_cover p s)

theorem actual_subtree_attained :
    pathScore (fun _ => 0) [] [1,2,3,4,5,6,7] [(1569,[253]),(1569,[254])] = 1569 := by decide

#print axioms actual_subtree_cover
#print axioms actual_subtree_optimum
#print axioms actual_subtree_attained

end MatchingBridge
