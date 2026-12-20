import Extend
namespace SpiderFive
set_option maxHeartbeats 6000000

def outer (n : Nat) : Rows := fun _ => ⟨5*n+3, 1, 5*n+4, 0, 5*n+5⟩
def pair (n : Nat) : Rows := fun i =>
  if i = 0 then ⟨5*n+7, 0, 5*n+10, 1, 5*n+9⟩
  else ⟨5*n+5, 3, 5*n+8, 2, 5*n+6⟩

theorem lastPair (n : Nat) : Graceful (1+n) 2 (join 1 n 2 (outer n)) := by
  apply extend (by decide)
  · intro i hi
    apply five <;> simp [outer, atD] <;> omega
  · intro i hi
    apply five <;> simp [outer, atD, edges, gap] <;> omega
  · intro i j hi hj
    apply five <;> apply five <;> simp [outer, atD] <;> omega
  · intro i j hi hj
    apply five <;> apply five <;> simp [outer, atD, edges, gap] <;> omega

theorem middle (n : Nat) : Graceful (2+n) 4 (join 2 n 4 (pair n)) := by
  apply extend (by decide)
  · intro i hi
    by_cases h : i = 0 <;> apply five <;> simp [pair, h, atD] <;> omega
  · intro i hi
    by_cases h : i = 0 <;> apply five <;> simp [pair, h, atD, edges, gap] <;> omega
  · intro i j hi hj
    by_cases h : i = 0 <;> by_cases g : j = 0 <;> apply five <;> apply five <;>
      simp [pair, h, g, atD] <;> omega
  · intro i j hi hj
    by_cases h : i = 0 <;> by_cases g : j = 0 <;> apply five <;> apply five <;>
      simp [pair, h, g, atD, edges, gap] <;> omega

def single : Rows := fun _ => ⟨4,0,5,3,2⟩

theorem one : Graceful 1 1 single := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro i hi; unfold single; apply five <;> decide
  · intro i hi; unfold single; apply five <;> decide
  · intro i j hi hj
    apply five <;> apply five <;> simp [single, atD] <;> omega
  · intro i j hi hj
    apply five <;> apply five <;> simp [single, atD, edges, gap] <;> omega
