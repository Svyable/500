module

public import Spider.Seeds

@[expose] public section

namespace Patterson
open Mixed Rofa
set_option maxHeartbeats 3000000

-- Move the companion leg past the entire long group while preserving
-- the chosen position on the first long leg.
theorem placeShort {n p k d : Nat} (hn : 0<n) (hd : d≤2*n)
    (h : ∃ f, Graceful (2*n::Legs n p k n) f ∧ f d=0) :
    ∃ f, Graceful (Legs (2*n) p (k+1) n) f ∧ f d=0 := by
  unfold Legs at *
  rw [List.replicate_succ,← List.cons_append]
  apply moveTo (by intro t ht; simp only [List.mem_cons,List.mem_replicate] at ht; omega)
    (by intro t ht; simp only [List.mem_replicate] at ht; omega) hn
  change ∃ f, Graceful ([n] ++ 2*n :: (List.replicate p (2*n) ++ List.replicate k n)) f ∧ _
  apply moveTo (by simp [hn])
    (by intro t ht; simp only [List.mem_append,List.mem_replicate] at ht; omega) (by omega)
  rw [show shift (2*n) [n].sum (shift n (2*n :: List.replicate p (2*n)).sum d)=d by
    simp only [List.sum_cons,List.sum_nil]
    unfold shift; repeat' split
    all_goals omega]
  exact h

/-- All positive base lengths, including the two length-four midpoint cases. -/
theorem allDoubledFree (n p k : Nat) (hn : 0<n) (hp : 1≤p) (hk : 1≤k)
    :
    ZeroRotatable (List.replicate p (2*n) ++ List.replicate k n) := by
  apply assemble hn hp hk
  · intro d pd hd
    by_cases big : 3≤n
    · exact longSeedHit big pd hd
    rw [show k=k-1+1 by omega]
    exact placeShort hn hd (tinyLong hn (by omega) pd hd)
  intro d hd
  by_cases center : n=4 ∧ d=2
  · obtain ⟨rfl,rfl⟩ := center
    rw [show p=p-1+1 by omega]
    unfold Legs
    rw [List.replicate_succ,List.cons_append]
    change ∃ f, Graceful ([4] ++ 8 :: (List.replicate (p-1) 8 ++ List.replicate (k-1) 4)) f ∧ f 2=0
    apply moveTo (by simp)
      (by intro t ht; simp only [List.mem_append,List.mem_replicate] at ht; omega) (by decide)
    exact fourRescue
  obtain ⟨g,h,z⟩ := position n d hd (by omega)
  exact fusedOffset hn hd h z (by omega)

/-- Compatibility with the earlier disjoint doubling construction. -/
theorem allDoubledCapacity (n p k : Nat) (hn : 0<n) (hp : 1≤p) (hk : 1≤k)
    (_fit : p≤capacity (2*p+(k-1))) :
    ZeroRotatable (List.replicate p (2*n) ++ List.replicate k n) :=
  allDoubledFree n p k hn hp hk

/-- The original linear sufficient condition follows from just the outer layer. -/
theorem allDoubled (n p k : Nat) (hn : 0<n) (hp : 1≤p) (hk : 2*p≤k+1) :
    ZeroRotatable (List.replicate p (2*n) ++ List.replicate k n) :=
  allDoubledCapacity n p k hn hp (by omega) (capOld (by omega))

/-- A short-leg surplus logarithmic in the number of doubled legs suffices. -/
theorem allDoubledLog (n p k t : Nat) (hn : 0<n) (hp : 1≤p)
    (sizeBound : p≤4^t) (hk : p+t≤k) :
    ZeroRotatable (List.replicate p (2*n) ++ List.replicate k n) := by
  have small : t<4^t := by
    clear sizeBound hk
    induction t with
    | zero => decide
    | succ t ih => rw [Nat.pow_succ]; omega
  have h := capacityDigits (t+1) (3*p+t-1) (by rw [Nat.pow_succ]; omega)
  exact allDoubledCapacity n p k hn hp (by omega)
    (Nat.le_trans (show p≤capacity (3*p+t-1) by omega) (capMono (by omega)))

/-- An unbounded family with no short-leg surplus. -/
theorem allDoubledBalanced (n t : Nat) (hn : 0<n) :
    ZeroRotatable (List.replicate (balanced t) (2*n) ++ List.replicate (balanced t) n) := by
  obtain ⟨pos,fit⟩ := balancedFit t
  apply allDoubledCapacity n (balanced t) (balanced t) hn (by omega) (by omega)
  rw [show 2*balanced t+(balanced t-1)=3*balanced t-1 by omega]
  exact fit
