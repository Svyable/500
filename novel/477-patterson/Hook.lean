import Seam
namespace Patterson
open Rofa Mixed
set_option maxHeartbeats 5000000

/-- Read backwards from the repeated leaf. Skip t on the odd strand,
then put it at the very end of the ascending segment. -/
private def hook (n t L : Nat) : Seq := fun i =>
  if i < n then
    if i%2=1 ∧ t≤(n-1-i)/2 then (n-1-i)/2+1 else (n-1-i)/2
  else if i=L then t else (i+1)/2

private theorem hooked {n t L : Nat} (ht : 2≤t)
    (shape : (n=4*t-2 ∧ L=6*t-3) ∨ (n=4*t-1 ∧ L=6*t-1)) :
    Alpha L (hook n t L) := by
  have sums (i : Nat) (hi : i<L) :
      sum (hook n t L) i =
        if i<2*t-2 then n-1-i else if i<n-1 then n-2-i
        else if i=n-1 then n-2*t+1 else if i=L-1 then n else i+1 := by
    unfold sum hook
    (repeat' split) <;> omega
  constructor
  · intro i hi
    unfold hook cap
    (repeat' split) <;> omega
  · intro i j hi hj parity e
    unfold hook at e
    (repeat' split at e) <;> omega
  · intro i hi
    rw [sums i hi]
    (repeat' split) <;> omega
  · intro i j hi hj e
    rw [sums i hi,sums j hj] at e
    (repeat' split at e) <;> omega

private theorem repair {a n k t L : Nat} (ht : 2≤t)
    (shape : (n=4*t-2 ∧ L=6*t-3) ∨ (n=4*t-1 ∧ L=6*t-1))
    (ha : a=4*((n-1)/2)) : Hit a (1+k) n (a+1) := by
  have h := hooked ht shape
  have tail := start (a+n-L-1) (L/2-t) (by omega) (by omega)
  obtain ⟨g,hg,e⟩ := tail
  have last : hook n t L L=t := by simp [hook,show ¬ L<n by omega]
  have y := join h hg (by rw [last,e]; omega)
  rw [show L+1+(a+n-L-1)=a+n by omega] at y
  apply fromPathFit (by omega) (by omega) y.revPath
  · have eq : a+n-pos a (a+1)=n-1 := by unfold pos; split <;> omega
    simp only [rev,eq,splice,show n-1<L+1 by omega,↓reduceIte,hook,
      show n-1<n by omega,Nat.sub_self,Nat.zero_div]
    split <;> omega
  · simp only [cap,rev,Nat.add_sub_cancel_left,splice,show n<L+1 by omega,
      ↓reduceIte,hook,Nat.lt_irrefl,show n≠L by omega]
    omega

/-- Reserve an entry of each parity and move them to opposite ends. -/
private def fork (n t L : Nat) : Seq := fun i =>
  if i=0 then 2*t+n%2 else if i < n then
    (n-1-i)/2 + (if (i%2=0 ∧ i≤4*t-2) ∨ (i%2=1 ∧ i≤2*t-1) then 1 else 0)
  else if i=L then 3*t else (i+1)/2

private theorem forked {n t L : Nat} (ht : 2≤t)
    (shape : (n=8*t ∧ L=10*t+1) ∨ (n=8*t+1 ∧ L=10*t+3)) :
    Alpha L (fork n t L) := by
  have sums (i : Nat) (hi : i<L) :
      sum (fork n t L) i =
        if i=0 then 6*t+n%2 else if i<2*t then n-i
        else if i<4*t-1 then n-1-i else if i<n-1 then n-2-i
        else if i=n-1 then 4*t+n%2 else if i=L-1 then n else i+1 := by
    unfold sum fork
    (repeat' split) <;> omega
  constructor
  · intro i hi
    unfold fork cap
    (repeat' split) <;> omega
  · intro i j hi hj parity e
    unfold fork at e
    (repeat' split at e) <;> omega
  · intro i hi
    rw [sums i hi]
    (repeat' split) <;> omega
  · intro i j hi hj e
    rw [sums i hi,sums j hj] at e
    (repeat' split at e) <;> omega

private theorem repairBoth {a n k t L : Nat} (ht : 2≤t)
    (shape : (n=8*t ∧ L=10*t+1) ∨ (n=8*t+1 ∧ L=10*t+3))
    (ha : a=4*((n-1)/2)) : Hit a (1+k) n (a+1) := by
  have h := forked ht shape
  have tail := start (a+n-L-1) (L/2-3*t) (by omega) (by omega)
  obtain ⟨g,hg,e⟩ := tail
  have last : fork n t L L=3*t := by simp [fork,show L≠0 by omega,show ¬ L<n by omega]
  have y := join h hg (by rw [last,e]; omega)
  rw [show L+1+(a+n-L-1)=a+n by omega] at y
  apply fromPathFit (by omega) (by omega) y.revPath
  · have eq : a+n-pos a (a+1)=n-1 := by unfold pos; split <;> omega
    simp only [rev,eq,splice,show n-1<L+1 by omega,↓reduceIte,fork,
      show n-1≠0 by omega,show n-1<n by omega,Nat.sub_self,Nat.zero_div]
    split <;> omega
  · simp only [cap,rev,Nat.add_sub_cancel_left,splice,show n<L+1 by omega,
      ↓reduceIte,fork,show n≠0 by omega,Nat.lt_irrefl,show n≠L by omega]
    omega

/-- The missing near-hub target is now covered for six residue classes modulo eight, for n ≥ 16. -/
theorem belowDoubleSplice (a k n : Nat) (ha : 0<a) (hk : 2≤k) (ne : a≠n)
    (lt : a<2*n) (res : 2≤n%4 ∨ 16≤n ∧ n%8≤1) :
    ZeroRotatable (a :: List.replicate k n) := by
  by_cases ex : a=4*((n-1)/2)
  · by_cases s : a≤n+1
    · exact oneOutlier a k n ha (by omega) hk ne s
    apply toList
    intro x hx
    by_cases h : x≤a
    · exact unequal _ _ _ _ lt h (by omega)
    obtain ⟨i,d,hi,hd,rfl⟩ := decode (by omega) (by omega) hx
    apply move hi hd
    rw [show k=1+(k-1) by omega]
    by_cases z : d=0
    · rw [z,Nat.add_zero]
      rcases res with u | l
      · exact repair (t:=n/4+1) (L:=6*(n/4+1)-3+2*(n%4-2)) (by omega) (by omega) ex
      exact repairBoth (t:=n/8) (L:=10*(n/8)+1+2*(n%8)) (by omega) (by omega) ex
    rw [show a+1+d=a+(n-(n-1-d)) by omega]
    exact repeated (by omega) (by omega) lt (by omega) (by omega)
  exact belowDouble a k n ha hk ne lt ex

end Patterson
