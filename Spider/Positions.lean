module

public import Spider.Alpha

@[expose] public section

namespace Rofa
set_option maxHeartbeats 2000000

def Starts (n x : Nat) := ∃ f, Alpha n f ∧ f 0 = x
def Hits (n d : Nat) := ∃ f, Alpha n f ∧ f d = 0

theorem reverseBlock {n m : Nat} (lt : m < n) (h : Starts (n-m-1) (m/2)) :
    ∃ f, Alpha n f ∧ f 0 = m/2 ∧ f m = 0 ∧ f (m-1) = 0 := by
  obtain ⟨g,hg,e⟩ := h
  have a := join (simple m).revPath hg (by simp [rev,wale,e])
  rw [show m+1+(n-m-1) = n by omega] at a
  exact ⟨_,a,by simp [splice,rev,wale],by simp [splice,rev,wale],
    by simp [splice,rev,wale,show m-1<m+1 by omega]; omega⟩

theorem start (n x : Nat) (le : 2*x ≤ n) (bad : n ≠ 4*x ∨ x = 0) : Starts n x := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    have small (b : Nat) (ok : 4*b < n ∨ b = 0) : Starts n b := by
      by_cases z : b = 0
      · subst b; exact ⟨_,simple n,rfl⟩
      obtain ⟨m,lt,eq,r,s⟩ : ∃ m, m<n ∧ m/2=b ∧ 2*b≤n-m-1 ∧ n-m-1 ≠ 4*b := by
        by_cases t : n = 6*b+1
        · exact ⟨2*b+1,by omega,by omega,by omega,by omega⟩
        exact ⟨2*b,by omega,by omega,by omega,by omega⟩
      subst b
      obtain ⟨f,hf,e,_⟩ := reverseBlock lt (ih _ (by omega) _ r (.inl s))
      exact ⟨f,hf,e⟩
    by_cases t : 4*x<n ∨ x=0
    · exact small x t
    obtain ⟨f,hf,e⟩ := small (n/2-x) (by omega)
    exact ⟨_,hf.mir,by unfold mirror cap; omega⟩

-- Reverse a short reverseBlock that begins with 1,0,0 to reach the central position.
theorem interior {n d : Nat} (lo : 4 ≤ d) (exc : d ≠ 6) (hi : 2*d ≤ n)
    (fit : 2*((d+1)/2-1) ≤ n-d-2) (ok : n-d-2 ≠ 4*((d+1)/2-1)) : Hits n d := by
  obtain ⟨f,hf,e,_,z⟩ := reverseBlock (n:=d+1) (m:=2) (by omega)
    (start _ _ (by omega) (.inl (by omega)))
  obtain ⟨g,hg,y⟩ := start _ _ fit (.inl ok)
  have a := join hf.revPath hg (by simp [rev,e,y]; omega)
  rw [show d+1+1+(n-d-2) = n by omega] at a
  exact ⟨_,a,by simp [splice,rev,show d<d+1+1 by omega, show d+1-d=1 by omega]; exact z⟩

def Check (n : Nat) (f : Seq) : Prop :=
  (∀ i : Fin (n+1), f i ≤ cap n i) ∧
  (∀ i j : Fin (n+1), i.val%2 = j.val%2 → f i = f j → i = j) ∧
  (∀ i : Fin n, sum f i < n) ∧
  (∀ i j : Fin n, sum f i = sum f j → i = j)
instance (n f) : Decidable (Check n f) := by unfold Check; infer_instance
theorem cert {n f} (h : Check n f) : Alpha n f :=
  ⟨fun i hi => h.1 ⟨i,by omega⟩,
   fun i j hi hj p q => congrArg Fin.val (h.2.1 ⟨i,by omega⟩ ⟨j,by omega⟩ p q),
   fun i hi => h.2.2.1 ⟨i,hi⟩,
   fun i j hi hj q => congrArg Fin.val (h.2.2.2 ⟨i,hi⟩ ⟨j,hj⟩ q)⟩

theorem front (n d : Nat) (hi : 2*d ≤ n) (except : n ≠ 4 ∨ d ≠ 2) : Hits n d := by
  by_cases z : d ≤ 1
  · exact ⟨_,simple n,by unfold wale; omega⟩
  by_cases a : 2*(d/2) ≤ n-d-1 ∧ n-d-1 ≠ 4*(d/2)
  · obtain ⟨f,h,_,e,_⟩ := reverseBlock (n:=n) (m:=d) (by omega) (start _ _ a.1 (.inl a.2))
    exact ⟨_,h,e⟩
  by_cases b : 2*((d+1)/2) ≤ n-d-2 ∧ n-d-2 ≠ 4*((d+1)/2)
  · obtain ⟨f,h,_,_,e⟩ := reverseBlock (n:=n) (m:=d+1) (by omega) (start _ _ b.1 (.inl b.2))
    exact ⟨_,h,e⟩
  by_cases c : d = 6 ∧ n = 12
  · obtain ⟨rfl,rfl⟩ := c
    exact ⟨_,cert (f:=fun i => [1,2,4,3,2,0,0,1,3,5,6,4,5][i]!) (by decide +kernel),rfl⟩
  by_cases t : d = 3 ∧ n = 8
  · obtain ⟨rfl,rfl⟩ := t
    exact ⟨_,cert (f:=fun i => [1,2,2,0,0,1,4,3,3][i]!) (by decide +kernel),rfl⟩
  apply interior <;> omega

theorem position (n d : Nat) (hd : d ≤ n) (except : n ≠ 4 ∨ d ≠ 2) : Hits n d := by
  by_cases h : 2*d ≤ n
  · exact front n d h except
  obtain ⟨f,hf,e⟩ := front n (n-d) (by omega) (by omega)
  exact ⟨_,hf.revPath,e⟩
