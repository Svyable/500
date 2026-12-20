import Assembly
namespace Rofa
set_option maxHeartbeats 3000000

def four (r a b c d i : Nat) := match i with
  | 0 => r
  | 1 => a
  | 2 => b
  | 3 => c
  | _ => d

def two (M : Nat) : Rows := fun i =>
  if i = 0 then four 4 (M+6) 0 (M+8) 1 else four 4 (M+5) 2 (M+7) 3

theorem pair (k : Nat) : Shell 2 k 4 4 4 (two (k*4)) := by
  refine ⟨⟨?_,?_,?_⟩,by decide,by decide,?_,?_⟩
  · intro i hi; unfold two; split <;> rfl
  · intro i j d e hi hj hd he eq
    have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    have t : e=0 ∨ e=1 ∨ e=2 ∨ e=3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> rcases t with rfl|rfl|rfl|rfl <;>
      by_cases u : i=0 <;> by_cases v : j=0 <;>
      simp [nodes,two,u,v,four] at eq <;> omega
  · intro i j d e hi hj hd he eq
    have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    have t : e=0 ∨ e=1 ∨ e=2 ∨ e=3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> rcases t with rfl|rfl|rfl|rfl <;>
      by_cases u : i=0 <;> by_cases v : j=0 <;>
      simp [weights,wt,gap,two,u,v,four] at eq <;> omega
  · intro i d hi hd
    have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> by_cases u : i=0 <;>
      simp [two,u,four] <;> omega
  · intro i d hi hd
    have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> by_cases u : i=0 <;>
      simp [wt,gap,two,u,four] <;> omega

theorem alone : Goal 1 4 2 := by
  let p : Rows := fun _ => four 1 4 0 2 3
  refine ⟨1,p,⟨⟨by intros; rfl,?_,?_⟩,by decide,?_⟩,.inl rfl⟩
  · intro i j d e hi hj hd he eq
    have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    have t : e=0 ∨ e=1 ∨ e=2 ∨ e=3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> rcases t with rfl|rfl|rfl|rfl <;>
      simp [nodes,p,four] at eq <;> omega
  · intro i j d e hi hj hd he eq
    have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    have t : e=0 ∨ e=1 ∨ e=2 ∨ e=3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> rcases t with rfl|rfl|rfl|rfl <;>
      simp [weights,wt,gap,p,four] at eq <;> omega
  · intro i d hi hd
    have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> simp [p,four]

theorem every (k n d : Nat) (hk : 0<k) (hn : 0<n) (hd : d≤n) : Goal k n d := by
  by_cases h : n=4 ∧ d=2
  · obtain ⟨rfl,rfl⟩ := h
    by_cases t : k=1
    · subst k; exact alone
    rw [show k=2+(k-2) by omega]
    exact attach (by decide) hn (pair (k-2)) (.inl rfl)
  rw [show k=1+(k-1) by omega]
  exact ordinary _ _ _ hn hd (by omega)
