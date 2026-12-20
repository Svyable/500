module

public import Spider.Pairing

@[expose] public section

namespace Patterson
open Rofa Mixed

/-- Pair one-based odd u with the even 2p+1-u. The new edge pays the
deleted hub weight |2p+1-2u|, possibly from a different pair. -/
def charge (p u : Nat) := (2*p+1-2*u) + (2*u-(2*p+1))

def crossSlot (seam : Bool) (p u : Nat) :=
  if u < 2*p then
    if u%2=1 then (if seam then charge p u-1 else u-1)
    else 2*p-1-u
  else u

theorem chargeFacts {p u : Nat} (h : back p u) :
    0<charge p u ∧ charge p u≤2*p ∧ charge p u%2=1 := by
  unfold back at h
  unfold charge
  omega

theorem chargeInj {p u v : Nat} (l : back p u) (r : back p v)
    (eq : charge p u=charge p v) : u=v := by
  unfold back at l r
  unfold charge at eq
  omega

theorem crossLt {p K u : Nat} (seam) (fit : 2*p≤K) (hu : u<K) :
    crossSlot seam p u<K := by
  unfold crossSlot
  split
  · split
    · have := chargeFacts (p:=p) (u:=u) ⟨by omega,by omega⟩
      split <;> omega
    · omega
  · omega

theorem crossInj {p u v : Nat} {s : Bool} (eq : crossSlot s p u=crossSlot s p v) : u=v := by
  have aux (x) (h : back p x) :
      crossSlot s p x < 2*p ∧ crossSlot s p x % 2=0 := by
    have := chargeFacts h
    unfold back at h
    simp only [crossSlot,h.1,h.2,↓reduceIte]
    split <;> omega
  have other (x) (h : ¬back p x) :
      2*p ≤ crossSlot s p x ∨ crossSlot s p x % 2=1 := by
    unfold back at h
    unfold crossSlot
    repeat' split
    all_goals omega
  by_cases l : back p u
  · by_cases r : back p v
    · have := chargeFacts l
      have := chargeFacts r
      simp only [crossSlot,l.1,l.2,r.1,r.2,↓reduceIte] at eq
      cases s
      · simp only [Bool.false_eq_true,↓reduceIte] at eq; unfold back at l r; omega
      · simp only [↓reduceIte] at eq
        exact chargeInj l r (by omega)
    have := aux u l; have := other v r; omega
  by_cases r : back p v
  · have := other u l; have := aux v r; omega
  unfold back at l r
  unfold crossSlot at eq
  repeat' split at eq
  all_goals omega

theorem crossTips {K n c r g p u} (s : c+1+g 0=r+n) (hn : 0<n)
    (hu : back p u) (fit : 2*p≤K) :
    gap (blocks K n c r g (crossSlot false p (u-1)) n)
      (blocks K n c r g (crossSlot false p u) n) =
    wt (blocks K n c r g (crossSlot true p u)) 0 := by
  rw [first s]
  have := chargeFacts hu
  unfold back at hu
  have diff (a b d : Nat) (h : a=b+d ∨ b=a+d) :
      gap (a*n+g (n-1)+c+1) (b*n+g (n-1)+c+1)=d*n := by
    rcases h with h|h <;> rw [h,Nat.add_mul] <;> unfold gap <;> omega
  simp only [blocks,show n≠0 by omega,↓reduceIte]
  rw [show ∀ i : Nat, c+1+i*n+g (n-1)=i*n+g (n-1)+c+1 from fun i => by omega]
  rw [show c+1+idx K (crossSlot false p u) (n-1)*n+g (n-1)=
    idx K (crossSlot false p u) (n-1)*n+g (n-1)+c+1 by omega]
  apply diff
  simp only [crossSlot,hu.1,hu.2,show u-1<2*p by omega,show (u-1)%2≠1 by omega,
    ↓reduceIte,Bool.false_eq_true,idx]
  unfold charge
  split <;> omega
