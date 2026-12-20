module

public import Spider.Path

@[expose] public section

namespace Rofa
set_option maxHeartbeats 2000000

-- The row for leg i includes the common hub at depth 0.
abbrev Rows := Nat → Seq
def Distinct (k n : Nat) (f : Rows) := ∀ i j d e, i<k → j<k → d<n → e<n →
  f i d = f j e → i=j ∧ d=e

def nodes (f : Rows) : Rows := fun i d => f i (d+1)
def weights (f : Rows) : Rows := fun i => wt (f i)

structure Fan (k n r : Nat) (f : Rows) : Prop where
  root : ∀ i, i<k → f i 0 = r
  labels : Distinct k n (nodes f)
  diffs : Distinct k n (weights f)

def idx (k i d : Nat) := if d%2=0 then i else k-1-i
def blocks (k n c r : Nat) (g : Seq) : Rows := fun i d =>
  if d=0 then r else c+1+idx k i (d-1)*n+g (d-1)

theorem apart {i j n : Nat} (h : i<j) : i*n+n ≤ j*n := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n h

theorem near {i j n : Nat} (a : i*n<j*n+n) (b : j*n<i*n+n) : i=j := by
  by_cases h : i<j
  · have := apart (n:=n) h; omega
  by_cases h' : j<i
  · have := apart (n:=n) h'; omega
  omega

theorem sides {k i : Nat} (hi : i<k) (n d : Nat) :
    idx k i d*n + idx k i (d+1)*n = (k-1)*n := by
  rw [← Nat.add_mul]
  have eq : idx k i d + idx k i (d+1) = k-1 := by
    unfold idx; split <;> split <;> omega
  rw [eq]

theorem blockBound {k n c r g} (h : Path (n-1) g) {i d : Nat} (hi : i<k) (hd : d<n) :
    c < blocks k n c r g i (d+1) ∧ blocks k n c r g i (d+1) ≤ c+k*n := by
  have a := h.bound d (by omega)
  have b := apart (n:=n) (i:=idx k i d) (j:=k) (by unfold idx; split <;> omega)
  simp [blocks]; omega

theorem first {k n c r g} (s : c+1+g 0 = r+n) (i : Nat) :
    wt (blocks k n c r g i) 0 = (i+1)*n := by
  simp [wt,blocks,gap,idx,Nat.succ_mul]; omega

theorem inside (k n c r : Nat) (g : Seq) (i d : Nat) :
    wt (blocks k n c r g i) (d+1) =
    gap (idx k i d*n + g d) (idx k i (d+1)*n + g (d+1)) := by
  simp [wt,blocks,gap]; omega

theorem nonmultiple {k n c r g} (h : Path (n-1) g) (i j d : Nat) (hd : d+1<n)
    : wt (blocks k n c r g i) (d+1) ≠ j*n := by
  rw [inside]
  have x := h.bound d (by omega)
  have y := h.bound (d+1) (by omega)
  have ne : g d ≠ g (d+1) := fun q => by have := h.inj d (d+1) (by omega) (by omega) q; omega
  intro eq
  unfold gap at eq
  by_cases u : idx k i d*n + g d ≤ idx k i (d+1)*n + g (d+1)
  · have t := near (i:=idx k i d+j) (j:=idx k i (d+1)) (n:=n)
      (by rw [Nat.add_mul]; omega) (by rw [Nat.add_mul]; omega)
    have z := congrArg (· * n) t
    rw [Nat.add_mul] at z; omega
  · have t := near (i:=idx k i (d+1)+j) (j:=idx k i d) (n:=n)
      (by rw [Nat.add_mul]; omega) (by rw [Nat.add_mul]; omega)
    have z := congrArg (· * n) t
    rw [Nat.add_mul] at z; omega

-- Equal absolute differences give two orientations. Equal block sums
-- force the signed block offsets to agree up to that same orientation.
theorem align {a b x y p q u v n : Nat} (s : a*n+b*n=x*n+y*n)
    (hp : p<n) (hq : q<n) (hu : u<n) (hv : v<n)
    (e : gap (a*n+p) (b*n+q) = gap (x*n+u) (y*n+v)) :
    (a=x ∧ p+v=q+u) ∨ (a=y ∧ p+u=q+v) := by
  unfold gap at e
  by_cases t : a*n+p+(y*n+v)=b*n+q+(x*n+u)
  · have r := near (i:=a) (j:=x) (n:=n) (by omega) (by omega)
    subst x; left; exact ⟨rfl,by omega⟩
  · have r := near (i:=a) (j:=y) (n:=n) (by omega) (by omega)
    subst y; right; exact ⟨rfl,by omega⟩

theorem blockFan {k n c r g} (hn : 0<n) (h : Path (n-1) g) (s : c+1+g 0 = r+n) :
    Fan k n r (blocks k n c r g) := by
  constructor
  · intros; simp [blocks]
  · intro i j d e hi hj hd he eq
    simp only [nodes,blocks,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel] at eq
    have x := h.bound d (by omega)
    have y := h.bound e (by omega)
    have t := near (i:=idx k i d) (j:=idx k j e) (n:=n) (by omega) (by omega)
    rw [t] at eq
    have := h.inj d e (by omega) (by omega) (by omega)
    subst e
    unfold idx at t; split at t <;> omega
  · intro i j d e hi hj hd he eq
    unfold weights at eq
    cases d <;> cases e
    · rw [first s,first s] at eq
      have := near (i:=i+1) (j:=j+1) (n:=n) (by omega) (by omega)
      omega
    · rw [first s] at eq
      exact False.elim (nonmultiple h j (i+1) _ he eq.symm)
    · rw [first s] at eq
      exact False.elim (nonmultiple h i (j+1) _ hd eq)
    · rename_i d e
      rw [inside,inside] at eq
      have a := h.bound d (by omega)
      have b := h.bound (d+1) (by omega)
      have x := h.bound e (by omega)
      have y := h.bound (e+1) (by omega)
      have z := align ((sides hi n d).trans (sides hj n e).symm)
        (by omega) (by omega) (by omega) (by omega) eq
      have same := h.diff d e (by omega) (by omega) (by unfold wt gap; omega)
      subst e
      have ne : g d ≠ g (d+1) := fun q => by have := h.inj d (d+1) (by omega) (by omega) q; omega
      have t : idx k i d = idx k j d := by omega
      unfold idx at t; split at t <;> omega
