module

public import Spider.Center

@[expose] public section

namespace Patterson
open Mixed
set_option maxHeartbeats 1500000

def flip (j i : Nat) := if i=0 then j else if i=j then 0 else i
def perm (a n j : Nat) (x : Nat) :=
  if x≤a then x else a+1+flip j ((x-a-1)/n)*n+(x-a-1)%n

theorem permNode {a n j i d : Nat} (h : d<n) :
    perm a n j (a+1+i*n+d) = a+1+flip j i*n+d := by
  have e : a+1+i*n+d-a-1=d+n*i := by rw [Nat.mul_comm n i]; omega
  simp only [perm,show ¬a+1+i*n+d≤a by omega,↓reduceIte,e]
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

theorem move {a k n j d : Nat} (hj : j<k) (hd : d<n)
    (h : Hit a k n (a+1+d)) : Hit a k n (a+1+j*n+d) := by
  obtain ⟨f,g,z⟩ := h
  let P := perm a n j
  have inLeg (i y) (hi : i<k) (hy : y<n) :
      0<P (a+1+i*n+y) ∧ P (a+1+i*n+y)≤a+k*n := by
    unfold P; rw [permNode hy]
    have l : flip j i<k := by unfold flip; split <;> (try split) <;> omega
    have := Rofa.apart (n:=n) l
    omega
  have le (x) (hx : x≤a+k*n) : P x≤a+k*n := by
    by_cases u : x≤a
    · simpa [P,perm,u] using hx
    obtain ⟨i,y,hi,hy,rfl⟩ := decode (by omega) (by omega) hx
    exact (inLeg _ _ hi hy).2
  have inv (x) (hx : x≤a+k*n) : P (P x)=x := by
    by_cases u : x≤a
    · simp [P,perm,u]
    obtain ⟨i,y,hi,hy,rfl⟩ := decode (by omega) (by omega) hx
    unfold P; rw [permNode hy,permNode hy]
    have t : flip j (flip j i)=i := by
      unfold flip; repeat' split
      all_goals omega
    rw [t]
  have inj (x y) (hx : x≤a+k*n) (hy : y≤a+k*n) (e : P x=P y) : x=y := by
    rw [← inv x hx,e,inv y hy]
  have pos (x) (px : 0<x) (hx : x≤a+k*n) : 0<P x := by
    by_cases u : x≤a
    · simpa [P,perm,u] using px
    obtain ⟨i,y,hi,hy,rfl⟩ := decode (by omega) (by omega) hx
    exact (inLeg _ _ hi hy).1
  have adj (x) (hx : x≤a+k*n) : P (parent a n x)=parent a n (P x) := by
    by_cases u : x≤a
    · simp [P,perm,u,parent,show x-1≤a by omega]
    obtain ⟨i,y,hi,hy,rfl⟩ := decode (by omega) (by omega) hx
    unfold P; rw [permNode hy,branch hy,branch hy]
    cases y with
    | zero => simp [perm]
    | succ y =>
      simp only [Nat.succ_ne_zero,↓reduceIte]
      rw [show a+i*n+y.succ=a+1+i*n+y by omega,permNode (by omega : y<n)]
      omega
  have w (x) (hx : x≤a+k*n) :
      weight a n (fun i => f (P i)) x = weight a n f (P x) := by
    simp only [weight,adj x hx]
  refine ⟨fun x => f (P x),⟨fun x hx => g.bound _ (le x hx),?_,?_⟩,?_⟩
  · intro x y hx hy eq
    exact inj x y hx hy (g.inj _ _ (le _ hx) (le _ hy) eq)
  · intro x y px py hx hy eq
    rw [w x hx,w y hy] at eq
    exact inj x y hx hy (g.diff _ _ (pos x px hx) (pos y py hy) (le _ hx) (le _ hy) eq)
  · dsimp only [P]; rw [permNode hd]
    have t : flip j j=0 := by unfold flip; split <;> (try split) <;> omega
    simpa [t] using z

theorem shorter (a k n : Nat) (ha : 0<a) (lt : a<n) (hk : 2≤k) : Rotates a k n := by
  have seed (x : Nat) (hx : x≤a+n) : Hit a k n x := by
    by_cases ok : a+n≠4 ∨ pos a x≠2
    · rw [show k=1+(k-1) by omega]
      exact through lt hx ok
    have u : x=2 := by unfold pos at ok; split at ok <;> omega
    have l : a=1 := by omega
    have r : n=3 := by omega
    subst a; subst n; subst x
    rw [show k=2+(k-2) by omega]
    exact rescue _
  intro x hx
  by_cases s : x≤a
  · exact seed x (by omega)
  obtain ⟨i,d,hi,hd,rfl⟩ := decode (by omega) (by omega) hx
  exact move hi hd (seed _ (by omega))
