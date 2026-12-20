module

public import Spider.Insert

@[expose] public section

namespace Patterson
open Mixed Rofa
set_option maxHeartbeats 2000000

-- Read the exceptional arm backwards, then the chosen ordinary arm forwards.
def pos (a x : Nat) := if x≤a then a-x else x
def step (a x : Nat) := if x≤a then a-x else x-1

theorem bridge {a n : Nat} (g : Lab) (x : Nat) (px : 0<x) (hx : x≤a+n) :
    weight a n (fun y => g (pos a y)) x = wt g (step a x) := by
  by_cases l : x≤a
  · have e : a-(x-1)=a-x+1 := by omega
    simp only [weight,parent,step,pos,wt,l,show x-1≤a by omega,↓reduceIte,e,dist,gap]
    omega
  have e := Nat.mod_eq_of_lt (show x-a-1<n by omega)
  have r : pos a (parent a n x)=x-1 := by
    simp only [parent,l,↓reduceIte,e]; split <;> unfold pos <;> split <;> omega
  rw [weight,r]; simp only [step,wt,pos,l,↓reduceIte,show x-1+1=x by omega]; rfl

theorem pathSeed {a k n x : Nat} (hn : 0<n) (hx : x≤a+n) {g : Seq}
    (h : Alpha (a+n) g) (z : g (pos a x)=0)
    (fit : cap (a+n) a < g a+n) : ∃ c f, Outer a 1 k n c f ∧
      (f x=0 ∨ f x=a+(1+k)*n) := by
  let L := a+n
  let N := a+(1+k)*n
  have total : N=L+k*n := by simp [N,L,Nat.add_mul,Nat.add_assoc]
  have le : L≤N := by omega
  have bound (i) (hi : i≤a+n) : pos a i≤L := by unfold L pos; split <;> omega
  change Alpha L g at h
  let p := fun i => expand N g (pos a i)
  let f := fun i => if p 0≤L/2 then p i else N-p i
  have bands (i) (hi : i≤a+n) : p i≤L/2 ∨ L/2+k*n<p i ∧ p i≤N := by
    have := band h le _ (bound i hi)
    unfold p; omega
  have wb (i) (hi : i≤a+n) : p i≤N := by have := bands i hi; omega
  have changeSide (i) (pi : 0<i) (hi : i≤a+n) :
      weight a n f i + sum g (step a i) = N := by
    have s : step a i<L := by unfold L step; split <;> omega
    have y := cost h le _ s
    rw [← bridge (expand N g) i pi hi] at y
    change weight a n p i + _ = N at y
    have t := wb i hi
    have u := wb (parent a n i) (by unfold parent; split <;> (try split) <;> omega)
    unfold weight dist at y ⊢
    unfold f; split <;> omega
  let c := if p 0≤L/2 then L/2 else L-L/2-1
  have o : Outer a 1 k n c f := by
    have root := bands 0 (by omega)
    have eg : a+1*n=L := by simp [L]
    have safe : p 0≤L/2 ∧ L/2<p 0+n ∨ L/2<p 0 ∧ L-L/2-1<N-p 0+n := by
      have e : pos a 0=a := by simp [pos]
      have v := h.bound a (by unfold L; omega)
      unfold cap at v fit
      simp only [p,e,expand]
      change (L-a%2)/2<g a+n at fit
      split <;> omega
    constructor
    · unfold c f; split <;> omega
    · unfold c; split <;> omega
    · intro i hi
      have := bands i (by omega)
      unfold f c; split <;> omega
    · intro i j hi hj q
      have := wb i (by omega); have := wb j (by omega)
      have eq : p i=p j := by unfold f at q; split at q <;> omega
      have u := separate h le _ _ (bound i (by omega)) (bound j (by omega)) eq
      unfold pos at u; split at u <;> split at u <;> omega
    · intro i pi hi
      have := changeSide i pi (by omega)
      have := h.small (step a i) (by unfold step; split <;> omega)
      omega
    · intro i j pi pj hi hj q
      have := changeSide i pi (by omega)
      have := changeSide j pj (by omega)
      have u := h.diff (step a i) (step a j) (by unfold step; split <;> omega)
        (by unfold step; split <;> omega) (by omega)
      unfold step at u; split at u <;> split at u <;> omega
  have extreme : p x=0 ∨ p x=N := by unfold p expand; split <;> omega
  exact ⟨_,_,o,by change f x=0 ∨ f x=N; unfold f; split <;> omega⟩

theorem fromPathFit {a k n x : Nat} (hn : 0<n) (hx : x≤a+n) {g : Seq}
    (h : Alpha (a+n) g) (z : g (pos a x)=0)
    (fit : cap (a+n) a < g a+n) : Hit a (1+k) n x := by
  obtain ⟨c,f,o,z'⟩ := pathSeed (k:=k) hn hx h z fit
  obtain ⟨l,b,t⟩ := insert (by omega) o
  have e := t x (by simpa using hx)
  have endpt : l x=0 ∨ l x=a+(1+k)*n := e.symm ▸ z'
  rcases endpt with lo|hi
  · exact ⟨_,b,lo⟩
  · exact ⟨_,b.complement,by simp [hi]⟩

theorem fromPath {a k n x : Nat} (hn : 0<n) (hx : x≤a+n) {g : Seq}
    (h : Alpha (a+n) g) (z : g (pos a x)=0)
    (fit : a+n<2*n ∨ (a+n=2*n+1 ∧ 0<g a)) : Hit a (1+k) n x :=
  fromPathFit hn hx h z (by unfold cap; omega)

theorem through {a k n x : Nat} (lt : a<n) (hx : x≤a+n)
    (ok : a+n≠4 ∨ pos a x≠2) : Hit a (1+k) n x := by
  obtain ⟨g,h,z⟩ := position (a+n) (pos a x) (by unfold pos; split <;> omega) ok
  exact fromPath (by omega) hx h z (.inl (by omega))
